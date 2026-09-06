#include "PeImageBaseFlow.h"
#include "BlockIntervalQuery.h"
#include "PeNativeControlTargets.h"

#include <capstone/capstone.h>
#include <algorithm>
#include <deque>
#include <limits>
#include <set>
#include <stdexcept>

namespace ddisasm
{
namespace
{
using VA = uint64_t;
using Range = std::pair<VA, VA>;

int family(unsigned Register)
{
    switch(Register)
    {
#define FAMILY(N, R64, R32, R16, R8) \
    case X86_REG_##R64: case X86_REG_##R32: case X86_REG_##R16: case X86_REG_##R8: return N;
        FAMILY(0, RAX, EAX, AX, AL)
        FAMILY(1, RBX, EBX, BX, BL)
        FAMILY(2, RCX, ECX, CX, CL)
        FAMILY(3, RDX, EDX, DX, DL)
        FAMILY(4, RBP, EBP, BP, BPL)
        FAMILY(5, RSP, ESP, SP, SPL)
        FAMILY(6, RSI, ESI, SI, SIL)
        FAMILY(7, RDI, EDI, DI, DIL)
        FAMILY(8, R8, R8D, R8W, R8B)
        FAMILY(9, R9, R9D, R9W, R9B)
        FAMILY(10, R10, R10D, R10W, R10B)
        FAMILY(11, R11, R11D, R11W, R11B)
        FAMILY(12, R12, R12D, R12W, R12B)
        FAMILY(13, R13, R13D, R13W, R13B)
        FAMILY(14, R14, R14D, R14W, R14B)
        FAMILY(15, R15, R15D, R15W, R15B)
#undef FAMILY
        case X86_REG_AH: return 0;
        case X86_REG_BH: return 1;
        case X86_REG_CH: return 2;
        case X86_REG_DH: return 3;
        default: return -1;
    }
}

bool meet(PeImageBaseState &To, const PeImageBaseState &From)
{
    if(!From.Reachable) return false;
    if(!To.Reachable) { To = From; return true; }
    bool Changed = false;
    for(size_t I = 0; I < To.Registers.size(); ++I)
        if(To.Registers[I] && To.Registers[I] != From.Registers[I])
        {
            To.Registers[I].reset();
            Changed = true;
        }
    return Changed;
}

std::optional<int64_t> checkedAdd(int64_t A, int64_t B)
{
    if((B > 0 && A > INT64_MAX - B) || (B < 0 && A < INT64_MIN - B)) return {};
    return A + B;
}

struct Decoder
{
    csh Handle{0};
    cs_insn *Instruction{nullptr};
    Decoder()
    {
        if(cs_open(CS_ARCH_X86, CS_MODE_64, &Handle) != CS_ERR_OK)
            throw std::runtime_error("PE ImageBase decoder initialization");
        cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);
        Instruction = cs_malloc(Handle);
        if(!Instruction) { cs_close(&Handle); throw std::bad_alloc(); }
    }
    ~Decoder() { cs_free(Instruction, 1); cs_close(&Handle); }
};

// Store compact transfer functions, not Capstone details or per-instruction
// copies of the whole image. Calls use the SAME ABI facts as Datalog.
struct Transfer
{
    uint16_t Kill{0};
    int Dest{-1}, Source{-1};
    std::optional<int64_t> Addend;

    PeImageBaseState apply(const PeImageBaseState &Before) const
    {
        PeImageBaseState After = Before;
        if(!Before.Reachable) return After;
        for(size_t I = 0; I < After.Registers.size(); ++I)
            if(Kill & (uint16_t{1} << I)) After.Registers[I].reset();
        if(Dest >= 0 && Addend)
        {
            if(Source < 0) After.Registers[Dest] = Addend;
            else if(Before.Registers[Source])
                After.Registers[Dest] = checkedAdd(*Before.Registers[Source], *Addend);
        }
        return After;
    }
};

Transfer transfer(Decoder &D, const cs_insn &I, VA ImageBase)
{
    Transfer T;
    cs_regs Read{}, Written{};
    uint8_t ReadCount = 0, WrittenCount = 0;
    if(cs_regs_access(D.Handle, &I, Read, &ReadCount, Written, &WrittenCount) != CS_ERR_OK)
    {
        T.Kill = UINT16_MAX;
        return T;
    }
    for(unsigned N = 0; N < WrittenCount; ++N)
        if(int F = family(Written[N]); F >= 0) T.Kill |= uint16_t{1} << F;
    if(cs_insn_group(D.Handle, &I, CS_GRP_CALL))
    {
#define PE_X64_CALL_CLOBBER(Reg) T.Kill |= uint16_t{1} << family(X86_REG_##Reg);
#include "../datalog/arch/intel/pe_call_clobbered.inc"
#undef PE_X64_CALL_CLOBBER
        return T;
    }
    const auto &X = I.detail->x86;
    if(X.op_count < 2 || X.operands[0].type != X86_OP_REG || X.operands[0].size != 8)
        return T;
    T.Dest = family(X.operands[0].reg);
    if(T.Dest < 0) return T;
    const auto &S = X.operands[1];
    if(I.id == X86_INS_MOV && S.type == X86_OP_REG && S.size == 8)
    {
        T.Source = family(S.reg);
        if(T.Source >= 0) T.Addend = 0;
    }
    else if(I.id == X86_INS_LEA && S.type == X86_OP_MEM && X.addr_size == 8
            && S.mem.index == X86_REG_INVALID)
    {
        // LEA ignores segment overrides. Address-size overrides do not.
        if(S.mem.base == X86_REG_RIP && I.address <= INT64_MAX && ImageBase <= INT64_MAX)
        {
            auto Relative = checkedAdd(static_cast<int64_t>(I.address) - static_cast<int64_t>(ImageBase), I.size);
            if(Relative) T.Addend = checkedAdd(*Relative, S.mem.disp);
        }
        else if((T.Source = family(S.mem.base)) >= 0) T.Addend = S.mem.disp;
    }
    else if((I.id == X86_INS_ADD || I.id == X86_INS_SUB) && S.type == X86_OP_IMM)
    {
        T.Source = T.Dest;
        if(I.id == X86_INS_ADD) T.Addend = S.imm;
        else if(S.imm != INT64_MIN) T.Addend = -S.imm;
    }
    return T;
}

struct Node
{
    VA Address{0}, Next{0};
    Transfer Effect;
    bool Fallthrough{true}, Indirect{false}, Call{false}, Root{false};
    std::optional<VA> DirectTarget;
    std::vector<size_t> Successors;
    PeImageBaseState Before;
};

struct BlockSpan { const gtirb::CodeBlock *Block; size_t First, Last; };

bool initialized(const gtirb::CodeBlock &B)
{
    const auto *BI = B.getByteInterval();
    return B.getAddress() && BI && BI->getAddress() && B.getSize() != 0
        && B.getDecodeMode() == gtirb::DecodeMode::Default
        && B.getOffset() <= BI->getInitializedSize()
        && B.getSize() <= BI->getInitializedSize() - B.getOffset()
        && static_cast<VA>(*B.getAddress()) <= UINT64_MAX - B.getSize();
}

void analyzeRegion(const gtirb::Module &M, const PeRuntimeScope &Scope, const std::vector<VA> &Queries,
                   const std::set<VA> &NativeIngress,
                   PeImageBaseFlowResult &Result, Decoder &D)
{
    std::vector<Node> Nodes;
    std::vector<BlockSpan> Blocks;
    std::map<VA, size_t> At;
    // Decode complete selected owners, including a suffix crossing the runtime
    // end. Truncating its last instruction at a metadata boundary would turn
    // valid bytes into an opaque transfer. Out-of-range instructions are unknown
    // entries and cannot contribute an optimistic value back into this scope.
    std::vector<const gtirb::CodeBlock *> Selected;
    for(auto [Begin,End] : Scope.Fragments)
    {
        for(const auto &B : M.findCodeBlocksOn(gtirb::Addr(Begin)))
            if(B.getSize() && B.getAddress() && static_cast<VA>(*B.getAddress()) < Begin)
                Selected.push_back(&B);
        for(const auto &B : M.findCodeBlocksAt(gtirb::Addr(Begin),gtirb::Addr(End)))
            if(B.getSize()) Selected.push_back(&B);
    }
    std::sort(Selected.begin(),Selected.end(),[](auto *A,auto *B) {
        return std::make_pair(A->getAddress(),A) < std::make_pair(B->getAddress(),B);
    });
    Selected.erase(std::unique(Selected.begin(),Selected.end()),Selected.end());
    VA LastEnd = 0;
    for(const auto *B : Selected)
    {
        const VA Begin = static_cast<VA>(*B->getAddress());
        if(Begin < LastEnd || Begin > UINT64_MAX - B->getSize())
        { ++Result.RejectedRegions; return; }
        LastEnd = Begin + B->getSize();
        const size_t First = Nodes.size();
        bool Complete = initialized(*B);
        if(Complete)
        {
            const uint8_t *Bytes = B->getByteInterval()->rawBytes<const uint8_t>() + B->getOffset();
            size_t Remaining = static_cast<size_t>(B->getSize());
            VA PC = Begin;
            while(Remaining && cs_disasm_iter(D.Handle, &Bytes, &Remaining, &PC, D.Instruction))
            {
                const auto &I = *D.Instruction;
                const auto &X = I.detail->x86;
                Node N;
                N.Address = I.address;
                N.Next = PC;
                N.Root = !Scope.covers(I.address,PC);
                N.Effect = transfer(D, I, static_cast<VA>(M.getPreferredAddr()));
                if(N.Root) { N.Effect={}; N.Effect.Kill=UINT16_MAX; }
                const bool Jump = cs_insn_group(D.Handle, &I, CS_GRP_JUMP);
                N.Call = cs_insn_group(D.Handle, &I, CS_GRP_CALL);
                N.Fallthrough = !cs_insn_group(D.Handle, &I, CS_GRP_RET)
                    && I.id != X86_INS_JMP && I.id != X86_INS_UD2 && I.id != X86_INS_INT3;
                if((Jump || N.Call) && X.op_count && X.operands[0].type == X86_OP_IMM)
                    N.DirectTarget = static_cast<VA>(X.operands[0].imm);
                else if(Jump) N.Indirect = true;
                Nodes.push_back(std::move(N));
            }
            Complete = Remaining == 0;
        }
        if(!Complete)
        {
            Nodes.resize(First);
            Node N;
            N.Address = Begin;
            N.Next = LastEnd;
            N.Effect.Kill = UINT16_MAX;
            N.Indirect = true; // reachable undecoded bytes can go anywhere
            Nodes.push_back(std::move(N));
        }
        Blocks.push_back({B, First, Nodes.size() - 1});
    }
    for(size_t I = 0; I < Nodes.size(); ++I) At.emplace(Nodes[I].Address, I);
    if(At.count(Scope.Entry) == 0) { ++Result.RejectedRegions; return; }
    auto root = [&](size_t I) {
        if(!Nodes[I].Root) { Nodes[I].Root = true; ++Result.UnknownEntries; }
    };
    root(At.at(Scope.Entry));
    for(VA Entry:NativeIngress)
    {
        auto I=At.find(Entry);
        // An entry inside an opcode contradicts the selected decoding. Do not
        // turn its unmodelled execution into an unreachable predecessor.
        if(I==At.end()) { ++Result.RejectedRegions; return; }
        root(I->second);
    }
    for(size_t I = 0; I < Nodes.size(); ++I)
    {
        auto &N = Nodes[I];
        if(N.Indirect) ++Result.IndirectTransfers;
        if(N.DirectTarget && Scope.contains(*N.DirectTarget))
        {
            if(auto It = At.find(*N.DirectTarget); It != At.end())
            {
                if(N.Call) root(It->second);
                else N.Successors.push_back(It->second);
            }
            else
            {
                // The bytes reached through an unresolved interior entry can
                // execute arbitrary transfers before returning to selected code.
                N.Indirect = true;
                N.Effect.Kill = UINT16_MAX;
                N.Effect.Dest = -1;
            }
        }
        if(N.Fallthrough && Scope.contains(N.Next))
        {
            if(auto It = At.find(N.Next); It != At.end()) N.Successors.push_back(It->second);
            else if(auto Next = At.lower_bound(N.Next); Next != At.end()) root(Next->second);
        }
    }
    if(M.getIR())
    {
        const auto &CFG = M.getIR()->getCFG();
        for(const auto &B : Blocks)
            if(auto V = gtirb::getVertex(B.Block, CFG))
            {
                for(auto [I, End] = boost::in_edges(*V, CFG); I != End; ++I)
                {
                    // Context-insensitive return edges originate in the callee,
                    // but a native CALL continuation receives its caller's
                    // state through the ABI transfer above, not a fresh unknown
                    // function entry. An unmatched return edge stays unknown.
                    if(CFG[*I] && std::get<2>(*CFG[*I]) == gtirb::EdgeType::Return
                       && B.First && Nodes[B.First - 1].Call
                       && Nodes[B.First - 1].Next == Nodes[B.First].Address)
                        continue;
                    const auto *Source = gtirb::dyn_cast<gtirb::CodeBlock>(CFG[boost::source(*I, CFG)]);
                    const bool Call = CFG[*I] && std::get<2>(*CFG[*I]) == gtirb::EdgeType::Call;
                    if(Call || !Source || !Source->getAddress()
                       || !Scope.contains(static_cast<VA>(*Source->getAddress())))
                        root(B.First);
                }
                for(auto [I, End] = boost::out_edges(*V, CFG); I != End; ++I)
                {
                    if(CFG[*I] && (std::get<2>(*CFG[*I]) == gtirb::EdgeType::Call
                                   || std::get<2>(*CFG[*I]) == gtirb::EdgeType::Return)) continue;
                    const auto *Target = gtirb::dyn_cast<gtirb::CodeBlock>(CFG[boost::target(*I, CFG)]);
                    if(Target && Target->getAddress())
                    {
                        if(auto T = At.find(static_cast<VA>(*Target->getAddress())); T != At.end())
                            Nodes[B.Last].Successors.push_back(T->second);
                    }
                    else if(!CFG[*I] || std::get<2>(*CFG[*I]) == gtirb::EdgeType::Branch)
                        Nodes[B.Last].Indirect = true;
                }
            }
    }
    std::deque<size_t> Work;
    std::vector<bool> Queued(Nodes.size(), false);
    auto enqueue = [&](size_t I) { if(!Queued[I]) { Queued[I] = true; Work.push_back(I); } };
    for(size_t I = 0; I < Nodes.size(); ++I)
        if(Nodes[I].Root) { Nodes[I].Before.Reachable = true; enqueue(I); }

    // One shared hub represents every unknown intra-range indirect edge.
    // The hub changes at most 1 + 16 times in this flat lattice; unlike the
    // research probe, this never allocates O(indirect_jumps * instructions) edges.
    PeImageBaseState IndirectState;
    while(!Work.empty())
    {
        const size_t I = Work.front(); Work.pop_front(); Queued[I] = false;
        ++Result.WorklistSteps;
        const auto Out = Nodes[I].Effect.apply(Nodes[I].Before);
        for(size_t To : Nodes[I].Successors)
            if(meet(Nodes[To].Before, Out)) enqueue(To);
        if(Nodes[I].Indirect && meet(IndirectState, Out))
            for(size_t To = 0; To < Nodes.size(); ++To)
                if(meet(Nodes[To].Before, IndirectState)) enqueue(To);
    }
    ++Result.Regions;
    Result.Instructions += Nodes.size();
    for(VA Q : Queries)
        if(auto It = At.find(Q); It != At.end()) Result.Before.emplace(Q, Nodes[It->second].Before);
}
} // namespace

std::optional<int64_t> PeImageBaseState::value(unsigned Register) const
{
    const int F = family(Register);
    return Reachable && F >= 0 ? Registers[F] : std::nullopt;
}

PeImageBaseFlowResult analyzePeImageBaseFlow(
    const gtirb::Module &Module, const std::vector<Range> &RuntimeRanges,
    const std::vector<VA> &Queries)
{
    std::vector<Range> Ranges = RuntimeRanges;
    std::sort(Ranges.begin(),Ranges.end());
    Ranges.erase(std::unique(Ranges.begin(),Ranges.end()),Ranges.end());
    std::vector<PeRuntimeScope> Scopes;
    for(auto R:Ranges) if(R.first<R.second) Scopes.push_back({R.first,{R}});
    return analyzePeImageBaseFlowScopes(Module,Scopes,Queries);
}

PeImageBaseFlowResult analyzePeImageBaseFlowScopes(
    const gtirb::Module &Module, const std::vector<PeRuntimeScope> &Scopes,
    const std::vector<VA> &Queries)
{
    PeImageBaseFlowResult Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE || Module.getISA() != gtirb::ISA::X64)
        return Result;
    const PeRuntimeScopeIndex Index(Scopes);
    std::map<size_t,std::vector<VA>> Work;
    for(VA Q:Queries) if(auto Owner=Index.owner(Q)) Work[*Owner].push_back(Q);
    std::map<size_t,std::set<VA>> NativeIngress;
    if(!Work.empty())
    {
        // A missing CFG edge does not make a native external predecessor dead.
        // Index all requested families in one module scan, not one scan per
        // query or runtime fragment. Physical fallthrough across a family hole
        // is an external entry too; native edges within a family carry state.
        auto ingress=[&](VA Target,VA Instruction,VA Next,bool Call) {
            if(auto Owner=Index.owner(Target); Owner && Work.count(*Owner)
               && (Call || !Scopes[*Owner].covers(Instruction,Next)))
                NativeIngress[*Owner].insert(Target);
        };
        visitPeNativeDirectControls(Module,[&](const PeNativeDirectControl &Use) {
            ingress(Use.Target,Use.Instruction,Use.Next,Use.Call);
        },[&](const PeNativeTerminal &Use) {
            if(Use.Fallthrough) ingress(Use.Next,Use.Instruction,Use.Next,false);
        });
    }
    Decoder D;
    for(const auto &[I, Q] : Work) analyzeRegion(Module, Scopes[I], Q, NativeIngress[I], Result, D);
    return Result;
}

std::vector<PeInlineRvaConsumer> findPeInlineRvaConsumers(const gtirb::Module &Module)
{
    std::vector<PeInlineRvaConsumer> Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE || Module.getISA() != gtirb::ISA::X64)
        return Result;
    Decoder D;
    for(const auto &S : Module.sections())
    {
        if(!S.isFlagSet(gtirb::SectionFlag::Executable)) continue;
        for(const auto &B : S.code_blocks())
        {
            if(!initialized(B) || B.getSize() < 10) continue;
            const uint8_t *Bytes = B.getByteInterval()->rawBytes<const uint8_t>() + B.getOffset();
            // All register-indirect near jumps end in FF E0..E7, with optional REX.
            if(Bytes[B.getSize() - 2] != 0xff || (Bytes[B.getSize() - 1] & 0xf8) != 0xe0) continue;
            size_t Remaining = static_cast<size_t>(B.getSize());
            VA PC = static_cast<VA>(*B.getAddress());
            cs_x86 Previous{}, BeforePrevious{};
            VA PreviousAddress = 0, BeforePreviousAddress = 0;
            unsigned PreviousId = 0, BeforePreviousId = 0;
            std::optional<PeInlineRvaConsumer> Candidate;
            while(Remaining && cs_disasm_iter(D.Handle, &Bytes, &Remaining, &PC, D.Instruction))
            {
                const auto &I = *D.Instruction;
                const auto &X = I.detail->x86;
                const auto &L = BeforePrevious;
                const auto &A = Previous;
                if(!Remaining && I.id == X86_INS_JMP && X.op_count == 1
                   && X.operands[0].type == X86_OP_REG && X.operands[0].size == 8
                   && PreviousId == X86_INS_ADD && A.op_count == 2
                   && A.operands[0].type == X86_OP_REG && A.operands[0].size == 8
                   && A.operands[1].type == X86_OP_REG && A.operands[1].size == 8
                   && BeforePreviousId == X86_INS_MOV && L.op_count == 2
                   && L.operands[0].type == X86_OP_REG && L.operands[0].size == 4
                   && L.operands[1].type == X86_OP_MEM && L.operands[1].size == 4
                   && L.addr_size == 8 && L.encoding.disp_size == 4
                   && L.operands[1].mem.scale == 4 && L.operands[1].mem.disp > 0
                   && L.operands[1].mem.segment != X86_REG_FS && L.operands[1].mem.segment != X86_REG_GS)
                {
                    const auto &Mem = L.operands[1].mem;
                    const int Value = family(L.operands[0].reg), Base = family(Mem.base), Index = family(Mem.index);
                    const VA ImageBase = static_cast<VA>(Module.getPreferredAddr());
                    if(Value >= 0 && Base >= 0 && Index >= 0 && Value != Base && Base != Index
                       && Value == family(A.operands[0].reg) && Base == family(A.operands[1].reg)
                       && Value == family(X.operands[0].reg) && ImageBase <= UINT64_MAX - Mem.disp)
                        Candidate = PeInlineRvaConsumer{BeforePreviousAddress, PreviousAddress, I.address,
                            BeforePreviousAddress + L.encoding.disp_offset, ImageBase + Mem.disp,
                            static_cast<unsigned>(Mem.base), static_cast<unsigned>(Mem.index)};
                }
                BeforePrevious = Previous; BeforePreviousAddress = PreviousAddress; BeforePreviousId = PreviousId;
                Previous = X; PreviousAddress = I.address; PreviousId = I.id;
            }
            if(!Remaining && Candidate) Result.push_back(*Candidate);
        }
    }
    return Result;
}
} // namespace ddisasm
