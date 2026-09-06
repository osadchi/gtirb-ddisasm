#include "PeCodeOperands.h"
#include "BlockIntervalQuery.h"
#include "SymbolicExpressionIntervals.h"
#include "../AuxDataSchema.h"

#include <capstone/capstone.h>
#include <algorithm>
#include <limits>
#include <map>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <vector>

namespace ddisasm
{
namespace
{
using VA = uint64_t;

std::optional<int64_t> address(const gtirb::Symbol *Symbol)
{
    if(!Symbol)
        return std::nullopt;
    const auto Address = Symbol->getAddress();
    VA Value;
    if(Address)
        Value = static_cast<VA>(*Address);
    else if(Symbol->getName() == "__ImageBase" && Symbol->getReferent<gtirb::ProxyBlock>()
            && Symbol->getModule()
            && Symbol->getModule()->getFileFormat() == gtirb::FileFormat::PE
            && Symbol->getModule()->getISA() == gtirb::ISA::X64)
        Value = static_cast<VA>(Symbol->getModule()->getPreferredAddr());
    else
        return std::nullopt;
    if(Value > static_cast<VA>(INT64_MAX))
        return std::nullopt;
    return static_cast<int64_t>(Value);
}

std::optional<int64_t> checkedAdd(int64_t Left, int64_t Right)
{
    if((Right > 0 && Left > INT64_MAX - Right)
       || (Right < 0 && Left < INT64_MIN - Right))
        return std::nullopt;
    return Left + Right;
}

bool local(const gtirb::Symbol &Symbol)
{
    return Symbol.getName().rfind(".L_", 0) == 0;
}

struct Operand
{
    VA Instruction, Next, Field, Target;
    unsigned Width;
    bool Control, Call, Conditional, WidthMarker;
};

class Repair
{
    gtirb::Context &Context;
    gtirb::Module &Module;
    csh Handle = 0;
    cs_insn *Instruction = nullptr;
    // Cache only requested anchors, not every instruction/symbol in the image.
    std::map<std::pair<VA, bool>, gtirb::Symbol *> Anchors;
    gtirb::schema::MasmPCRelativeOffsets::Type *OffsetAliases;
    const gtirb::schema::MasmPCRelativeAliases::Type *RelativeAliases;
    const gtirb::schema::MasmAddressAliases::Type *AddressAliases;
    const gtirb::schema::MasmDataLabelOffsets::Type *DataLabelOffsets;
    SymbolicExpressionIntervals ExpressionIntervals;
    PeCodeOperandStats Stats;

    bool attached(const gtirb::ByteInterval *Interval) const
    {
        return Interval && Interval->getSection()
               && Interval->getSection()->getModule() == &Module;
    }

    bool liveSymbol(const gtirb::Symbol &Symbol) const
    {
        if(const auto *B = Symbol.getReferent<gtirb::CodeBlock>())
            return attached(B->getByteInterval());
        if(const auto *B = Symbol.getReferent<gtirb::DataBlock>())
            return attached(B->getByteInterval());
        return OffsetAliases && OffsetAliases->count(Symbol.getUUID());
    }

    bool codeSymbol(const gtirb::Symbol &Symbol) const
    {
        return liveSymbol(Symbol)
               && (Symbol.getReferent<gtirb::CodeBlock>()
                   || (OffsetAliases && OffsetAliases->count(Symbol.getUUID())));
    }

    template<class Block> bool contains(const Block *B, VA Target) const
    {
        if(!B || !attached(B->getByteInterval()) || !B->getAddress())
            return false;
        const VA Begin = static_cast<VA>(*B->getAddress());
        return Target >= Begin && Target - Begin < B->getSize();
    }

    // A matching original number is necessary, but does not prove that the
    // expression will follow its target when the target moves independently.
    // Constants contribute no movement; follow actual referents/alias AuxData.
    bool followsTarget(const gtirb::Symbol &Symbol, VA Target,
                       std::vector<const gtirb::Symbol *> &Path) const
    {
        if(Symbol.getModule() != &Module || !address(&Symbol))
            return false;
        if(Symbol.getName() == "__ImageBase" && Symbol.getReferent<gtirb::ProxyBlock>())
        {
            // The linker owns the image base and fixed IMAGE_DOS_HEADER bytes.
            // Do not extend this ABI exception to arbitrary old section RVAs.
            const VA Base = static_cast<VA>(Module.getPreferredAddr());
            return Target >= Base && Target - Base < 64
                   && Module.findByteIntervalsOn(gtirb::Addr(Target)).empty();
        }
        const auto OffsetFollows = [&](const gtirb::Offset &Offset) {
            const auto *BI = gtirb::dyn_cast_or_null<gtirb::ByteInterval>(
                gtirb::Node::getByUUID(Context, Offset.ElementId));
            if(!attached(BI) || !BI->getAddress() || Offset.Displacement >= BI->getSize())
                return false;
            const VA Begin = static_cast<VA>(*BI->getAddress());
            if(Offset.Displacement > UINT64_MAX - Begin)
                return false;
            const gtirb::Addr Position(Begin + Offset.Displacement);
            // The unchanged printer emits an equate at this position, with
            // a constant delta if the integral symbol has another address.
            // Both that position and the target must belong to the SAME block.
            const gtirb::Node *Owner = nullptr;
            for(const auto &B : BI->findCodeBlocksOn(Position))
                if(B.getSize())
                {
                    if(Owner || !contains(&B, Target)) return false;
                    Owner = &B;
                }
            for(const auto &B : BI->findDataBlocksOn(Position))
                if(B.getSize())
                {
                    if(Owner || !contains(&B, Target)) return false;
                    Owner = &B;
                }
            return Owner != nullptr;
        };
        if(OffsetAliases)
            if(auto I = OffsetAliases->find(Symbol.getUUID()); I != OffsetAliases->end())
                return OffsetFollows(I->second);
        if(const auto *Offsets = DataLabelOffsets)
            if(auto I = Offsets->find(Symbol.getUUID()); I != Offsets->end())
            {
                const auto &[Offset, Width] = I->second;
                const auto *BI = gtirb::dyn_cast_or_null<gtirb::ByteInterval>(
                    gtirb::Node::getByUUID(Context, Offset.ElementId));
                if(Symbol.hasReferent() || !BI || !BI->getAddress()
                   || (Width != 1 && Width != 2 && Width != 4 && Width != 8)
                   || static_cast<VA>(*BI->getAddress()) > static_cast<VA>(INT64_MAX)
                   || Offset.Displacement > static_cast<VA>(INT64_MAX)
                   || checkedAdd(static_cast<int64_t>(static_cast<VA>(*BI->getAddress())),
                                 static_cast<int64_t>(Offset.Displacement)) != address(&Symbol))
                    return false;
                return OffsetFollows(Offset);
            }
        const gtirb::UUID *AliasAnchor = nullptr;
        bool SameAddress = false;
        if(const auto *Aliases = AddressAliases)
            if(auto I = Aliases->find(Symbol.getUUID()); I != Aliases->end())
            {
                AliasAnchor = &I->second;
                SameAddress = true;
            }
        if(!AliasAnchor)
            if(const auto *Aliases = RelativeAliases)
                if(auto I = Aliases->find(Symbol.getUUID()); I != Aliases->end())
                    AliasAnchor = &I->second;
        if(AliasAnchor)
        {
            if(std::find(Path.begin(), Path.end(), &Symbol) != Path.end())
                return false;
            const auto *Anchor = gtirb::dyn_cast_or_null<gtirb::Symbol>(
                gtirb::Node::getByUUID(Context, *AliasAnchor));
            if(!Anchor || !address(Anchor)
               || (SameAddress && address(Anchor) != address(&Symbol)))
                return false;
            Path.push_back(&Symbol);
            return followsTarget(*Anchor, Target, Path);
        }
        return contains(Symbol.getReferent<gtirb::CodeBlock>(), Target)
               || contains(Symbol.getReferent<gtirb::DataBlock>(), Target);
    }

    bool followsTarget(const gtirb::Symbol &Symbol, VA Target) const
    {
        std::vector<const gtirb::Symbol *> Path;
        return followsTarget(Symbol, Target, Path);
    }

    gtirb::ByteInterval *interval(VA Target, bool Code) const
    {
        gtirb::ByteInterval *Result = nullptr;
        for(auto &BI : Module.findByteIntervalsOn(gtirb::Addr(Target)))
        {
            if(!attached(&BI) || !BI.getAddress())
                continue;
            const VA Base = static_cast<VA>(*BI.getAddress());
            const VA Size = Code ? BI.getInitializedSize() : BI.getSize();
            if(Target < Base || Target - Base >= Size)
                continue;
            if(Code && !BI.getSection()->isFlagSet(gtirb::SectionFlag::Executable))
                continue;
            if(Result && Result != &BI)
                return nullptr;
            Result = &BI;
        }
        return Result;
    }

    std::string name(VA Target) const
    {
        std::ostringstream Base;
        Base << "L_" << std::hex << Target << "_code_operand";
        std::string Name = Base.str();
        for(uint64_t Suffix = 1; Module.findSymbols(Name); ++Suffix)
            Name = Base.str() + '_' + std::to_string(Suffix);
        return Name;
    }

    gtirb::Symbol *anchor(VA Target, bool Code)
    {
        const auto Key = std::make_pair(Target, Code);
        if(auto It = Anchors.find(Key); It != Anchors.end())
            return It->second;
        auto *BI = interval(Target, Code);
        if(!BI)
            return nullptr;

        gtirb::CodeBlock *CodeOwner = nullptr;
        gtirb::DataBlock *DataOwner = nullptr;
        for(auto &B : BI->findCodeBlocksOn(gtirb::Addr(Target)))
        {
            if(B.getSize() == 0 || !B.getAddress())
                continue;
            if(CodeOwner && CodeOwner != &B)
                return nullptr;
            CodeOwner = &B;
        }
        // Do not choose a code owner in an overlapping code/data region.
        for(auto &B : BI->findDataBlocksOn(gtirb::Addr(Target)))
        {
            if(B.getSize() == 0 || !B.getAddress())
                continue;
            if(CodeOwner || (DataOwner && DataOwner != &B))
                return nullptr;
            DataOwner = &B;
        }
        if(!CodeOwner && !DataOwner)
            return nullptr;

        // Resolve physical ownership BEFORE accepting an exact-address name.
        // An AtEnd symbol of the preceding block has the same number, but
        // must not become a reference to this independently movable target.
        gtirb::Symbol *Exact = nullptr;
        for(auto &Symbol : Module.findSymbols(gtirb::Addr(Target)))
        {
            if(!local(Symbol) && liveSymbol(Symbol) && followsTarget(Symbol, Target)
               && (!Code || codeSymbol(Symbol))
               && (!Exact || Symbol.getName() < Exact->getName()))
                Exact = &Symbol;
        }
        if(Exact)
            return Anchors.emplace(Key, Exact).first->second;

        // A code anchor with an exact addend is already supported by the
        // unchanged printer. Reuse a global symbol on this existing owner.
        if(CodeOwner || !Code)
        {
            const gtirb::Node &Owner = CodeOwner ? static_cast<gtirb::Node &>(*CodeOwner)
                                                : static_cast<gtirb::Node &>(*DataOwner);
            gtirb::Symbol *Best = nullptr;
            for(auto &Symbol : Module.findSymbols(Owner))
            {
                if(!local(Symbol) && address(&Symbol) && followsTarget(Symbol, Target)
                   && (!Best || Symbol.getName() < Best->getName()))
                    Best = &Symbol;
            }
            if(!Best)
                Best = CodeOwner ? Module.addSymbol(Context, CodeOwner, name(Target))
                                 : Module.addSymbol(Context, DataOwner, name(Target));
            return Anchors.emplace(Key, Best).first->second;
        }

        // A direct instruction can target executable bytes retained as data
        // (notably INT3 stubs). LABEL BYTE is not a MASM call destination.
        // Use the existing exact-offset ABI, without changing the data owner,
        // creating a zero CodeBlock, or borrowing a neighbouring code address.
        if(!OffsetAliases)
        {
            Module.addAuxData<gtirb::schema::MasmPCRelativeOffsets>({});
            OffsetAliases = Module.getAuxData<gtirb::schema::MasmPCRelativeOffsets>();
        }
        auto *Symbol = Module.addSymbol(Context, gtirb::Addr(Target), name(Target));
        OffsetAliases->emplace(Symbol->getUUID(),
                               gtirb::Offset(BI->getUUID(),
                                   Target - static_cast<VA>(*BI->getAddress())));
        ++Stats.OffsetAliases;
        return Anchors.emplace(Key, Symbol).first->second;
    }

    bool matchesRawTarget(const gtirb::SymbolicExpression &Expression, const Operand &Op) const
    {
        if(Op.Target > static_cast<VA>(INT64_MAX) || Op.Next > static_cast<VA>(INT64_MAX))
            return false;
        if(const auto *Value = std::get_if<gtirb::SymAddrConst>(&Expression))
        {
            const auto Base = address(Value->Sym);
            return Base && checkedAdd(*Base, Value->Offset)
                   == std::optional<int64_t>(static_cast<int64_t>(Op.Target));
        }
        const auto *Value = std::get_if<gtirb::SymAddrAddr>(&Expression);
        if(!Value || Value->Scale != 1
           || !Value->Attributes.count(gtirb::SymAttribute::PCREL))
            return false;
        const auto To = address(Value->Sym1), From = address(Value->Sym2);
        if(!To || !From)
            return false;
        const auto Displacement = checkedAdd(*To - *From, Value->Offset);
        return Displacement && *Displacement
               == static_cast<int64_t>(Op.Target) - static_cast<int64_t>(Op.Next);
    }

    void recordBranchWidth(gtirb::ByteInterval &BI, const Operand &Op)
    {
        if(!Op.WidthMarker) return;
        auto *Widths = Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
        if(!Widths)
        {
            Module.addAuxData<gtirb::schema::MasmPCRelativeBranches>({});
            Widths = Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
        }
        const gtirb::Offset Location(BI.getUUID(),
            Op.Instruction - static_cast<VA>(*BI.getAddress()));
        const auto It = Widths->find(Location);
        if(It == Widths->end() || It->second != Op.Width)
        {
            // Raw encoding is authoritative even when a previous pass left
            // a width hint. This does not alter the symbolic target/addend.
            (*Widths)[Location] = Op.Width;
            ++Stats.BranchWidths;
        }
    }

    void repairOperand(gtirb::ByteInterval &BI, const Operand &Op,
                       const std::map<uint64_t, uint64_t> &NativeWidths)
    {
        const VA Offset = Op.Field - static_cast<VA>(*BI.getAddress());
        const auto *Old = BI.getSymbolicExpression(Offset);
        bool Difference = false, Retype = false, Reanchor = false;
        gtirb::SymAttributeSet Attributes{gtirb::SymAttribute::PCREL};
        if(Old)
        {
            if(!matchesRawTarget(*Old, Op))
            {
                ++Stats.Conflicts;
                return;
            }
            if(const auto *Value = std::get_if<gtirb::SymAddrConst>(Old))
            {
                const bool TracksTarget = Value->Sym && followsTarget(*Value->Sym, Op.Target);
                if(TracksTarget && (!Op.Control || codeSymbol(*Value->Sym)))
                {
                    // A correct expression does not imply that MASM knows
                    // the SHORT/NEAR encoding. Cover existing operands too.
                    recordBranchWidth(BI, Op);
                    return;
                }
                Reanchor = !TracksTarget;
                Retype = Op.Control && Value->Sym && !codeSymbol(*Value->Sym);
                Attributes = Value->Attributes;
            }
            else
            {
                Difference = true;
                Attributes = std::get<gtirb::SymAddrAddr>(*Old).Attributes;
            }
        }
        if(ExpressionIntervals.overlaps(BI, Offset, Op.Width, Old != nullptr,
            [&](uint64_t Field) -> std::optional<uint64_t> {
                auto I = NativeWidths.find(Field);
                return I == NativeWidths.end() ? std::nullopt
                                              : std::optional<uint64_t>(I->second);
            }))
        {
            ++Stats.Conflicts;
            return;
        }
        auto *TargetSymbol = anchor(Op.Target, Op.Control);
        const auto Base = address(TargetSymbol);
        if(!Base || Op.Target > static_cast<VA>(INT64_MAX))
        {
            ++Stats.Unresolved;
            return;
        }
        const int64_t Addend = static_cast<int64_t>(Op.Target) - *Base;
        // Reanchoring must preserve every existing expression attribute,
        // including the absence of PCREL. The decoded RIP addressing mode
        // does not authorize retyping an existing GTIRB expression.
        // Only now replace the expression; a failed anchor lookup cannot
        // erase an existing rel32 field or change its raw displacement.
        BI.addSymbolicExpression<gtirb::SymAddrConst>(Offset, Addend, TargetSymbol, Attributes);
        ExpressionIntervals.inserted(BI, Offset, Op.Width);
        auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        if(!Sizes)
        {
            Module.addAuxData<gtirb::schema::SymbolicExpressionSizes>({});
            Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        }
        (*Sizes)[gtirb::Offset(BI.getUUID(), Offset)] = Op.Width;
        recordBranchWidth(BI, Op);
        if(Reanchor) ++Stats.ReanchoredOperands;
        if(Difference) ++Stats.ConvertedDifferences;
        else if(Retype) ++Stats.RetypedBranchTargets;
        else if(!Reanchor)
        {
            if(Op.Control) ++Stats.FilledBranches;
            else ++Stats.FilledRipOperands;
        }
    }

    gtirb::CodeBlock *exactCode(VA Target) const
    {
        auto *BI = interval(Target, true);
        if(!BI) return nullptr;
        gtirb::CodeBlock *Result = nullptr;
        for(auto &B : BI->findCodeBlocksAt(gtirb::Addr(Target)))
        {
            if(B.getSize() == 0) continue;
            if(Result && Result != &B) return nullptr;
            Result = &B;
        }
        return Result;
    }

    void fillTerminalCfg(gtirb::CodeBlock &Block, const Operand &Op)
    {
        if(!Op.Control || !Module.getIR()
           || Op.Next != static_cast<VA>(*Block.getAddress()) + Block.getSize())
            return;
        auto &CFG = Module.getIR()->getCFG();
        auto Vertex = gtirb::getVertex(&Block, CFG);
        const auto *Expression = Block.getByteInterval()->getSymbolicExpression(
            Op.Field - static_cast<VA>(*Block.getByteInterval()->getAddress()));
        if(!Expression || !matchesRawTarget(*Expression, Op)) return;
        const auto *Value = std::get_if<gtirb::SymAddrConst>(Expression);
        if(!Value || !Value->Sym || !followsTarget(*Value->Sym, Op.Target)) return;
        auto *Target = exactCode(Op.Target);
        auto *Next = (Op.Call || Op.Conditional) ? exactCode(Op.Next) : nullptr;
        const auto TargetLabel = std::make_tuple(
            Op.Conditional ? gtirb::ConditionalEdge::OnTrue : gtirb::ConditionalEdge::OnFalse,
            gtirb::DirectEdge::IsDirect,
            Op.Call ? gtirb::EdgeType::Call : gtirb::EdgeType::Branch);
        const auto FallthroughLabel = std::make_tuple(
            Op.Conditional ? gtirb::ConditionalEdge::OnTrue : gtirb::ConditionalEdge::OnFalse,
            gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Fallthrough);
        bool HaveTarget = false, HaveFallthrough = false;
        if(Vertex)
            for(auto [I, End] = boost::out_edges(*Vertex, CFG); I != End; ++I)
            {
                const auto *To = CFG[boost::target(*I, CFG)];
                if(To == Target && CFG[*I] == TargetLabel)
                    HaveTarget = true;
                else if(To == Next && CFG[*I]
                        && std::get<1>(*CFG[*I]) == gtirb::DirectEdge::IsDirect
                        && std::get<2>(*CFG[*I]) == gtirb::EdgeType::Fallthrough
                        && (Op.Conditional || std::get<0>(*CFG[*I]) == gtirb::ConditionalEdge::OnFalse))
                    // Accept both legacy false-arm labels and the conditional
                    // fallthrough label emitted by the production cfg.dl.
                    HaveFallthrough = true;
                else
                {
                    // Preserve selected conflicting/indirect edges. A compatible
                    // fallthrough alone is NOT a conflict and must not hide CALL.
                    ++Stats.CfgConflicts;
                    return;
                }
            }
        if(Target && !HaveTarget)
        {
            auto Edge = gtirb::addEdge(&Block, Target, CFG);
            CFG[*Edge] = TargetLabel;
            ++Stats.CfgEdges;
        }
        // Do not invent CALL fallthrough: the callee may be no-return.
        if(Op.Conditional && Next && !HaveFallthrough)
        {
            auto Edge = gtirb::addEdge(&Block, Next, CFG);
            CFG[*Edge] = FallthroughLabel;
            ++Stats.CfgEdges;
        }
    }

    void block(gtirb::CodeBlock &Block)
    {
        auto *BI = Block.getByteInterval();
        if(!attached(BI) || !BI->getAddress() || !Block.getAddress()
           || Block.getSize() == 0 || Block.getDecodeMode() != gtirb::DecodeMode::Default)
            return;
        const VA Begin = static_cast<VA>(*Block.getAddress());
        if(Block.getSize() > UINT64_MAX - Begin
           || Block.getOffset() > BI->getInitializedSize()
           || Block.getSize() > BI->getInitializedSize() - Block.getOffset())
            return;
        const VA End = Begin + Block.getSize();
        for(auto *Other : findBlocksIntersectingRange<gtirb::CodeBlock>(
                *BI, gtirb::Addr(Begin), gtirb::Addr(End)))
            if(Other != &Block && Other->getSize()) return;
        for(auto *Data : findBlocksIntersectingRange<gtirb::DataBlock>(
                *BI, gtirb::Addr(Begin), gtirb::Addr(End)))
            if(Data->getSize()) return;

        const uint8_t *Bytes = BI->rawBytes<uint8_t>() + Block.getOffset();
        size_t Remaining = static_cast<size_t>(Block.getSize());
        VA PC = Begin;
        std::vector<Operand> Operands;
        std::map<uint64_t, uint64_t> NativeWidths;
        while(Remaining && cs_disasm_iter(Handle, &Bytes, &Remaining, &PC, Instruction))
        {
            const auto &X = Instruction->detail->x86;
            const uint64_t InstructionOffset = Instruction->address - static_cast<VA>(*BI->getAddress());
            if(X.encoding.imm_size && X.encoding.imm_offset)
                NativeWidths.emplace(InstructionOffset + X.encoding.imm_offset, X.encoding.imm_size);
            // Capstone 4 can confuse a WORD operand with the width of its
            // disp32. Derive x86 addressing widths from ModRM/SIB instead.
            unsigned DispWidth = X.encoding.disp_size;
            if(X.encoding.disp_offset && X.encoding.modrm_offset
               && X.encoding.modrm_offset < Instruction->size && (X.addr_size == 4 || X.addr_size == 8))
            {
                const unsigned ModRM = Instruction->bytes[X.encoding.modrm_offset];
                const unsigned Mod = ModRM >> 6, RM = ModRM & 7;
                if(Mod == 2 || (Mod == 0 && RM == 5)) DispWidth = 4;
                else if(Mod == 1) DispWidth = 1;
                else if(Mod == 0 && RM == 4 && X.encoding.modrm_offset + 1 < Instruction->size
                        && (Instruction->bytes[X.encoding.modrm_offset + 1] & 7) == 5) DispWidth = 4;
            }
            if(DispWidth && X.encoding.disp_offset)
                NativeWidths.emplace(InstructionOffset + X.encoding.disp_offset, DispWidth);
            const bool Call = cs_insn_group(Handle, Instruction, CS_GRP_CALL);
            const bool Jump = cs_insn_group(Handle, Instruction, CS_GRP_JUMP);
            if((Call || Jump) && X.op_count && X.operands[0].type == X86_OP_IMM
               && (X.encoding.imm_size == 1 || X.encoding.imm_size == 4))
            {
                const bool Marker = Instruction->id == X86_INS_JNE
                    || Instruction->id == X86_INS_JE || Instruction->id == X86_INS_JMP;
                Operands.push_back({Instruction->address, PC,
                    Instruction->address + X.encoding.imm_offset,
                    static_cast<VA>(X.operands[0].imm), X.encoding.imm_size,
                    true, Call, Jump && Instruction->id != X86_INS_JMP, Marker});
            }
            for(unsigned I = 0; I < X.op_count; ++I)
            {
                if(X.operands[I].type == X86_OP_MEM
                   && X.operands[I].mem.base == X86_REG_RIP && DispWidth == 4)
                    Operands.push_back({Instruction->address, PC,
                        Instruction->address + X.encoding.disp_offset,
                        PC + static_cast<VA>(X.disp), 4, false, false, false, false});
            }
        }
        if(Remaining)
        {
            ++Stats.IncompleteBlocks;
            return; // No partial rewrite of a block which the printer cannot decode.
        }
        for(const auto &Op : Operands) repairOperand(*BI, Op, NativeWidths);
        for(const auto &Op : Operands) fillTerminalCfg(Block, Op);
    }

public:
    Repair(gtirb::Context &C, gtirb::Module &M)
        : Context(C), Module(M),
          OffsetAliases(M.getAuxData<gtirb::schema::MasmPCRelativeOffsets>()),
          RelativeAliases(M.getAuxData<gtirb::schema::MasmPCRelativeAliases>()),
          AddressAliases(M.getAuxData<gtirb::schema::MasmAddressAliases>()),
          DataLabelOffsets(M.getAuxData<gtirb::schema::MasmDataLabelOffsets>()),
          ExpressionIntervals(M)
    {
        if(cs_open(CS_ARCH_X86, CS_MODE_64, &Handle) != CS_ERR_OK)
            throw std::runtime_error("PE code operand decoder initialization failed");
        cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);
        Instruction = cs_malloc(Handle);
        if(!Instruction) throw std::bad_alloc();
    }
    ~Repair() { cs_free(Instruction, 1); cs_close(&Handle); }
    PeCodeOperandStats run()
    {
        for(auto &Section : Module.sections())
        {
            if(!Section.isFlagSet(gtirb::SectionFlag::Executable)) continue;
            for(auto &BI : Section.byte_intervals())
                for(auto &B : BI.code_blocks()) block(B);
        }
        return Stats;
    }
};
}

PeCodeOperandStats repairPeX64CodeOperands(gtirb::Context &Context, gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE || Module.getISA() != gtirb::ISA::X64)
        return {};
    return Repair(Context, Module).run();
}
}
