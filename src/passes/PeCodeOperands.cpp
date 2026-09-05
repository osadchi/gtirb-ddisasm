#include "PeCodeOperands.h"
#include "BlockIntervalQuery.h"
#include "../AuxDataSchema.h"

#include <capstone/capstone.h>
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
    if(!Symbol || !Symbol->getAddress())
        return std::nullopt;
    const VA Value = static_cast<VA>(*Symbol->getAddress());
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

        // Prefer existing global labels at the *actual* target. Names never
        // supply an address; an at-end address already includes block size.
        gtirb::Symbol *Exact = nullptr;
        for(auto &Symbol : Module.findSymbols(gtirb::Addr(Target)))
        {
            if(!local(Symbol) && liveSymbol(Symbol)
               && (!Code || codeSymbol(Symbol))
               && (!Exact || Symbol.getName() < Exact->getName()))
                Exact = &Symbol;
        }
        if(Exact)
            return Anchors.emplace(Key, Exact).first->second;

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
        if(!CodeOwner)
        {
            for(auto &B : BI->findDataBlocksOn(gtirb::Addr(Target)))
            {
                if(B.getSize() == 0 || !B.getAddress())
                    continue;
                if(DataOwner && DataOwner != &B)
                    return nullptr;
                DataOwner = &B;
            }
        }
        if(!CodeOwner && !DataOwner)
            return nullptr;

        // A code anchor with an exact addend is already supported by the
        // unchanged printer. Reuse a global symbol on this existing owner.
        if(CodeOwner || !Code)
        {
            const gtirb::Node &Owner = CodeOwner ? static_cast<gtirb::Node &>(*CodeOwner)
                                                : static_cast<gtirb::Node &>(*DataOwner);
            gtirb::Symbol *Best = nullptr;
            for(auto &Symbol : Module.findSymbols(Owner))
            {
                if(!local(Symbol) && address(&Symbol)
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

    bool matches(const gtirb::SymbolicExpression &Expression, const Operand &Op) const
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

    void repairOperand(gtirb::ByteInterval &BI, const Operand &Op)
    {
        const VA Offset = Op.Field - static_cast<VA>(*BI.getAddress());
        const auto *Old = BI.getSymbolicExpression(Offset);
        bool Difference = false, Retype = false;
        gtirb::SymAttributeSet Attributes{gtirb::SymAttribute::PCREL};
        if(Old)
        {
            if(!matches(*Old, Op))
            {
                ++Stats.Conflicts;
                return;
            }
            if(const auto *Value = std::get_if<gtirb::SymAddrConst>(Old))
            {
                if(!Op.Control || (Value->Sym && codeSymbol(*Value->Sym)))
                    return;
                Retype = true;
                Attributes = Value->Attributes;
            }
            else
            {
                Difference = true;
                Attributes = std::get<gtirb::SymAddrAddr>(*Old).Attributes;
            }
        }
        auto *TargetSymbol = anchor(Op.Target, Op.Control);
        const auto Base = address(TargetSymbol);
        if(!Base || Op.Target > static_cast<VA>(INT64_MAX))
        {
            ++Stats.Unresolved;
            return;
        }
        const int64_t Addend = static_cast<int64_t>(Op.Target) - *Base;
        Attributes.insert(gtirb::SymAttribute::PCREL);
        // Only now replace the expression; a failed anchor lookup cannot
        // erase an existing rel32 field or change its raw displacement.
        BI.addSymbolicExpression<gtirb::SymAddrConst>(Offset, Addend, TargetSymbol, Attributes);
        auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        if(!Sizes)
        {
            Module.addAuxData<gtirb::schema::SymbolicExpressionSizes>({});
            Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        }
        (*Sizes)[gtirb::Offset(BI.getUUID(), Offset)] = Op.Width;
        if(Op.WidthMarker)
        {
            auto *Widths = Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
            if(!Widths)
            {
                Module.addAuxData<gtirb::schema::MasmPCRelativeBranches>({});
                Widths = Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
            }
            Widths->emplace(gtirb::Offset(BI.getUUID(),
                Op.Instruction - static_cast<VA>(*BI.getAddress())), Op.Width);
        }
        if(Difference) ++Stats.ConvertedDifferences;
        else if(Retype) ++Stats.RetypedBranchTargets;
        else if(Op.Control) ++Stats.FilledBranches;
        else ++Stats.FilledRipOperands;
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
        // A late recovered block has no original outgoing graph. Do not
        // replace an already selected graph or invent an interior target node.
        if(Vertex && boost::out_degree(*Vertex, CFG) != 0)
            return;
        const auto *Expression = Block.getByteInterval()->getSymbolicExpression(
            Op.Field - static_cast<VA>(*Block.getByteInterval()->getAddress()));
        if(!Expression || !matches(*Expression, Op)) return;
        if(auto *Target = exactCode(Op.Target))
        {
            auto Edge = gtirb::addEdge(&Block, Target, CFG);
            CFG[*Edge] = std::make_tuple(
                Op.Conditional ? gtirb::ConditionalEdge::OnTrue : gtirb::ConditionalEdge::OnFalse,
                gtirb::DirectEdge::IsDirect,
                Op.Call ? gtirb::EdgeType::Call : gtirb::EdgeType::Branch);
            ++Stats.CfgEdges;
        }
        if(Op.Conditional)
        {
            if(auto *Next = exactCode(Op.Next))
            {
                auto Edge = gtirb::addEdge(&Block, Next, CFG);
                CFG[*Edge] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
                    gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Fallthrough);
                ++Stats.CfgEdges;
            }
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
        while(Remaining && cs_disasm_iter(Handle, &Bytes, &Remaining, &PC, Instruction))
        {
            const auto &X = Instruction->detail->x86;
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
                   && X.operands[I].mem.base == X86_REG_RIP && X.encoding.disp_size == 4)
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
        for(const auto &Op : Operands) repairOperand(*BI, Op);
        for(const auto &Op : Operands) fillTerminalCfg(Block, Op);
    }

public:
    Repair(gtirb::Context &C, gtirb::Module &M)
        : Context(C), Module(M),
          OffsetAliases(M.getAuxData<gtirb::schema::MasmPCRelativeOffsets>())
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
