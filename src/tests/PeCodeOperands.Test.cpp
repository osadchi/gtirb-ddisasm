#include <gtest/gtest.h>
#include "../passes/PeCodeOperands.h"
#include "../AuxDataSchema.h"
#include <cstring>

namespace
{
class PeCodeOperands : public testing::Test
{
protected:
    static constexpr uint64_t Base = 0x140001000;
    gtirb::Context Context;
    gtirb::IR *IR = gtirb::IR::Create(Context);
    gtirb::Module *Module = IR->addModule(Context, "native-test");
    gtirb::Section *Text = Module->addSection(Context, ".text");
    gtirb::ByteInterval *Bytes = nullptr;

    void SetUp() override
    {
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::MasmPCRelativeOffsets>();
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::MasmPCRelativeBranches>();
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::SymbolicExpressionSizes>();
        Module->setFileFormat(gtirb::FileFormat::PE);
        Module->setISA(gtirb::ISA::X64);
        Text->addFlag(gtirb::SectionFlag::Executable);
        Text->addFlag(gtirb::SectionFlag::Readable);
        Text->addFlag(gtirb::SectionFlag::Loaded);
        const std::vector<uint8_t> Raw(64, 0xcc);
        Bytes = Text->addByteInterval(Context, gtirb::Addr(Base), Raw.begin(), Raw.end());
    }
    void raw(uint64_t Offset, std::initializer_list<uint8_t> Data)
    {
        std::copy(Data.begin(), Data.end(), Bytes->rawBytes<uint8_t>() + Offset);
    }
    void call(uint64_t Offset, uint64_t Target)
    {
        Bytes->rawBytes<uint8_t>()[Offset] = 0xe8;
        const int32_t Displacement = static_cast<int32_t>(Target - (Base + Offset + 5));
        std::memcpy(Bytes->rawBytes<uint8_t>() + Offset + 1, &Displacement, 4);
    }
    uint64_t value(uint64_t Offset)
    {
        const auto *E = Bytes->getSymbolicExpression(Offset);
        EXPECT_NE(E, nullptr);
        const auto *S = E ? std::get_if<gtirb::SymAddrConst>(E) : nullptr;
        EXPECT_NE(S, nullptr);
        if(!S || !S->Sym || !S->Sym->getAddress()) return 0;
        return static_cast<uint64_t>(*S->Sym->getAddress()) + S->Offset;
    }
    auto repair() { return ddisasm::repairPeX64CodeOperands(Context, *Module); }
};

TEST_F(PeCodeOperands, ConvertsRawDifferenceOnlyInsideCompleteCode)
{
    call(0, Base + 32);
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto *From = Module->addSymbol(Context, Source, "source");
    auto *To = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrAddr>(1, 1, -5, To, From,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    const auto Stats = repair();
    EXPECT_EQ(Stats.ConvertedDifferences, 1);
    EXPECT_EQ(value(1), Base + 32);
    EXPECT_EQ(Stats.CfgEdges, 1);
    EXPECT_EQ(repair().ConvertedDifferences, 0);
    EXPECT_EQ(repair().CfgEdges, 0);
}

TEST_F(PeCodeOperands, LeavesDataRel32AndRvaFieldsUntouched)
{
    call(0, Base + 32);
    auto *Source = Bytes->addBlock<gtirb::DataBlock>(Context, 0, 8);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto *From = Module->addSymbol(Context, Source, "source");
    auto *To = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrAddr>(1, 1, -5, To, From,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    Bytes->addSymbolicExpression<gtirb::SymAddrAddr>(4, 1, 0, To, From);
    repair();
    EXPECT_TRUE(std::holds_alternative<gtirb::SymAddrAddr>(*Bytes->getSymbolicExpression(1)));
    EXPECT_TRUE(std::holds_alternative<gtirb::SymAddrAddr>(*Bytes->getSymbolicExpression(4)));
}

TEST_F(PeCodeOperands, DataTypedCallGetsExactAliasWithoutNewBlocks)
{
    call(0, Base + 38);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Data = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 22);
    auto *Symbol = Module->addSymbol(Context, Data, "data");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, 6, Symbol,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    const auto Stats = repair();
    EXPECT_EQ(Stats.RetypedBranchTargets, 1);
    EXPECT_EQ(Stats.OffsetAliases, 1);
    EXPECT_EQ(value(1), Base + 38);
    EXPECT_EQ(std::distance(Bytes->code_blocks().begin(), Bytes->code_blocks().end()), 1);
    EXPECT_EQ(Data->getSize(), 22);
    const auto *E = std::get_if<gtirb::SymAddrConst>(Bytes->getSymbolicExpression(1));
    ASSERT_NE(E, nullptr);
    EXPECT_EQ(E->Offset, 0);
    const auto *Aliases = Module->getAuxData<gtirb::schema::MasmPCRelativeOffsets>();
    ASSERT_NE(Aliases, nullptr);
    EXPECT_EQ(Aliases->at(E->Sym->getUUID()).Displacement, 38);
    EXPECT_EQ(repair().RetypedBranchTargets, 0);
}

TEST_F(PeCodeOperands, CorrectCodeAddendAndAtEndArePreserved)
{
    call(0, Base + 38);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *To = Module->addSymbol(Context, Target, "target");
    // AtEnd is already included in getAddress(); never add the size twice.
    Module->removeSymbol(To);
    To->setAtEnd(true);
    Module->addSymbol(To);
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, -2, To,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    const auto Stats = repair();
    EXPECT_EQ(Stats.RetypedBranchTargets, 0);
    EXPECT_EQ(value(1), Base + 38);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1)).Sym, To);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1)).Offset, -2);
}

TEST_F(PeCodeOperands, MissingRipUsesExactContainingDataAddend)
{
    raw(0, {0x48, 0x8d, 0x05, 0x1f, 0, 0, 0, 0xc3}); // next+31 = Base+38
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 8);
    auto *Data = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 22);
    auto *To = Module->addSymbol(Context, Data, "data");
    const auto Stats = repair();
    EXPECT_EQ(Stats.FilledRipOperands, 1);
    EXPECT_EQ(value(3), Base + 38);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(3)).Sym, To);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(3)).Offset, 6);
}

TEST_F(PeCodeOperands, IncompleteDecodeDoesNotPartiallyRepair)
{
    call(0, Base + 32);
    raw(5, {0x0f});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 6);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    EXPECT_EQ(repair().IncompleteBlocks, 1);
    EXPECT_EQ(Bytes->getSymbolicExpression(1), nullptr);
}

TEST_F(PeCodeOperands, OverlappingDataVetoesCodeOperandRepair)
{
    call(0, Base + 32);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    Bytes->addBlock<gtirb::DataBlock>(Context, 1, 4);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    repair();
    EXPECT_EQ(Bytes->getSymbolicExpression(1), nullptr);
}

TEST_F(PeCodeOperands, ConflictingExpressionIsNotReplacedByNameOrZeroAddend)
{
    call(0, Base + 38);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *To = Module->addSymbol(Context, Target, "PD_00001026");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, 0, To);
    EXPECT_EQ(repair().Conflicts, 1);
    EXPECT_EQ(value(1), Base + 32);
}

TEST_F(PeCodeOperands, UnmappedTargetDoesNotCreateSymbols)
{
    call(0, Base + 1024);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    EXPECT_EQ(repair().Unresolved, 1);
    EXPECT_EQ(Bytes->getSymbolicExpression(1), nullptr);
    EXPECT_TRUE(Module->symbols().empty());
}

TEST_F(PeCodeOperands, Ia32RemainsUnchanged)
{
    Module->setISA(gtirb::ISA::IA32);
    call(0, Base + 32);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    repair();
    EXPECT_EQ(Bytes->getSymbolicExpression(1), nullptr);
}

TEST_F(PeCodeOperands, MissingJneGetsSymbolWidthAndBothCfgEdges)
{
    raw(0, {0x75, 0x1e});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 2);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 2, 1);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    const auto Stats = repair();
    EXPECT_EQ(Stats.FilledBranches, 1);
    EXPECT_EQ(Stats.CfgEdges, 2);
    EXPECT_EQ(value(1), Base + 32);
    const auto *Widths = Module->getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    ASSERT_NE(Widths, nullptr);
    EXPECT_EQ(Widths->at(gtirb::Offset(Bytes->getUUID(), 0)), 1);
    EXPECT_EQ(repair().CfgEdges, 0);
}

TEST_F(PeCodeOperands, ExistingSelectedCfgIsNotReplaced)
{
    call(0, Base + 32);
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Next = Bytes->addBlock<gtirb::CodeBlock>(Context, 5, 1);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto Edge = gtirb::addEdge(Source, Next, IR->getCFG());
    const auto Label = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Fallthrough);
    IR->getCFG()[*Edge] = Label;
    EXPECT_EQ(repair().CfgEdges, 0);
    EXPECT_EQ(IR->getCFG()[*Edge], Label);
    EXPECT_EQ(boost::num_edges(IR->getCFG()), 1);
}

TEST_F(PeCodeOperands, MissingOperandDoesNotBorrowLocalSymbolFromAnotherProc)
{
    call(0, Base + 38);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *Local = Module->addSymbol(Context, Target, ".L_target");
    EXPECT_EQ(repair().FilledBranches, 1);
    EXPECT_EQ(value(1), Base + 38);
    const auto &Expression = std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1));
    EXPECT_NE(Expression.Sym, Local);
    EXPECT_EQ(Expression.Sym->getReferent<gtirb::CodeBlock>(), Target);
    EXPECT_EQ(Expression.Offset, 6);
}

TEST_F(PeCodeOperands, ZeroAnchorsDoNotVetoRepairOrChangeBytes)
{
    call(0, Base + 32);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 2, 0);
    Bytes->addBlock<gtirb::DataBlock>(Context, 3, 0);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    const std::vector<uint8_t> Before(Bytes->rawBytes<uint8_t>(),
        Bytes->rawBytes<uint8_t>() + Bytes->getInitializedSize());
    EXPECT_EQ(repair().FilledBranches, 1);
    EXPECT_TRUE(std::equal(Before.begin(), Before.end(), Bytes->rawBytes<uint8_t>()));
    EXPECT_EQ(Bytes->getSize(), 64);
}

TEST_F(PeCodeOperands, ConflictingDifferenceIsPreserved)
{
    call(0, Base + 38);
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *From = Module->addSymbol(Context, Source, "source");
    auto *To = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrAddr>(1, 1, -5, To, From,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().Conflicts, 1);
    EXPECT_TRUE(std::holds_alternative<gtirb::SymAddrAddr>(*Bytes->getSymbolicExpression(1)));
}
}
