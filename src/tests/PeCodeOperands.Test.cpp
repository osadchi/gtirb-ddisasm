#include <gtest/gtest.h>
#include "../passes/PeCodeOperands.h"
#include "../passes/SymbolicExpressionIntervals.h"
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
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::MasmPCRelativeAliases>();
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::MasmAddressAliases>();
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::MasmDataLabelOffsets>();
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

TEST_F(PeCodeOperands, OverlapBeforeDisplacementVetoesInsertion)
{
    raw(0, {0x48,0x8d,0x05,0x19,0,0,0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 4);
    auto *S = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(2, 0, S, gtirb::SymAttributeSet{});
    Module->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(Bytes->getUUID(),2),uint64_t{4}}});
    EXPECT_EQ(repair().Conflicts, 1);
    EXPECT_NE(Bytes->getSymbolicExpression(2), nullptr);
    EXPECT_EQ(Bytes->getSymbolicExpression(3), nullptr);
}

TEST_F(PeCodeOperands, OverlapAfterDisplacementVetoesInsertion)
{
    raw(0, {0x48,0x8d,0x05,0x19,0,0,0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 4);
    auto *S = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(6, 0, S, gtirb::SymAttributeSet{});
    Module->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(Bytes->getUUID(),6),uint64_t{4}}});
    EXPECT_EQ(repair().Conflicts, 1);
    EXPECT_NE(Bytes->getSymbolicExpression(6), nullptr);
    EXPECT_EQ(Bytes->getSymbolicExpression(3), nullptr);
}

TEST_F(PeCodeOperands, AdjacentFieldDoesNotVetoDisplacement)
{
    raw(0, {0x48,0x8d,0x05,0x19,0,0,0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 4);
    auto *S = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(7, 0, S, gtirb::SymAttributeSet{});
    Module->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(Bytes->getUUID(),7),uint64_t{4}}});
    const auto Stats = repair();
    EXPECT_EQ(Stats.Conflicts, 0);
    EXPECT_EQ(Stats.FilledRipOperands, 1);
    EXPECT_EQ(value(3), Base + 32);
    EXPECT_NE(Bytes->getSymbolicExpression(7), nullptr);
}

TEST_F(PeCodeOperands, NativeFieldWidthOverridesStaleAuxSize)
{
    raw(0, {0x48,0x8d,0x05,0x19,0,0,0, 0x48,0x8d,0x05,0x22,0,0,0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 14);
    auto *A = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 4);
    Bytes->addBlock<gtirb::DataBlock>(Context, 48, 4);
    auto *S = Module->addSymbol(Context, A, "first");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 0, S, gtirb::SymAttributeSet{});
    Module->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(Bytes->getUUID(),3),uint64_t{8}}});
    const auto Stats = repair();
    EXPECT_EQ(Stats.Conflicts, 0);
    EXPECT_EQ(Stats.FilledRipOperands, 1);
    EXPECT_EQ(value(10), Base + 48);
}

TEST_F(PeCodeOperands, WordMemoryOperandStillHasFourByteDisplacement)
{
    raw(0, {0x66,0x8b,0x05,0x19,0,0,0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    Bytes->addBlock<gtirb::DataBlock>(Context, 32, 2);
    const auto Stats = repair();
    EXPECT_EQ(Stats.FilledRipOperands, 1);
    EXPECT_EQ(value(3), Base + 32);
    const auto *Sizes = Module->getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    ASSERT_NE(Sizes, nullptr);
    EXPECT_EQ(Sizes->at(gtirb::Offset(Bytes->getUUID(),3)), 4);
}

TEST_F(PeCodeOperands, LateIntervalQueryUsesNativeWidthWithoutCallerDecoder)
{
    raw(0, {0x66,0x8b,0x05,0x19,0,0,0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *S = Module->addSymbol(Context, gtirb::Addr(Base + 32), "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 0, S, gtirb::SymAttributeSet{});
    Module->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(Bytes->getUUID(),3),uint64_t{1}}});
    ddisasm::SymbolicExpressionIntervals Intervals(*Module);
    EXPECT_TRUE(Intervals.overlaps(*Bytes, 6, 4));
    EXPECT_FALSE(Intervals.overlaps(*Bytes, 7, 4));
    Module->getAuxData<gtirb::schema::SymbolicExpressionSizes>()->begin()->second = 8;
    ddisasm::SymbolicExpressionIntervals WideAux(*Module);
    EXPECT_FALSE(WideAux.overlaps(*Bytes, 7, 4));
}

TEST_F(PeCodeOperands, NativeConditionalFallthroughDoesNotHideMissingBranch)
{
    raw(0, {0x75,0x1e});
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 2);
    auto *Next = Bytes->addBlock<gtirb::CodeBlock>(Context, 2, 1);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto Edge = gtirb::addEdge(Source, Next, IR->getCFG());
    const auto Label = std::make_tuple(gtirb::ConditionalEdge::OnTrue,
        gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Fallthrough);
    IR->getCFG()[*Edge] = Label;
    const auto Stats = repair();
    EXPECT_EQ(Stats.CfgEdges, 1);
    EXPECT_EQ(Stats.CfgConflicts, 0);
    EXPECT_EQ(IR->getCFG()[*Edge], Label);
    EXPECT_EQ(boost::out_degree(*gtirb::getVertex(Source, IR->getCFG()), IR->getCFG()), 2);
    EXPECT_EQ(repair().CfgEdges, 0);
    (void)Target;
}

TEST_F(PeCodeOperands, IntervalIndexFindsWideAndNewFieldsWithoutExactStart)
{
    auto *S = Module->addSymbol(Context, gtirb::Addr(Base + 32), "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(2, 0, S, gtirb::SymAttributeSet{});
    Module->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(Bytes->getUUID(),2),uint64_t{30}}});
    ddisasm::SymbolicExpressionIntervals Intervals(*Module);
    EXPECT_TRUE(Intervals.overlaps(*Bytes, 28, 4));
    EXPECT_FALSE(Intervals.overlaps(*Bytes, 32, 4));
    Intervals.inserted(*Bytes, 32, 4);
    EXPECT_TRUE(Intervals.overlaps(*Bytes, 35, 4));
    EXPECT_FALSE(Intervals.overlaps(*Bytes, 36, 4));
    // An explicit replacement must supersede the original width too.
    Intervals.inserted(*Bytes, 2, 4);
    EXPECT_FALSE(Intervals.overlaps(*Bytes, 8, 4));
}

TEST_F(PeCodeOperands, UnknownExpressionWidthIsNotAnEmptySlot)
{
    auto *S = Module->addSymbol(Context, gtirb::Addr(Base + 32), "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(2, 0, S, gtirb::SymAttributeSet{});
    ddisasm::SymbolicExpressionIntervals Intervals(*Module);
    EXPECT_TRUE(Intervals.overlaps(*Bytes, 3, 4));
    EXPECT_FALSE(Intervals.overlaps(*Bytes, 0, 2));
}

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
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(1), Base + 54);
}

TEST_F(PeCodeOperands, ForeignCodeAnchorWithCorrectNumberIsRepaired)
{
    call(0, Base + 32);
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Other = Bytes->addBlock<gtirb::CodeBlock>(Context, 16, 1);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto *Wrong = Module->addSymbol(Context, Other, "other");
    auto *Right = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, 16, Wrong,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1)).Sym, Right);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(1), Base + 48);
    Bytes->addBlock(24, Other);
    Bytes->addBlock(8, Source);
    EXPECT_EQ(value(1), Base + 48);
    EXPECT_EQ(value(1) - static_cast<uint64_t>(*Source->getAddress()) - 5, 35);
}

TEST_F(PeCodeOperands, IntegralRipSymbolGetsRealTargetDependency)
{
    raw(0, {0x48, 0x8d, 0x05, 0x19, 0, 0, 0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 8);
    auto *Numeric = Module->addSymbol(Context, gtirb::Addr(Base + 32), "numeric");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 0, Numeric,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    EXPECT_EQ(value(3), Base + 32);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(3), Base + 48);
    EXPECT_EQ(static_cast<uint64_t>(*Numeric->getAddress()), Base + 32);
}

TEST_F(PeCodeOperands, LinkerImageBaseDosHeaderOperandIsAnExplicitAbiException)
{
    Module->setPreferredAddr(gtirb::Addr(Base));
    Bytes->setAddress(gtirb::Addr(Base + 0x1000));
    raw(0, {0x48, 0x8b, 0x05, 0, 0, 0, 0});
    const int32_t Displacement = 60 - 0x1000 - 7;
    std::memcpy(Bytes->rawBytes<uint8_t>() + 3, &Displacement, 4);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *ImageBase = Module->addSymbol(Context, Module->addProxyBlock(Context), "__ImageBase");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 60, ImageBase,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    const auto Stats = repair();
    EXPECT_EQ(Stats.ReanchoredOperands, 0);
    EXPECT_EQ(Stats.Conflicts, 0);
    EXPECT_EQ(Stats.Unresolved, 0);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(3)).Sym, ImageBase);
}

TEST_F(PeCodeOperands, ImageBasePlusOldSectionRvaIsNotAnAbiException)
{
    Module->setPreferredAddr(gtirb::Addr(Base - 0x1000));
    raw(0, {0x48, 0x8d, 0x05, 0x19, 0, 0, 0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 8);
    auto *ImageBase = Module->addSymbol(Context, Module->addProxyBlock(Context), "__ImageBase");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 0x1020, ImageBase,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(3), Base + 48);
}

TEST_F(PeCodeOperands, RipAddendIntoDifferentDataObjectTracksThatObject)
{
    // Same failure shape as the real PE64 references: an 8-byte .data anchor
    // plus 24 reaches another independently owned 8-byte object.
    raw(0, {0x48, 0x8d, 0x05, 0x21, 0, 0, 0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Other = Bytes->addBlock<gtirb::DataBlock>(Context, 16, 8);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 40, 8);
    auto *Wrong = Module->addSymbol(Context, Other, "other");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 24, Wrong,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    EXPECT_EQ(value(3), Base + 40);
    EXPECT_EQ(repair().ReanchoredOperands, 0);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(3), Base + 48);
    Bytes->addBlock(24, Other);
    EXPECT_EQ(value(3), Base + 48);
}

TEST_F(PeCodeOperands, ExactAtEndOfOtherBlockIsNotChosenAsTarget)
{
    call(0, Base + 32);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Other = Bytes->addBlock<gtirb::CodeBlock>(Context, 16, 16);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *Wrong = Module->addSymbol(Context, Other, "aaa_end");
    Module->removeSymbol(Wrong);
    Wrong->setAtEnd(true);
    Module->addSymbol(Wrong);
    auto *Right = Module->addSymbol(Context, Target, "zzz_target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, 0, Wrong,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1)).Sym, Right);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(1), Base + 48);
    EXPECT_TRUE(Wrong->getAtEnd());
    EXPECT_EQ(static_cast<uint64_t>(*Wrong->getAddress()), Base + 32);
}

TEST_F(PeCodeOperands, ReanchorPreservesExistingNonPcrelAttributes)
{
    raw(0, {0x48, 0x8d, 0x05, 0x21, 0, 0, 0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Other = Bytes->addBlock<gtirb::DataBlock>(Context, 16, 8);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 40, 8);
    auto *Wrong = Module->addSymbol(Context, Other, "other");
    const gtirb::SymAttributeSet Attributes{};
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 24, Wrong, Attributes);
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    const auto &E = std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(3));
    EXPECT_EQ(E.Attributes, Attributes);
    EXPECT_EQ(value(3), Base + 40);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(3), Base + 48);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(3)).Attributes, Attributes);
}

TEST_F(PeCodeOperands, OffsetAliasMustFollowItsActualAuxDataOwner)
{
    call(0, Base + 32);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 16, 8);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *Alias = Module->addSymbol(Context, gtirb::Addr(Base + 32), "alias");
    auto *Right = Module->addSymbol(Context, Target, "target");
    Module->addAuxData<gtirb::schema::MasmPCRelativeOffsets>(
        {{Alias->getUUID(), gtirb::Offset(Bytes->getUUID(), 16)}});
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, 0, Alias,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1)).Sym, Right);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(1), Base + 48);
}

TEST_F(PeCodeOperands, RealOffsetAliasWithContainingAddendIsPreserved)
{
    call(0, Base + 38);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    Bytes->addBlock<gtirb::DataBlock>(Context, 32, 22);
    auto *Alias = Module->addSymbol(Context, gtirb::Addr(Base + 34), "alias");
    Module->addAuxData<gtirb::schema::MasmPCRelativeOffsets>(
        {{Alias->getUUID(), gtirb::Offset(Bytes->getUUID(), 32)}});
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, 4, Alias,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 0);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1)).Sym, Alias);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1)).Offset, 4);
}

TEST_F(PeCodeOperands, RelativeAliasUsesCanonicalOwnerNotItsNumericalValue)
{
    raw(0, {0x48, 0x8d, 0x05, 0x19, 0, 0, 0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Other = Bytes->addBlock<gtirb::DataBlock>(Context, 16, 8);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 8);
    auto *Wrong = Module->addSymbol(Context, Other, "other");
    auto *Alias = Module->addSymbol(Context, gtirb::Addr(Base + 32), "alias");
    Module->addAuxData<gtirb::schema::MasmPCRelativeAliases>(
        {{Alias->getUUID(), Wrong->getUUID()}});
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 0, Alias,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(3), Base + 48);
}

TEST_F(PeCodeOperands, AddressAliasOverridesItsApparentReferent)
{
    call(0, Base + 32);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Other = Bytes->addBlock<gtirb::CodeBlock>(Context, 16, 16);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *Wrong = Module->addSymbol(Context, Other, "other_end");
    Module->removeSymbol(Wrong);
    Wrong->setAtEnd(true);
    Module->addSymbol(Wrong);
    auto *Alias = Module->addSymbol(Context, Target, "alias");
    Module->addAuxData<gtirb::schema::MasmAddressAliases>(
        {{Alias->getUUID(), Wrong->getUUID()}});
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, 0, Alias,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    EXPECT_NE(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(1)).Sym, Alias);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(1), Base + 48);
}

TEST_F(PeCodeOperands, RealTypedDataOffsetAliasIsPreserved)
{
    raw(0, {0x48, 0x8d, 0x05, 0x19, 0, 0, 0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    Bytes->addBlock<gtirb::DataBlock>(Context, 32, 8);
    auto *Alias = Module->addSymbol(Context, gtirb::Addr(Base + 32), "typed_alias");
    Module->addAuxData<gtirb::schema::MasmDataLabelOffsets>(
        {{Alias->getUUID(), {gtirb::Offset(Bytes->getUUID(), 32), 4}}});
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 0, Alias,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 0);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(3)).Sym, Alias);
}

TEST_F(PeCodeOperands, AliasCycleCannotConserveWrongOwnerOrRecurseForever)
{
    raw(0, {0x48, 0x8d, 0x05, 0x19, 0, 0, 0});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 7);
    auto *Target = Bytes->addBlock<gtirb::DataBlock>(Context, 32, 8);
    auto *A = Module->addSymbol(Context, gtirb::Addr(Base + 32), "a");
    auto *B = Module->addSymbol(Context, gtirb::Addr(Base + 32), "b");
    Module->addAuxData<gtirb::schema::MasmPCRelativeAliases>(
        {{A->getUUID(), B->getUUID()}, {B->getUUID(), A->getUUID()}});
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(3, 0, A,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ReanchoredOperands, 1);
    Bytes->addBlock(48, Target);
    EXPECT_EQ(value(3), Base + 48);
}

TEST_F(PeCodeOperands, ConditionalCfgAddsMissingFallthrough)
{
    raw(0, {0x75, 0x1e});
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 2);
    auto *Next = Bytes->addBlock<gtirb::CodeBlock>(Context, 2, 1);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto Edge = gtirb::addEdge(Source, Target, IR->getCFG());
    IR->getCFG()[*Edge] = std::make_tuple(gtirb::ConditionalEdge::OnTrue,
        gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Branch);
    EXPECT_EQ(repair().CfgEdges, 1);
    EXPECT_EQ(boost::num_edges(IR->getCFG()), 2);
    EXPECT_EQ(repair().CfgEdges, 0);
    EXPECT_TRUE(gtirb::getVertex(Next, IR->getCFG()));
}

TEST_F(PeCodeOperands, ConditionalCfgAddsMissingBranchBesideFallthrough)
{
    raw(0, {0x75, 0x1e});
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 2);
    auto *Next = Bytes->addBlock<gtirb::CodeBlock>(Context, 2, 1);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto Edge = gtirb::addEdge(Source, Next, IR->getCFG());
    const auto Label = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Fallthrough);
    IR->getCFG()[*Edge] = Label;
    EXPECT_EQ(repair().CfgEdges, 1);
    EXPECT_EQ(boost::num_edges(IR->getCFG()), 2);
    EXPECT_EQ(IR->getCFG()[*Edge], Label);
    EXPECT_EQ(repair().CfgEdges, 0);
}

TEST_F(PeCodeOperands, DifferenceWithWrongSourceDependencyBecomesRealBranch)
{
    call(0, Base + 32);
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Other = Bytes->addBlock<gtirb::CodeBlock>(Context, 16, 8);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *From = Module->addSymbol(Context, Other, "wrong_source");
    auto *To = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrAddr>(1, 1, 11, To, From,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().ConvertedDifferences, 1);
    Bytes->addBlock(48, Target);
    Bytes->addBlock(8, Source);
    EXPECT_EQ(value(1) - static_cast<uint64_t>(*Source->getAddress()) - 5, 35);
    Bytes->addBlock(24, Other);
    EXPECT_EQ(value(1) - static_cast<uint64_t>(*Source->getAddress()) - 5, 35);
}

TEST_F(PeCodeOperands, ConflictingSelectedCallEdgeIsNotReplaced)
{
    call(0, Base + 32);
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Other = Bytes->addBlock<gtirb::CodeBlock>(Context, 16, 1);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto Edge = gtirb::addEdge(Source, Other, IR->getCFG());
    const auto Label = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Call);
    IR->getCFG()[*Edge] = Label;
    const auto Stats = repair();
    EXPECT_EQ(Stats.CfgEdges, 0);
    EXPECT_EQ(Stats.CfgConflicts, 1);
    EXPECT_EQ(IR->getCFG()[*Edge], Label);
    EXPECT_EQ(boost::num_edges(IR->getCFG()), 1);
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

TEST_F(PeCodeOperands, ExistingJneGetsWidthWithoutLosingInteriorAddend)
{
    raw(0, {0x75, 0x24}); // SHORT: Base+2+36 = Base+38
    raw(8, {0x0f, 0x85, 0x18, 0, 0, 0}); // NEAR: Base+14+24
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 2);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 8, 6);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *To = Module->addSymbol(Context, Target, "target");
    for(const auto Offset : {1, 10})
        Bytes->addSymbolicExpression<gtirb::SymAddrConst>(Offset, 6, To,
            gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    const auto Stats = repair();
    EXPECT_EQ(Stats.BranchWidths, 2);
    EXPECT_EQ(Stats.FilledBranches, 0);
    const auto *Widths = Module->getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    ASSERT_NE(Widths, nullptr);
    EXPECT_EQ(Widths->at(gtirb::Offset(Bytes->getUUID(), 0)), 1);
    EXPECT_EQ(Widths->at(gtirb::Offset(Bytes->getUUID(), 8)), 4);
    for(const auto Offset : {1, 10})
    {
        EXPECT_EQ(value(Offset), Base + 38);
        const auto &E = std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(Offset));
        EXPECT_EQ(E.Sym, To);
        EXPECT_EQ(E.Offset, 6);
    }
    EXPECT_EQ(repair().BranchWidths, 0);
}

TEST_F(PeCodeOperands, RawJneWidthReplacesStaleHintButNotAtEndTarget)
{
    raw(0, {0x0f, 0x85, 0x20, 0, 0, 0}); // Base+38
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 6);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *To = Module->addSymbol(Context, Target, "target");
    Module->removeSymbol(To);
    To->setAtEnd(true);
    Module->addSymbol(To);
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(2, -2, To,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    const gtirb::Offset Location(Bytes->getUUID(), 0);
    Module->addAuxData<gtirb::schema::MasmPCRelativeBranches>({{Location, 1}});
    EXPECT_EQ(repair().BranchWidths, 1);
    EXPECT_EQ(Module->getAuxData<gtirb::schema::MasmPCRelativeBranches>()->at(Location), 4);
    EXPECT_EQ(value(2), Base + 38);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*Bytes->getSymbolicExpression(2)).Sym, To);
    EXPECT_TRUE(To->getAtEnd());
}

TEST_F(PeCodeOperands, ConflictingJneDoesNotGainAWidthHint)
{
    raw(0, {0x75, 0x24});
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 2);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 8);
    auto *To = Module->addSymbol(Context, Target, "target");
    Bytes->addSymbolicExpression<gtirb::SymAddrConst>(1, 0, To);
    EXPECT_EQ(repair().Conflicts, 1);
    EXPECT_EQ(Module->getAuxData<gtirb::schema::MasmPCRelativeBranches>(), nullptr);
    EXPECT_EQ(value(1), Base + 32);
}

TEST_F(PeCodeOperands, ExistingJeAndJmpGetWidthsButOtherJccDoesNot)
{
    raw(0, {0x74, 0x1e});
    raw(8, {0xe9, 0x13, 0, 0, 0});
    raw(16, {0x73, 0x0e}); // JAE has no width marker in this ABI.
    Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 2);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 8, 5);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 16, 2);
    auto *Target = Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto *To = Module->addSymbol(Context, Target, "target");
    for(const auto Offset : {1, 9, 17})
        Bytes->addSymbolicExpression<gtirb::SymAddrConst>(Offset, 0, To,
            gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    EXPECT_EQ(repair().BranchWidths, 2);
    const auto *Widths = Module->getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    ASSERT_NE(Widths, nullptr);
    EXPECT_EQ(Widths->size(), 2);
    EXPECT_EQ(Widths->at(gtirb::Offset(Bytes->getUUID(), 0)), 1);
    EXPECT_EQ(Widths->at(gtirb::Offset(Bytes->getUUID(), 8)), 4);
}

TEST_F(PeCodeOperands, ExistingFallthroughIsPreservedAndMissingCallIsAdded)
{
    call(0, Base + 32);
    auto *Source = Bytes->addBlock<gtirb::CodeBlock>(Context, 0, 5);
    auto *Next = Bytes->addBlock<gtirb::CodeBlock>(Context, 5, 1);
    Bytes->addBlock<gtirb::CodeBlock>(Context, 32, 1);
    auto Edge = gtirb::addEdge(Source, Next, IR->getCFG());
    const auto Label = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Fallthrough);
    IR->getCFG()[*Edge] = Label;
    EXPECT_EQ(repair().CfgEdges, 1);
    EXPECT_EQ(IR->getCFG()[*Edge], Label);
    EXPECT_EQ(boost::num_edges(IR->getCFG()), 2);
    EXPECT_EQ(repair().CfgEdges, 0);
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
