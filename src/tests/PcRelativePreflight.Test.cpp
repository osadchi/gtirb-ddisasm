#include "../passes/PcRelativePreflight.h"
#include "../passes/PcRelativeAtomicPlan.h"

#include <gtest/gtest.h>
#include <gtirb/gtirb.hpp>

#include <limits>
#include <sstream>
#include <string>
#include <vector>

TEST(Unit_PcRelativePreflight, ReportsEveryIndependentFailureForOneCandidate)
{
    ddisasm::pcrel::CandidateEvidence Evidence;
    Evidence.ValidOperandExtent = false;
    Evidence.OpcodeMatchesKind = false;
    Evidence.EncodedTargetMatches = false;
    Evidence.SourceSpanMaterializable = false;
    Evidence.OperandInterval = false;
    Evidence.TargetInstructionBoundary = false;
    Evidence.TargetOwner = false;
    Evidence.OwnerFunction = false;
    Evidence.TargetSpanMaterializable = false;
    Evidence.TargetAnchorMaterializable = false;

    const std::vector<std::string> Failures =
        ddisasm::pcrel::failureClasses(Evidence, true);

    EXPECT_EQ(Failures,
              (std::vector<std::string>{
                  "invalid_operand_extent",
                  "opcode_width_mismatch",
                  "encoded_target_mismatch",
                  "source_span_not_materializable",
                  "operand_interval_invalid",
                  "target_missing_instruction_boundary",
                  "target_missing_unique_owner",
                  "target_owner_function_missing",
                  "target_span_not_materializable",
                  "target_anchor_not_materializable"}));
}

TEST(Unit_PcRelativePreflight, DataOperandDoesNotRequireCodeOwnership)
{
    ddisasm::pcrel::CandidateEvidence Evidence;
    Evidence.TargetInstructionBoundary = false;
    Evidence.TargetOwner = false;
    Evidence.OwnerFunction = false;
    Evidence.TargetSpanMaterializable = false;

    EXPECT_TRUE(ddisasm::pcrel::failureClasses(Evidence, false).empty());
}

TEST(Unit_PcRelativePreflight, ExistingNonJccExpressionIsReplacedWhenWrong)
{
    ddisasm::pcrel::ExistingExpressionEvidence Evidence;
    Evidence.Exists = true;
    Evidence.Single = true;
    Evidence.SymAddrConst = true;
    Evidence.ExactAnchor = true;
    Evidence.ExpectedAddend = false;
    Evidence.OnlyPcRelAttribute = true;
    Evidence.ExpectedWidth = true;

    EXPECT_EQ(ddisasm::pcrel::expressionAction(Evidence, false),
              ddisasm::pcrel::ExpressionAction::Replace);
}

TEST(Unit_PcRelativePreflight, EmptyInputAndImmutablePlanGuards)
{
    EXPECT_TRUE(ddisasm::pcrel::shouldSkipEmptyInput(0, 0, 0));
    EXPECT_FALSE(ddisasm::pcrel::shouldSkipEmptyInput(1, 0, 0));
    EXPECT_TRUE(ddisasm::pcrel::isHeaderProxyTarget(
        0x103c, 0x1000, 0x2000, true));
    EXPECT_FALSE(ddisasm::pcrel::isHeaderProxyTarget(
        0x2000, 0x1000, 0x2000, true));
    EXPECT_STREQ(ddisasm::pcrel::imageBaseSymbolName(false), "__ImageBase");
    EXPECT_STREQ(ddisasm::pcrel::imageBaseSymbolName(true), "___ImageBase");
    EXPECT_EQ(ddisasm::pcrel::classifyImageBaseSymbol(1, 1),
              ddisasm::pcrel::ImageBaseSymbolStatus::Valid);
    EXPECT_EQ(ddisasm::pcrel::classifyImageBaseSymbol(1, 0),
              ddisasm::pcrel::ImageBaseSymbolStatus::AddressMismatch);
    EXPECT_FALSE(ddisasm::pcrel::spanFits(0x1018, 8, 0x101c));
    EXPECT_TRUE(ddisasm::pcrel::plannedIdentityMatches(17u, 17u));
    EXPECT_FALSE(ddisasm::pcrel::plannedIdentityMatches(17u, 18u));
    EXPECT_TRUE(ddisasm::pcrel::ownerAssignmentsConflict(0x1000, 0x2000));
    EXPECT_FALSE(ddisasm::pcrel::ownerAssignmentsConflict(0x1000, 0x1000));
    EXPECT_TRUE(ddisasm::pcrel::spansOverlap(0x1000, 8, 0x1004, 8));
    EXPECT_FALSE(ddisasm::pcrel::spansOverlap(0x1000, 4, 0x1004, 8));
    EXPECT_TRUE(ddisasm::pcrel::pcRelativeFactsConflict(
        0x2000, 0x1000, 5, 0x3000, 0x1000, 5));
    EXPECT_FALSE(ddisasm::pcrel::pcRelativeFactsConflict(
        0x2000, 0x1000, 5, 0x2000, 0x1000, 5));
    EXPECT_TRUE(ddisasm::pcrel::hasUniqueRuntimeTargetOwner(1));
    EXPECT_FALSE(ddisasm::pcrel::hasUniqueRuntimeTargetOwner(0));
    EXPECT_TRUE(ddisasm::pcrel::allowExplicitOwnerlessComponent(
        true, true, true, false, false, false, false));
    EXPECT_FALSE(ddisasm::pcrel::allowExplicitOwnerlessComponent(
        true, true, true, true, false, false, false));
    EXPECT_TRUE(ddisasm::pcrel::moveSymbolToRightSplit(false, 0x1010, 0x1010));
    EXPECT_TRUE(ddisasm::pcrel::moveSymbolToRightSplit(true, 0x1000, 0x1010));
    EXPECT_FALSE(ddisasm::pcrel::moveSymbolToRightSplit(false, 0x100f, 0x1010));
    EXPECT_TRUE(ddisasm::pcrel::preserveResidualCode(true, true));
    EXPECT_FALSE(ddisasm::pcrel::preserveResidualCode(false, true));
    EXPECT_FALSE(ddisasm::pcrel::preserveResidualCode(true, false));
    EXPECT_TRUE(ddisasm::pcrel::isAnalyzerMetadataCodeTarget(
        true, true, 0x1000, 0x1000));
    EXPECT_FALSE(ddisasm::pcrel::isAnalyzerMetadataCodeTarget(
        true, true, 0x1000, 0x2000));
    const std::vector<ddisasm::pcrel::CodeSpan> Spans{
        {0x1000, 0x1004}, {0x1004, 0x1009}};
    EXPECT_TRUE(ddisasm::pcrel::repairSpansCoverRange(
        ddisasm::pcrel::selectAnalyzerRepairSpans(
            Spans, 0x1002, 0x1008, 0x1004, 0x1009),
        0x1002, 0x1008));
    EXPECT_FALSE(ddisasm::pcrel::repairSpansCoverRange(
        {{0x1000, 0x1003}, {0x1004, 0x1009}}, 0x1002, 0x1008));
    EXPECT_TRUE(ddisasm::pcrel::repairSpansCoverRange(
        {{0x1000, 0x1005}, {0x1005, 0x1006},
         {0x1006, 0x100b}, {0x100b, 0x100d}},
        0x1004, 0x100c));
    EXPECT_TRUE(ddisasm::pcrel::uniformAlignmentBytesMatch(
        {0xcc, 0xcc}, 0xcc));
    EXPECT_FALSE(ddisasm::pcrel::uniformAlignmentBytesMatch(
        {0xcc, 0x90}, 0xcc));
    const auto Partitioned = ddisasm::pcrel::partitionCodeSpans(
        {{0x1000, 0x1010}}, {0x1006});
    ASSERT_EQ(Partitioned.size(), 2u);
    EXPECT_EQ(ddisasm::pcrel::symbolEffectiveAddressAfterPartition(
                  Partitioned, 0x1006, false),
              0x1006);
    EXPECT_EQ(ddisasm::pcrel::symbolEffectiveAddressAfterPartition(
                  Partitioned, 0x1006, true),
              0x1006);
    EXPECT_TRUE(ddisasm::pcrel::deferDataAtEndToReplacement(
        true, 0x1010, 0x1000, 0x1010, 0x1000, 0x1010, false));
    EXPECT_TRUE(ddisasm::pcrel::deferDataAtEndToReplacement(
        true, 0x1010, 0x1000, 0x1010, 0x1008, 0x1010, false));
    EXPECT_FALSE(ddisasm::pcrel::spansOverlap(0x1000, 4, 0x1010, 4));
    EXPECT_TRUE(ddisasm::pcrel::spansOverlap(0x0ff8, 0x20, 0x1010, 0x20));
    const auto Closure = ddisasm::pcrel::expandRepairClosure(
        {0x1008, 0x100c},
        {{0x1004, 0x100a}, {0x100a, 0x1010}, {0x100f, 0x1018}});
    EXPECT_EQ(Closure.Begin, 0x1004u);
    EXPECT_EQ(Closure.End, 0x1018u);
    std::optional<std::string> Encoding;
    bool HasEncoding = false;
    EXPECT_TRUE(ddisasm::pcrel::mergeConsistentEvidence(
        Encoding, HasEncoding, std::optional<std::string>("utf-8")));
    EXPECT_FALSE(ddisasm::pcrel::mergeConsistentEvidence(
        Encoding, HasEncoding, std::optional<std::string>("ascii")));
    std::optional<uint64_t> AlignmentEvidence;
    bool HasAlignmentEvidence = false;
    EXPECT_TRUE(ddisasm::pcrel::mergeConsistentEvidence(
        AlignmentEvidence, HasAlignmentEvidence,
        std::optional<uint64_t>(16)));
    EXPECT_FALSE(ddisasm::pcrel::mergeConsistentEvidence(
        AlignmentEvidence, HasAlignmentEvidence,
        std::optional<uint64_t>(32)));
    const std::vector<ddisasm::pcrel::CodeSpan> CodeThenAlignment{
        {0x1000, 0x1004}, {0x1004, 0x1006}};
    EXPECT_EQ(ddisasm::pcrel::symbolEffectiveAddressAfterPartition(
                  CodeThenAlignment, 0x1004, true),
              0x1004);
    EXPECT_EQ(ddisasm::pcrel::symbolEffectiveAddressAfterPartition(
                  CodeThenAlignment, 0x1004, false),
              0x1004);
    ddisasm::pcrel::ExistingExpressionEvidence PromotedData;
    PromotedData.Exists = true;
    PromotedData.Single = true;
    PromotedData.SymAddrConst = true;
    PromotedData.ExactAnchor = true;
    PromotedData.ExpectedAddend = true;
    PromotedData.OnlyPcRelAttribute = true;
    PromotedData.ExpectedWidth = true;
    PromotedData.ExactCodeReferent = false;
    EXPECT_EQ(ddisasm::pcrel::expressionAction(PromotedData, false),
              ddisasm::pcrel::ExpressionAction::Keep);
    EXPECT_EQ(ddisasm::pcrel::expressionAction(PromotedData, true),
              ddisasm::pcrel::ExpressionAction::Replace);
}

TEST(Unit_PcRelativePreflight,
     LastAtomicPrepareFailureLeavesSerializedGtirbIdentical)
{
    namespace Atomic = ddisasm::pcrel::atomic;
    gtirb::Context Context;
    gtirb::IR *Ir = gtirb::IR::Create(Context);
    gtirb::Module *Module = Ir->addModule(Context, "pcrel-atomic");
    gtirb::Section *Section = Module->addSection(Context, ".text");
    gtirb::ByteInterval *Interval = Section->addByteInterval(
        Context, gtirb::Addr(0x1000), 0x20);
    gtirb::CodeBlock *Code =
        Interval->addBlock<gtirb::CodeBlock>(Context, 0, 0x10);
    gtirb::DataBlock *Data =
        Interval->addBlock<gtirb::DataBlock>(Context, 0x10, 0x10);
    gtirb::Symbol *Target =
        Module->addSymbol(Context, gtirb::Addr(0x1010), "target_data");
    Target->setReferent(Data);
    (void)Code;
    (void)Target;

    std::ostringstream BeforeStream(std::ios::binary);
    Ir->save(BeforeStream);
    const std::string Before = BeforeStream.str();
    const uint64_t Fingerprint = std::hash<std::string>{}(Before);

    Atomic::ImmutableMutationPlan Plan;
    Plan.PlanId = 1;
    Plan.SourceFingerprint = Fingerprint;
    Plan.ExpectedCandidateCount = 1;
    Plan.Candidates.push_back(
        {1, Atomic::OperandKind::RipRelativeData, 1, 10, 0, 0x1000,
         5, 1, 4, 0x1010, 20, 30, false, true, true, true, true, true});
    Plan.Intervals.push_back({1, 0x1000, 0x20, 1, true});
    Plan.Blocks.push_back(
        {10, 1, 0x1000, 0x10, 10, 0, 0,
         Atomic::BlockKind::Code, true, true});
    Plan.Blocks.push_back(
        {20, 1, 0x1010, 0x10, 20, 0, 0,
         Atomic::BlockKind::Data, true, true});
    Plan.AuxData = {
        {100, Atomic::AuxDataKind::SymbolicExpressionSizes,
         Atomic::AuxDataAction::Create, false, true},
    };
    Plan.OwnerHandoffs.push_back({1, 10, 0x1000, true, false});
    Plan.Symbols.push_back(
        {1, 30, 60, Atomic::SymbolAction::ReuseExact, 20, 0x1010,
         false, true, true, false, true});
    Plan.Expressions.push_back(
        {1, Atomic::ExpressionAction::Create, 1, 1, 4,
         Atomic::PcRelativeAttribute, 30, 0, 0x1010, 0, false, true,
         false, false});
    Plan.ExpressionSizes.push_back({1, 1, 1, 4});

    struct State
    {
        uint64_t Fingerprint;
    } Current{Fingerprint};
    const Atomic::PlanCounts Counts = Atomic::countPlan(Plan);
    const uint64_t LastRecipe = Counts.AuxDataOps + Counts.RemovalOps
        + Counts.GeometryOps + Counts.SymbolOps + Counts.SymbolBindingOps
        + Counts.OwnerHandoffOps + Counts.AtEndOps + Counts.ExpressionOps
        + Counts.SizeOps + Counts.MarkerOps;
    const auto Prepared = Atomic::prepareMutationPlan(
        Current, Plan,
        [](const State &Value) { return Value.Fingerprint; },
        [&](const State &, const auto &, uint64_t Index,
            Atomic::Failure &Failure) {
            if(Index != LastRecipe)
                return true;
            Failure.Stage = Atomic::FailureStage::Preparation;
            Failure.Class = Atomic::FailureClass::PreparationFailure;
            Failure.Detail = Index;
            return false;
        });
    EXPECT_FALSE(Prepared.ready());
    ASSERT_FALSE(Prepared.Failures.empty());
    EXPECT_EQ(Prepared.Failures.back().Detail, LastRecipe);

    std::ostringstream AfterStream(std::ios::binary);
    Ir->save(AfterStream);
    EXPECT_EQ(AfterStream.str(), Before);
}
