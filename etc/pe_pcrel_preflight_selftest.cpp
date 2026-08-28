#include "../src/passes/PcRelativePreflight.h"

#include <iostream>
#include <string>
#include <vector>

int main()
{
    size_t Passed = 0;
    auto Expect = [&](bool Condition, const char *Name) {
        if(!Condition)
        {
            std::cerr << "FAIL: " << Name << "\n";
            return false;
        }
        ++Passed;
        return true;
    };

    ddisasm::pcrel::CandidateEvidence Multiple;
    Multiple.ValidOperandExtent = false;
    Multiple.EncodedTargetMatches = false;
    Multiple.SourceSpanMaterializable = false;
    Multiple.TargetInstructionBoundary = false;
    Multiple.TargetOwner = false;
    Multiple.OwnerFunction = false;
    Multiple.TargetSpanMaterializable = false;
    Multiple.TargetAnchorMaterializable = false;
    const auto MultipleFailures =
        ddisasm::pcrel::failureClasses(Multiple, true);
    if(!Expect(MultipleFailures.size() == 8, "aggregate multiple failures"))
        return 1;

    ddisasm::pcrel::CandidateEvidence Data;
    Data.TargetInstructionBoundary = false;
    Data.TargetOwner = false;
    Data.OwnerFunction = false;
    Data.TargetSpanMaterializable = false;
    if(!Expect(ddisasm::pcrel::failureClasses(Data, false).empty(),
               "data target ignores code ownership"))
        return 1;

    ddisasm::pcrel::CandidateEvidence Carve;
    Carve.SourceSpanMaterializable = false;
    if(!Expect(ddisasm::pcrel::failureClasses(Carve, false)
                   == std::vector<std::string>{"source_span_not_materializable"},
               "source carve preflight"))
        return 1;

    ddisasm::pcrel::CandidateEvidence Split;
    Split.TargetSpanMaterializable = false;
    Split.TargetAnchorMaterializable = false;
    if(!Expect(ddisasm::pcrel::failureClasses(Split, true)
                   == std::vector<std::string>{
                       "target_span_not_materializable",
                       "target_anchor_not_materializable"},
               "target split preflight"))
        return 1;

    ddisasm::pcrel::CandidateEvidence Ownership;
    Ownership.TargetOwner = false;
    if(!Expect(ddisasm::pcrel::failureClasses(Ownership, true)
                   == std::vector<std::string>{"target_missing_unique_owner"},
               "ownership preflight"))
        return 1;

    ddisasm::pcrel::ExistingExpressionEvidence Existing;
    Existing.Exists = true;
    Existing.Single = true;
    Existing.SymAddrConst = true;
    Existing.ExactAnchor = true;
    Existing.ExpectedAddend = false;
    Existing.OnlyPcRelAttribute = true;
    Existing.ExpectedWidth = true;
    if(!Expect(ddisasm::pcrel::expressionAction(Existing, false)
                   == ddisasm::pcrel::ExpressionAction::Replace,
               "non-Jcc expression rewrite"))
        return 1;

    if(!Expect(ddisasm::pcrel::blockAction(true, 0, 1, false, false)
                   == ddisasm::pcrel::BlockAction::Split,
               "target-inside positive CodeBlock split"))
        return 1;
    if(!Expect(ddisasm::pcrel::blockAction(true, 0, 0, false, true)
                   == ddisasm::pcrel::BlockAction::CarveDataAndCreate,
               "DataBlock carve to positive CodeBlock"))
        return 1;
    if(!Expect(ddisasm::pcrel::blockAction(true, 0, 0, true, true)
                   == ddisasm::pcrel::BlockAction::RepartitionCodeAndCreate,
               "partial CodeBlock boundary repartition"))
        return 1;
    if(!Expect(ddisasm::pcrel::removeForeignBlockMembership(false),
               "foreign FunctionBlocks removal"))
        return 1;
    if(!Expect(ddisasm::pcrel::removeFunctionEntry(false, false),
               "foreign FunctionEntry removal"))
        return 1;
    if(!Expect(ddisasm::pcrel::removeFunctionEntry(true, true),
               "internal correct-owner FunctionEntry removal"))
        return 1;

    ddisasm::pcrel::ExistingExpressionEvidence CrossSection;
    CrossSection.Exists = true;
    CrossSection.Single = true;
    CrossSection.SymAddrConst = true;
    CrossSection.ExactAnchor = true;
    CrossSection.ExpectedAddend = true;
    CrossSection.OnlyPcRelAttribute = true;
    CrossSection.ExpectedWidth = true;
    CrossSection.ExactCodeReferent = true;
    if(!Expect(ddisasm::pcrel::expressionAction(CrossSection, true)
                   == ddisasm::pcrel::ExpressionAction::Keep,
               "cross-section REL32 accepted"))
        return 1;
    CrossSection.OnlyPcRelAttribute = false;
    if(!Expect(ddisasm::pcrel::expressionAction(CrossSection, true)
                   == ddisasm::pcrel::ExpressionAction::Replace,
               "cross-section ADDR32 rejected"))
        return 1;

    CrossSection.OnlyPcRelAttribute = true;
    CrossSection.ExpectedWidth = false;
    if(!Expect(ddisasm::pcrel::expressionAction(CrossSection, true)
                   == ddisasm::pcrel::ExpressionAction::Replace,
               "Jcc8/Jcc32 width mismatch rejected"))
        return 1;

    if(!Expect(ddisasm::pcrel::shouldSkipEmptyInput(0, 0, 0),
               "empty analyzer relations are a no-op"))
        return 1;
    if(!Expect(!ddisasm::pcrel::shouldSkipEmptyInput(1, 0, 0),
               "facts without summary are not skipped"))
        return 1;
    if(!Expect(ddisasm::pcrel::isHeaderProxyTarget(
                   0x103c, 0x1000, 0x2000, true)
                   && !ddisasm::pcrel::isHeaderProxyTarget(
                       0x2000, 0x1000, 0x2000, true)
                   && !ddisasm::pcrel::isHeaderProxyTarget(
                       0x103c, 0x1000, 0x2000, false),
               "PE header proxy target requires valid ImageBase anchor"))
        return 1;
    if(!Expect(
           std::string(ddisasm::pcrel::imageBaseSymbolName(false))
                       == "__ImageBase"
               && std::string(ddisasm::pcrel::imageBaseSymbolName(true))
                       == "___ImageBase"
               && ddisasm::pcrel::classifyImageBaseSymbol(1, 1)
                       == ddisasm::pcrel::ImageBaseSymbolStatus::Valid
               && ddisasm::pcrel::classifyImageBaseSymbol(0, 0)
                       == ddisasm::pcrel::ImageBaseSymbolStatus::Missing
               && ddisasm::pcrel::classifyImageBaseSymbol(2, 1)
                       == ddisasm::pcrel::ImageBaseSymbolStatus::Ambiguous
               && ddisasm::pcrel::classifyImageBaseSymbol(1, 0)
                       == ddisasm::pcrel::ImageBaseSymbolStatus::AddressMismatch,
           "ImageBase preflight requires one correctly addressed ABI symbol"))
        return 1;
    if(!Expect(!ddisasm::pcrel::spanFits(0x1018, 8, 0x101C),
               "internal split crossing block end rejected"))
        return 1;
    if(!Expect(ddisasm::pcrel::plannedIdentityMatches(17u, 17u)
                   && !ddisasm::pcrel::plannedIdentityMatches(17u, 18u),
               "commit uses exact planned ByteInterval identity"))
        return 1;
    if(!Expect(ddisasm::pcrel::ownerAssignmentsConflict(0x1000, 0x2000)
                   && !ddisasm::pcrel::ownerAssignmentsConflict(0x1000, 0x1000),
               "planned owner conflict detected"))
        return 1;
    if(!Expect(ddisasm::pcrel::spansOverlap(0x1000, 8, 0x1004, 8)
                   && !ddisasm::pcrel::spansOverlap(0x1000, 4, 0x1004, 8),
               "combined geometry overlap detected"))
        return 1;
    if(!Expect(ddisasm::pcrel::pcRelativeFactsConflict(
                   0x2000, 0x1000, 5, 0x3000, 0x1000, 5)
                   && !ddisasm::pcrel::pcRelativeFactsConflict(
                       0x2000, 0x1000, 5, 0x2000, 0x1000, 5),
               "ambiguous non-Jcc operand facts detected"))
        return 1;
    if(!Expect(ddisasm::pcrel::hasUniqueRuntimeTargetOwner(1)
                   && !ddisasm::pcrel::hasUniqueRuntimeTargetOwner(0)
                   && !ddisasm::pcrel::hasUniqueRuntimeTargetOwner(2),
               "unique PDATA target owner"))
        return 1;
    if(!Expect(ddisasm::pcrel::allowExplicitOwnerlessComponent(
                   true, true, true, false, false, false, false),
               "exact ownerless component accepted"))
        return 1;
    if(!Expect(!ddisasm::pcrel::allowExplicitOwnerlessComponent(
                   true, true, true, true, false, false, false)
                   && !ddisasm::pcrel::allowExplicitOwnerlessComponent(
                       true, true, true, false, false, false, true),
               "ownerless component rejects foreign evidence"))
        return 1;
    if(!Expect(ddisasm::pcrel::moveSymbolToRightSplit(false, 0x1010, 0x1010)
                   && ddisasm::pcrel::moveSymbolToRightSplit(true, 0x1000, 0x1010)
                   && !ddisasm::pcrel::moveSymbolToRightSplit(false, 0x100f, 0x1010),
               "split preserves symbol and AtEnd ownership"))
        return 1;
    if(!Expect(ddisasm::pcrel::preserveResidualCode(true, true)
                   && !ddisasm::pcrel::preserveResidualCode(false, true)
                   && !ddisasm::pcrel::preserveResidualCode(true, false),
               "residual code requires two analyzer boundaries"))
        return 1;
    if(!Expect(ddisasm::pcrel::isAnalyzerMetadataCodeTarget(
                   true, true, 0x1000, 0x1000)
                   && !ddisasm::pcrel::isAnalyzerMetadataCodeTarget(
                       true, true, 0x1000, 0x2000),
               "metadata target joins exact instruction and block owner"))
        return 1;
    const std::vector<ddisasm::pcrel::CodeSpan> AnalyzerSpans{
        {0x1000, 0x1004}, {0x1004, 0x1009}};
    const auto Selected = ddisasm::pcrel::selectAnalyzerRepairSpans(
        AnalyzerSpans, 0x1002, 0x1008, 0x1004, 0x1009);
    if(!Expect(Selected.size() == 2
                   && ddisasm::pcrel::repairSpansCoverRange(
                       Selected, 0x1002, 0x1008),
               "stale mid-instruction union rebuilds previous plus exact span"))
        return 1;
    const std::vector<ddisasm::pcrel::CodeSpan> GappedSpans{
        {0x1000, 0x1003}, {0x1004, 0x1009}};
    if(!Expect(!ddisasm::pcrel::repairSpansCoverRange(
                   GappedSpans, 0x1002, 0x1008),
               "repair plan rejects uncovered byte gap"))
        return 1;
    const std::vector<ddisasm::pcrel::CodeSpan> MixedCodeDataCoverage{
        {0x1000, 0x1005}, {0x1005, 0x1006},
        {0x1006, 0x100b}, {0x100b, 0x100d}};
    if(!Expect(ddisasm::pcrel::repairSpansCoverRange(
                   MixedCodeDataCoverage, 0x1004, 0x100c),
               "mixed analyzer code/alignment spans cover stale union"))
        return 1;
    if(!Expect(ddisasm::pcrel::uniformAlignmentBytesMatch(
                   {0xcc, 0xcc}, 0xcc)
                   && !ddisasm::pcrel::uniformAlignmentBytesMatch(
                       {0xcc, 0x90}, 0xcc),
               "alignment fact validates raw bytes without an existing DataBlock"))
        return 1;
    const auto Partitioned = ddisasm::pcrel::partitionCodeSpans(
        {{0x1000, 0x1010}}, {0x1006});
    const auto NonAtEndAddress =
        ddisasm::pcrel::symbolEffectiveAddressAfterPartition(
            Partitioned, 0x1006, false);
    if(!Expect(Partitioned.size() == 2 && NonAtEndAddress
                   && *NonAtEndAddress == 0x1006
                   && *NonAtEndAddress + 7 == 0x100d,
               "interior non-AtEnd symbol keeps expression target on right split"))
        return 1;
    const auto AtEndAddress =
        ddisasm::pcrel::symbolEffectiveAddressAfterPartition(
            Partitioned, 0x1006, true);
    if(!Expect(AtEndAddress && *AtEndAddress == 0x1006,
               "interior AtEnd symbol keeps effective address on left split"))
        return 1;
    if(!Expect(ddisasm::pcrel::deferDataAtEndToReplacement(
                   true, 0x1010, 0x1000, 0x1010, 0x1000, 0x1010,
                   false),
               "full DataBlock carve defers AtEnd to replacement"))
        return 1;
    if(!Expect(ddisasm::pcrel::deferDataAtEndToReplacement(
                   true, 0x1010, 0x1000, 0x1010, 0x1008, 0x1010,
                   false),
               "partial suffix DataBlock carve defers AtEnd to replacement"))
        return 1;
    if(!Expect(!ddisasm::pcrel::spansOverlap(0x1000, 4, 0x1010, 4)
                   && ddisasm::pcrel::spansOverlap(
                       0x0ff8, 0x20, 0x1010, 0x20),
               "disjoint requests reject overlapping expanded repair unions"))
        return 1;
    const auto Closure = ddisasm::pcrel::expandRepairClosure(
        {0x1008, 0x100c},
        {{0x1004, 0x100a}, {0x100a, 0x1010}, {0x100f, 0x1018}});
    if(!Expect(Closure.Begin == 0x1004 && Closure.End == 0x1018,
               "repair closure follows cascading stale overlaps"))
        return 1;
    std::optional<std::string> Encoding;
    bool HasEncoding = false;
    if(!Expect(ddisasm::pcrel::mergeConsistentEvidence(
                   Encoding, HasEncoding,
                   std::optional<std::string>("utf-8"))
                   && !ddisasm::pcrel::mergeConsistentEvidence(
                       Encoding, HasEncoding,
                       std::optional<std::string>("ascii")),
               "conflicting stale CodeBlock encodings fail preflight"))
        return 1;
    std::optional<uint64_t> AlignmentEvidence;
    bool HasAlignmentEvidence = false;
    if(!Expect(ddisasm::pcrel::mergeConsistentEvidence(
                   AlignmentEvidence, HasAlignmentEvidence,
                   std::optional<uint64_t>(16))
                   && !ddisasm::pcrel::mergeConsistentEvidence(
                       AlignmentEvidence, HasAlignmentEvidence,
                       std::optional<uint64_t>(32)),
               "conflicting same-start CodeBlock alignments fail preflight"))
        return 1;
    const std::vector<ddisasm::pcrel::CodeSpan> CodeThenAlignment{
        {0x1000, 0x1004}, {0x1004, 0x1006}};
    if(!Expect(ddisasm::pcrel::symbolEffectiveAddressAfterPartition(
                   CodeThenAlignment, 0x1004, true)
                   && ddisasm::pcrel::symbolEffectiveAddressAfterPartition(
                       CodeThenAlignment, 0x1004, false),
               "code-to-alignment boundary preserves left AtEnd and right start"))
        return 1;
    ddisasm::pcrel::ExistingExpressionEvidence PromotedData;
    PromotedData.Exists = true;
    PromotedData.Single = true;
    PromotedData.SymAddrConst = true;
    PromotedData.ExactAnchor = true;
    PromotedData.ExpectedAddend = true;
    PromotedData.OnlyPcRelAttribute = true;
    PromotedData.ExpectedWidth = true;
    PromotedData.ExactCodeReferent = false;
    if(!Expect(ddisasm::pcrel::expressionAction(PromotedData, false)
                       == ddisasm::pcrel::ExpressionAction::Keep
                   && ddisasm::pcrel::expressionAction(PromotedData, true)
                       == ddisasm::pcrel::ExpressionAction::Replace,
               "promoted RIP-data target requires exact code anchor"))
        return 1;

    std::cout << "PcRelativePreflight self-test: " << Passed << "/44 PASS\n";
    return Passed == 44 ? 0 : 1;
}
