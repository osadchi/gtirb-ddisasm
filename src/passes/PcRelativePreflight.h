#ifndef DDISASM_PCRELATIVEPREFLIGHT_H
#define DDISASM_PCRELATIVEPREFLIGHT_H

#include <string>
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

namespace ddisasm::pcrel
{

enum class ImageBaseSymbolStatus
{
    Valid,
    Missing,
    Ambiguous,
    AddressMismatch,
};

inline const char *imageBaseSymbolName(bool IsIa32)
{
    return IsIa32 ? "___ImageBase" : "__ImageBase";
}

inline ImageBaseSymbolStatus classifyImageBaseSymbol(
    std::size_t NamedSymbols, std::size_t MatchingEffectiveAddresses)
{
    if(NamedSymbols == 0)
        return ImageBaseSymbolStatus::Missing;
    if(NamedSymbols != 1)
        return ImageBaseSymbolStatus::Ambiguous;
    return MatchingEffectiveAddresses == 1
        ? ImageBaseSymbolStatus::Valid
        : ImageBaseSymbolStatus::AddressMismatch;
}

inline bool shouldSkipEmptyInput(std::size_t PcRelativeFacts,
                                 std::size_t ConditionalFacts,
                                 std::size_t SummaryFacts)
{
    return PcRelativeFacts == 0 && ConditionalFacts == 0
        && SummaryFacts == 0;
}

inline bool isHeaderProxyTarget(uint64_t Target, uint64_t PreferredImageBase,
                                uint64_t FirstMappedAddress,
                                bool HasImageBaseSymbol)
{
    return HasImageBaseSymbol && PreferredImageBase <= Target
        && Target < FirstMappedAddress;
}

inline bool spanFits(uint64_t Address, uint64_t Size, uint64_t End)
{
    return Address <= End && Size <= End - Address;
}

template <typename Identity>
inline bool plannedIdentityMatches(const Identity &Planned,
                                   const Identity &Commit)
{
    return Planned == Commit;
}

inline bool ownerAssignmentsConflict(std::optional<uint64_t> Existing,
                                     std::optional<uint64_t> Candidate)
{
    return Existing && Candidate && Existing != Candidate;
}

inline bool pcRelativeFactsConflict(uint64_t ExistingTarget,
                                    uint64_t ExistingInstruction,
                                    uint64_t ExistingInstructionSize,
                                    uint64_t CandidateTarget,
                                    uint64_t CandidateInstruction,
                                    uint64_t CandidateInstructionSize)
{
    return ExistingTarget != CandidateTarget
        || ExistingInstruction != CandidateInstruction
        || ExistingInstructionSize != CandidateInstructionSize;
}

inline bool hasUniqueRuntimeTargetOwner(std::size_t TargetRuntimeOwners)
{
    return TargetRuntimeOwners == 1;
}

inline bool allowExplicitOwnerlessComponent(
    bool ExactEdge, bool ExactSourceInstruction, bool ExactTargetInstruction,
    bool HasForeignSourceOwner, bool HasForeignTargetOwner,
    bool HasSourceRuntimeOwner, bool HasTargetRuntimeOwner)
{
    return ExactEdge && ExactSourceInstruction && ExactTargetInstruction
        && !HasForeignSourceOwner && !HasForeignTargetOwner
        && !HasSourceRuntimeOwner && !HasTargetRuntimeOwner;
}

inline bool moveSymbolToRightSplit(bool AtEnd, uint64_t EffectiveAddress,
                                   uint64_t SplitAddress)
{
    return AtEnd || EffectiveAddress >= SplitAddress;
}

inline bool preserveResidualCode(bool BeginIsInstructionBoundary,
                                 bool EndIsInstructionBoundary)
{
    return BeginIsInstructionBoundary && EndIsInstructionBoundary;
}

inline bool isAnalyzerMetadataCodeTarget(bool IsDataOperand,
                                         bool HasExactInstruction,
                                         std::optional<uint64_t> InstructionOwner,
                                         std::optional<uint64_t> BlockOwner)
{
    return IsDataOperand && HasExactInstruction && InstructionOwner
        && BlockOwner && InstructionOwner == BlockOwner;
}

struct CodeSpan
{
    uint64_t Begin;
    uint64_t End;
};

inline std::vector<CodeSpan>
selectAnalyzerRepairSpans(const std::vector<CodeSpan> &Spans,
                          uint64_t StaleBegin, uint64_t StaleEnd,
                          uint64_t CandidateBegin, uint64_t CandidateEnd)
{
    std::vector<CodeSpan> Result;
    auto It = std::lower_bound(
        Spans.begin(), Spans.end(), StaleBegin,
        [](const CodeSpan &Span, uint64_t Address) {
            return Span.Begin < Address;
        });
    if(It != Spans.begin())
        --It;
    bool HasCandidate = false;
    for(; It != Spans.end() && It->Begin < StaleEnd; ++It)
    {
        if(It->End <= StaleBegin)
            continue;
        if(!Result.empty() && It->Begin < Result.back().End)
            return {};
        HasCandidate = HasCandidate
            || (It->Begin <= CandidateBegin && CandidateEnd <= It->End);
        Result.push_back(*It);
    }
    return HasCandidate ? Result : std::vector<CodeSpan>{};
}

inline bool repairSpansCoverRange(const std::vector<CodeSpan> &Spans,
                                  uint64_t Begin, uint64_t End)
{
    uint64_t Cursor = Begin;
    for(const CodeSpan &Span : Spans)
    {
        if(Span.End <= Cursor || Span.Begin >= End)
            continue;
        if(Span.Begin > Cursor)
            return false;
        Cursor = std::max(Cursor, Span.End);
        if(Cursor >= End)
            return true;
    }
    return Cursor >= End;
}

inline bool uniformAlignmentBytesMatch(const std::vector<uint8_t> &Bytes,
                                       uint64_t FillByte)
{
    return !Bytes.empty() && FillByte <= UINT8_MAX
        && std::all_of(Bytes.begin(), Bytes.end(), [&](uint8_t Byte) {
               return Byte == static_cast<uint8_t>(FillByte);
           });
}

inline std::vector<CodeSpan>
partitionCodeSpans(const std::vector<CodeSpan> &Spans,
                   const std::vector<uint64_t> &Boundaries)
{
    std::vector<CodeSpan> Result;
    for(const CodeSpan &Span : Spans)
    {
        uint64_t Begin = Span.Begin;
        auto Boundary = std::upper_bound(
            Boundaries.begin(), Boundaries.end(), Span.Begin);
        for(; Boundary != Boundaries.end() && *Boundary < Span.End;
            ++Boundary)
        {
            Result.push_back({Begin, *Boundary});
            Begin = *Boundary;
        }
        Result.push_back({Begin, Span.End});
    }
    return Result;
}

inline std::optional<uint64_t>
symbolEffectiveAddressAfterPartition(const std::vector<CodeSpan> &Spans,
                                     uint64_t Address, bool AtEnd)
{
    for(const CodeSpan &Span : Spans)
    {
        if((!AtEnd && Span.Begin == Address)
           || (AtEnd && Span.End == Address))
            return Address;
    }
    return std::nullopt;
}

inline bool deferDataAtEndToReplacement(bool AtEnd, uint64_t NamedAddress,
                                        uint64_t OldBegin, uint64_t OldEnd,
                                        uint64_t CarveBegin,
                                        uint64_t CarveEnd,
                                        bool HasRightFragment)
{
    return AtEnd && OldBegin <= CarveBegin && CarveBegin < CarveEnd
        && NamedAddress == OldEnd && OldEnd == CarveEnd
        && !HasRightFragment;
}

inline CodeSpan expandRepairClosure(CodeSpan Initial,
                                    const std::vector<CodeSpan> &Spans)
{
    CodeSpan Result = Initial;
    bool Changed = true;
    while(Changed)
    {
        Changed = false;
        for(const CodeSpan &Span : Spans)
        {
            if(!(Span.Begin < Result.End && Result.Begin < Span.End))
                continue;
            const uint64_t Begin = std::min(Result.Begin, Span.Begin);
            const uint64_t End = std::max(Result.End, Span.End);
            Changed = Changed || Begin != Result.Begin || End != Result.End;
            Result = {Begin, End};
        }
    }
    return Result;
}

template <typename T>
inline bool mergeConsistentEvidence(std::optional<T> &Result,
                                    bool &HasEvidence,
                                    const std::optional<T> &Candidate)
{
    if(HasEvidence && Result != Candidate)
        return false;
    Result = Candidate;
    HasEvidence = true;
    return true;
}

inline bool spansOverlap(uint64_t LeftAddress, uint64_t LeftSize,
                         uint64_t RightAddress, uint64_t RightSize)
{
    constexpr uint64_t Maximum = ~uint64_t{0};
    if(LeftAddress > Maximum - LeftSize
       || RightAddress > Maximum - RightSize)
        return true;
    return LeftAddress < RightAddress + RightSize
        && RightAddress < LeftAddress + LeftSize;
}

// Read-only evidence collected for one analyzer-proven PC-relative operand.
// Keep this structure independent of GTIRB so the aggregate preflight can be
// tested without constructing a full Souffle program or mutating a module.
struct CandidateEvidence
{
    bool ValidOperandExtent = true;
    bool OpcodeMatchesKind = true;
    bool EncodedTargetMatches = true;
    bool SourceInstructionBoundary = true;
    bool SourceSpanMaterializable = true;
    bool OperandInterval = true;
    bool TargetInstructionBoundary = true;
    bool TargetOwner = true;
    bool OwnerFunction = true;
    bool TargetSpanMaterializable = true;
    bool TargetAnchorMaterializable = true;
};

enum class ExpressionAction
{
    Create,
    Keep,
    Replace
};

enum class BlockAction
{
    Reuse,
    Split,
    CarveDataAndCreate,
    CreatePositiveCode,
    RepartitionCodeAndCreate,
    Reject
};

inline BlockAction blockAction(bool ExactInstructionBoundary,
                               std::size_t ExactPositiveBlocks,
                               std::size_t ContainingPositiveBlocks,
                               bool PartialCodeOverlap,
                               bool DataOverlap)
{
    if(!ExactInstructionBoundary || ExactPositiveBlocks > 1
       || ContainingPositiveBlocks > 1)
        return BlockAction::Reject;
    if(ExactPositiveBlocks == 1)
        return BlockAction::Reuse;
    if(ContainingPositiveBlocks == 1)
        return BlockAction::Split;
    if(PartialCodeOverlap)
        return BlockAction::RepartitionCodeAndCreate;
    return DataOverlap ? BlockAction::CarveDataAndCreate
                       : BlockAction::CreatePositiveCode;
}

inline bool removeForeignBlockMembership(bool IsCorrectFunction)
{
    return !IsCorrectFunction;
}

inline bool removeFunctionEntry(bool IsCorrectFunction, bool IsInternalBlock)
{
    return !IsCorrectFunction || IsInternalBlock;
}

struct ExistingExpressionEvidence
{
    bool Exists = false;
    bool Single = false;
    bool SymAddrConst = false;
    bool ExactAnchor = false;
    bool ExpectedAddend = false;
    bool OnlyPcRelAttribute = false;
    bool ExpectedWidth = false;
    bool ExactCodeReferent = false;
};

inline ExpressionAction
expressionAction(const ExistingExpressionEvidence &Evidence, bool CodeTarget)
{
    if(!Evidence.Exists)
        return ExpressionAction::Create;
    const bool Correct =
        Evidence.Single && Evidence.SymAddrConst && Evidence.ExactAnchor
        && Evidence.ExpectedAddend && Evidence.OnlyPcRelAttribute
        && Evidence.ExpectedWidth
        && (!CodeTarget || Evidence.ExactCodeReferent);
    return Correct ? ExpressionAction::Keep : ExpressionAction::Replace;
}

inline std::vector<std::string>
failureClasses(const CandidateEvidence &Evidence, bool CodeTarget)
{
    std::vector<std::string> Result;
    if(!Evidence.ValidOperandExtent)
        Result.emplace_back("invalid_operand_extent");
    if(!Evidence.OpcodeMatchesKind)
        Result.emplace_back("opcode_width_mismatch");
    if(!Evidence.EncodedTargetMatches)
        Result.emplace_back("encoded_target_mismatch");
    if(!Evidence.SourceInstructionBoundary)
        Result.emplace_back("source_instruction_boundary_conflict");
    if(!Evidence.SourceSpanMaterializable)
        Result.emplace_back("source_span_not_materializable");
    if(!Evidence.OperandInterval)
        Result.emplace_back("operand_interval_invalid");
    if(CodeTarget)
    {
        if(!Evidence.TargetInstructionBoundary)
            Result.emplace_back("target_missing_instruction_boundary");
        if(!Evidence.TargetOwner)
            Result.emplace_back("target_missing_unique_owner");
        if(!Evidence.OwnerFunction)
            Result.emplace_back("target_owner_function_missing");
        if(!Evidence.TargetSpanMaterializable)
            Result.emplace_back("target_span_not_materializable");
    }
    if(!Evidence.TargetAnchorMaterializable)
        Result.emplace_back("target_anchor_not_materializable");
    return Result;
}

} // namespace ddisasm::pcrel

#endif
