//===- PcRelativeAtomicPlan.h ---------------------------------*- C++ -*-===//
//
// A dependency-free model of the all-or-nothing PC-relative mutation plan.
// The production adapter owns GTIRB objects; this file only stores stable IDs,
// immutable recipes and the validation/publish protocol.
//
//===----------------------------------------------------------------------===//

#ifndef DDISASM_PASSES_PCRELATIVEATOMICPLAN_H
#define DDISASM_PASSES_PCRELATIVEATOMICPLAN_H

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <optional>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace ddisasm::pcrel::atomic
{

using StableId = uint64_t;

constexpr uint32_t PcRelativeAttribute = 1u << 0;

enum class OperandKind : uint8_t
{
    Jcc8,
    Jcc32,
    CallRel32,
    JumpRel32,
    RipRelativeData,
};

enum class BlockKind : uint8_t
{
    Code,
    Data,
};

enum class SymbolAction : uint8_t
{
    ReuseExact,
    RebindExisting,
    CreateExact,
    ImageBaseProxy,
};

enum class ExpressionAction : uint8_t
{
    Keep,
    Replace,
    Create,
};

enum class AuxDataKind : uint8_t
{
    SymbolicExpressionSizes,
    MasmPcRelativeBranches,
    Encodings,
    Alignments,
};

enum class AuxDataAction : uint8_t
{
    Reuse,
    Create,
};

enum class FailureStage : uint8_t
{
    Snapshot,
    Candidate,
    AuxData,
    Geometry,
    Function,
    Symbol,
    AtEnd,
    Expression,
    Size,
    Marker,
    Preparation,
};

enum class FailureClass : uint8_t
{
    None,
    StaleModel,
    CandidateCountMismatch,
    DuplicateCandidate,
    CandidateEvidenceMismatch,
    RecipeWithoutCandidate,
    MissingIntervalSnapshot,
    DuplicateIntervalSnapshot,
    InvalidIntervalExtent,
    DuplicateBlockSnapshot,
    StaleBlockSnapshot,
    InvalidPartitionExtent,
    PartitionOutsideInterval,
    OverlappingPartitions,
    MissingPartitionSource,
    MetadataNotPreserved,
    DuplicateBlockDestination,
    MissingSourceCodeBlock,
    ConflictingOwner,
    MissingOwnerFunction,
    MissingFunctionNameSymbol,
    OwnerlessComponentUnproven,
    MissingTargetBlock,
    DuplicateSymbolRecipe,
    ExistingSymbolMissing,
    ExistingSymbolNotExact,
    NewSymbolUnavailable,
    SymbolNameCollision,
    SymbolAddressMismatch,
    AtEndInventoryMismatch,
    DuplicateAtEndSnapshot,
    AtEndReplacementMissing,
    AtEndAddressMismatch,
    DuplicateExpressionDestination,
    ExpressionIntervalInvalid,
    MissingExpressionRecipe,
    DuplicateExpressionRecipe,
    ExpressionActionMismatch,
    ExpressionDestinationMismatch,
    ExpressionTargetMismatch,
    ExpressionWidthMismatch,
    ExpressionAttributesMismatch,
    InvalidByteEditConflict,
    EmbeddedRvaDestinationConflict,
    MissingExpressionSize,
    DuplicateExpressionSize,
    ExpressionSizeMismatch,
    MissingJccMarker,
    DuplicateJccMarker,
    InvalidJccMarker,
    DuplicateAuxDataRequirement,
    MissingAuxData,
    AuxDataCannotBeCreated,
    PreparationFailure,
};

struct CandidateRecipe
{
    StableId CandidateId{0};
    OperandKind Kind{OperandKind::RipRelativeData};
    StableId SourceIntervalUuidId{0};
    StableId SourceBlockId{0};
    uint64_t InstructionOffset{0};
    uint64_t InstructionAddress{0};
    uint64_t InstructionSize{0};
    uint64_t OperandOffset{0};
    uint64_t OperandWidth{0};
    uint64_t TargetAddress{0};
    StableId TargetBlockId{0};
    StableId TargetSymbolId{0};
    bool CodeTarget{false};
    bool ExactDataTarget{false};
    bool OriginalBytesVerified{false};
    bool InstructionBoundaryVerified{false};
    bool EncodedTargetVerified{false};
    bool SourceOwnerValidated{false};
    bool TargetOwnerValidated{false};
};

struct IntervalSnapshot
{
    StableId IntervalUuidId{0};
    uint64_t Address{0};
    uint64_t Size{0};
    uint64_t Fingerprint{0};
    bool Exists{false};
};

struct BlockSnapshot
{
    StableId BlockId{0};
    StableId IntervalUuidId{0};
    uint64_t Address{0};
    uint64_t Size{0};
    uint64_t Fingerprint{0};
    StableId EncodingId{0};
    StableId AlignmentId{0};
    BlockKind Kind{BlockKind::Data};
    bool Exists{false};
    bool FingerprintMatches{false};
};

// A partition is a fully resolved block recipe. SourceBlockId refers to a
// BlockSnapshot; ResultBlockId is reserved before publication.
struct GeometryPartitionRecipe
{
    StableId CandidateId{0};
    StableId IntervalUuidId{0};
    StableId SourceBlockId{0};
    StableId ResultBlockId{0};
    uint64_t Address{0};
    uint64_t Size{0};
    BlockKind Kind{BlockKind::Data};
    StableId EncodingId{0};
    StableId AlignmentId{0};
    bool PreserveEncoding{false};
    bool PreserveAlignment{false};
    bool SnapshotMatches{false};
    StableId ViewId{0};
};

struct BlockRemovalRecipe
{
    StableId CandidateId{0};
    StableId IntervalUuidId{0};
    StableId BlockId{0};
    bool SnapshotMatches{false};
};

struct SymbolBindingRecipe
{
    StableId CandidateId{0};
    StableId SymbolId{0};
    StableId OldBlockId{0};
    StableId DestinationBlockId{0};
    uint64_t EffectiveAddress{0};
    bool AtEnd{false};
    bool ExistingSymbolPresent{false};
    bool SnapshotMatches{false};
    bool DestinationExists{false};
    bool AddressPreserved{false};
};

struct OwnerHandoffRecipe
{
    StableId CandidateId{0};
    StableId BlockId{0};
    uint64_t OwnerAddress{0};
    bool UniqueOwnerEvidence{false};
    bool ProvenOwnerless{false};
};

struct ExactSymbolRecipe
{
    StableId CandidateId{0};
    StableId SymbolId{0};
    StableId NameId{0};
    SymbolAction Action{SymbolAction::ReuseExact};
    StableId TargetBlockId{0};
    uint64_t EffectiveAddress{0};
    bool AtEnd{false};
    bool ExistingSymbolPresent{false};
    bool ExistingSymbolExact{false};
    bool NameAvailable{false};
    bool EffectiveAddressResolved{false};
};

struct AtEndReplacementRecipe
{
    StableId CandidateId{0};
    StableId SymbolId{0};
    StableId OldBlockId{0};
    StableId ReplacementBlockId{0};
    uint64_t EffectiveAddress{0};
    bool WasAtEnd{false};
    bool ReplacementExists{false};
    bool AddressPreserved{false};
};

struct AtEndSymbolSnapshot
{
    StableId CandidateId{0};
    StableId SymbolId{0};
    StableId OldBlockId{0};
    uint64_t EffectiveAddress{0};
    bool Exists{false};
    bool WasAtEnd{false};
    bool FingerprintMatches{false};
};

struct ExpressionRecipe
{
    StableId CandidateId{0};
    ExpressionAction Action{ExpressionAction::Keep};
    StableId IntervalUuidId{0};
    uint64_t Offset{0};
    uint64_t Width{0};
    uint32_t Attributes{0};
    StableId SymbolId{0};
    int64_t Addend{0};
    uint64_t ResolvedTarget{0};
    uint32_t ExistingExpressionCount{0};
    bool ExistingExpressionMatches{false};
    bool DestinationReserved{false};
    bool InvalidByteEditConflict{false};
    bool EmbeddedRvaDestinationConflict{false};
};

struct ExpressionSizeRecipe
{
    StableId CandidateId{0};
    StableId IntervalUuidId{0};
    uint64_t Offset{0};
    uint64_t Width{0};
};

struct JccMarkerRecipe
{
    StableId CandidateId{0};
    StableId IntervalUuidId{0};
    uint64_t InstructionOffset{0};
    uint64_t InstructionSize{0};
    uint64_t OperandOffset{0};
    uint64_t OperandWidth{0};
    StableId TargetSymbolId{0};
};

struct AuxDataRequirement
{
    StableId RecipeId{0};
    AuxDataKind Kind{AuxDataKind::SymbolicExpressionSizes};
    AuxDataAction Action{AuxDataAction::Reuse};
    bool Exists{false};
    bool CanCreate{false};
};

struct ImmutableMutationPlan
{
    StableId PlanId{0};
    uint64_t SourceFingerprint{0};
    uint64_t ExpectedCandidateCount{0};
    uint64_t ExpectedAtEndCount{0};
    std::vector<CandidateRecipe> Candidates;
    std::vector<IntervalSnapshot> Intervals;
    std::vector<BlockSnapshot> Blocks;
    std::vector<AuxDataRequirement> AuxData;
    std::vector<BlockRemovalRecipe> Removals;
    std::vector<GeometryPartitionRecipe> Geometry;
    std::vector<OwnerHandoffRecipe> OwnerHandoffs;
    std::vector<ExactSymbolRecipe> Symbols;
    std::vector<SymbolBindingRecipe> SymbolBindings;
    std::vector<AtEndSymbolSnapshot> AtEndSymbols;
    std::vector<AtEndReplacementRecipe> AtEndReplacements;
    std::vector<ExpressionRecipe> Expressions;
    std::vector<ExpressionSizeRecipe> ExpressionSizes;
    std::vector<JccMarkerRecipe> JccMarkers;
};

struct Failure
{
    FailureStage Stage{FailureStage::Candidate};
    FailureClass Class{FailureClass::None};
    StableId CandidateId{0};
    StableId IntervalUuidId{0};
    StableId ItemId{0};
    StableId OtherId{0};
    uint64_t Source{0};
    uint64_t Target{0};
    uint64_t Offset{0};
    uint64_t Width{0};
    uint64_t Detail{0};
};

struct PlanCounts
{
    uint64_t Candidates{0};
    uint64_t AuxDataOps{0};
    uint64_t RemovalOps{0};
    uint64_t GeometryOps{0};
    uint64_t OwnerHandoffOps{0};
    uint64_t SymbolOps{0};
    uint64_t SymbolBindingOps{0};
    uint64_t AtEndOps{0};
    uint64_t ExpressionOps{0};
    uint64_t SizeOps{0};
    uint64_t MarkerOps{0};
    uint64_t PreparedOps{0};
};

struct PreparationTicket
{
    StableId PlanId{0};
    uint64_t SourceFingerprint{0};
    uint64_t PlanFingerprint{0};
    uint64_t MutationRecipes{0};
};

struct PreparationResult
{
    PlanCounts Counts;
    std::vector<Failure> Failures;
    std::optional<PreparationTicket> Ticket;

    bool ready() const noexcept
    {
        return Ticket.has_value() && Failures.empty();
    }
};

struct PublishResult
{
    bool Published{false};
    uint64_t PublishedOps{0};

    explicit operator bool() const noexcept
    {
        return Published;
    }
};

namespace detail
{

struct ExpressionKey
{
    StableId IntervalUuidId;
    uint64_t Offset;

    friend bool operator<(const ExpressionKey &Left,
                          const ExpressionKey &Right) noexcept
    {
        return std::tie(Left.IntervalUuidId, Left.Offset)
             < std::tie(Right.IntervalUuidId, Right.Offset);
    }

    friend bool operator==(const ExpressionKey &Left,
                           const ExpressionKey &Right) noexcept
    {
        return Left.IntervalUuidId == Right.IntervalUuidId
            && Left.Offset == Right.Offset;
    }
};

struct BlockView
{
    StableId BlockId;
    uint64_t Address;
    uint64_t Size;
    BlockKind Kind;
};

inline const BlockView *findBlock(const std::vector<BlockView> &Blocks,
                                  StableId BlockId) noexcept
{
    auto It = std::lower_bound(
        Blocks.begin(), Blocks.end(), BlockId,
        [](const BlockView &Block, StableId Id) {
            return Block.BlockId < Id;
        });
    return It != Blocks.end() && It->BlockId == BlockId ? &*It : nullptr;
}

inline bool spanFits(uint64_t Address, uint64_t Size, uint64_t Begin,
                     uint64_t Extent) noexcept
{
    return Address >= Begin && Address - Begin <= Extent
        && Size <= Extent - (Address - Begin);
}

inline std::optional<uint64_t> addSigned(uint64_t Base,
                                         int64_t Addend) noexcept
{
    if(Addend >= 0)
    {
        const uint64_t Positive = static_cast<uint64_t>(Addend);
        if(Base > UINT64_MAX - Positive)
            return std::nullopt;
        return Base + Positive;
    }
    const uint64_t Magnitude =
        static_cast<uint64_t>(-(Addend + 1)) + uint64_t{1};
    if(Base < Magnitude)
        return std::nullopt;
    return Base - Magnitude;
}

inline Failure makeFailure(FailureStage Stage, FailureClass Class,
                           StableId CandidateId = 0, StableId ItemId = 0,
                           StableId OtherId = 0) noexcept
{
    Failure Result;
    Result.Stage = Stage;
    Result.Class = Class;
    Result.CandidateId = CandidateId;
    Result.ItemId = ItemId;
    Result.OtherId = OtherId;
    return Result;
}

template <typename T, typename Key>
inline bool hasSorted(const std::vector<T> &Items, const Key &Needle) noexcept
{
    return std::binary_search(Items.begin(), Items.end(), Needle);
}

inline bool isJcc(OperandKind Kind) noexcept
{
    return Kind == OperandKind::Jcc8 || Kind == OperandKind::Jcc32;
}

inline uint64_t recipeCount(const ImmutableMutationPlan &Plan) noexcept
{
    return Plan.AuxData.size() + Plan.Removals.size() + Plan.Geometry.size()
        + Plan.OwnerHandoffs.size() + Plan.Symbols.size()
        + Plan.SymbolBindings.size() + Plan.AtEndReplacements.size()
        + Plan.Expressions.size() + Plan.ExpressionSizes.size()
        + Plan.JccMarkers.size();
}

inline uint64_t mix(uint64_t Hash, uint64_t Value) noexcept
{
    return (Hash ^ Value) * 1099511628211ULL;
}

template <typename Enum>
inline uint64_t enumValue(Enum Value) noexcept
{
    return static_cast<uint64_t>(Value);
}

inline uint64_t hashRecipe(uint64_t H, const CandidateRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, enumValue(R.Kind));
    H = mix(H, R.SourceIntervalUuidId); H = mix(H, R.SourceBlockId);
    H = mix(H, R.InstructionOffset);
    H = mix(H, R.InstructionAddress);
    H = mix(H, R.InstructionSize); H = mix(H, R.OperandOffset);
    H = mix(H, R.OperandWidth); H = mix(H, R.TargetAddress);
    H = mix(H, R.TargetBlockId); H = mix(H, R.TargetSymbolId);
    H = mix(H, R.CodeTarget); H = mix(H, R.ExactDataTarget);
    H = mix(H, R.OriginalBytesVerified);
    H = mix(H, R.InstructionBoundaryVerified);
    H = mix(H, R.EncodedTargetVerified);
    H = mix(H, R.SourceOwnerValidated);
    return mix(H, R.TargetOwnerValidated);
}

inline uint64_t hashRecipe(uint64_t H, const IntervalSnapshot &R) noexcept
{
    H = mix(H, R.IntervalUuidId); H = mix(H, R.Address);
    H = mix(H, R.Size); H = mix(H, R.Fingerprint);
    return mix(H, R.Exists);
}

inline uint64_t hashRecipe(uint64_t H, const BlockSnapshot &R) noexcept
{
    H = mix(H, R.BlockId); H = mix(H, R.IntervalUuidId);
    H = mix(H, R.Address); H = mix(H, R.Size);
    H = mix(H, R.Fingerprint); H = mix(H, R.EncodingId);
    H = mix(H, R.AlignmentId); H = mix(H, enumValue(R.Kind));
    H = mix(H, R.Exists); return mix(H, R.FingerprintMatches);
}

inline uint64_t hashRecipe(uint64_t H,
                           const AuxDataRequirement &R) noexcept
{
    H = mix(H, R.RecipeId); H = mix(H, enumValue(R.Kind));
    H = mix(H, enumValue(R.Action)); H = mix(H, R.Exists);
    return mix(H, R.CanCreate);
}

inline uint64_t hashRecipe(uint64_t H,
                           const GeometryPartitionRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.IntervalUuidId);
    H = mix(H, R.SourceBlockId); H = mix(H, R.ResultBlockId);
    H = mix(H, R.Address); H = mix(H, R.Size);
    H = mix(H, enumValue(R.Kind)); H = mix(H, R.EncodingId);
    H = mix(H, R.AlignmentId); H = mix(H, R.PreserveEncoding);
    H = mix(H, R.PreserveAlignment); H = mix(H, R.SnapshotMatches);
    return mix(H, R.ViewId);
}

inline uint64_t hashRecipe(uint64_t H,
                           const BlockRemovalRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.IntervalUuidId);
    H = mix(H, R.BlockId); return mix(H, R.SnapshotMatches);
}

inline uint64_t hashRecipe(uint64_t H,
                           const SymbolBindingRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.SymbolId);
    H = mix(H, R.OldBlockId); H = mix(H, R.DestinationBlockId);
    H = mix(H, R.EffectiveAddress); H = mix(H, R.AtEnd);
    H = mix(H, R.ExistingSymbolPresent); H = mix(H, R.SnapshotMatches);
    H = mix(H, R.DestinationExists);
    return mix(H, R.AddressPreserved);
}

inline uint64_t hashRecipe(uint64_t H,
                           const OwnerHandoffRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.BlockId);
    H = mix(H, R.OwnerAddress); H = mix(H, R.UniqueOwnerEvidence);
    return mix(H, R.ProvenOwnerless);
}

inline uint64_t hashRecipe(uint64_t H,
                           const ExactSymbolRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.SymbolId);
    H = mix(H, R.NameId); H = mix(H, enumValue(R.Action));
    H = mix(H, R.TargetBlockId); H = mix(H, R.EffectiveAddress);
    H = mix(H, R.AtEnd); H = mix(H, R.ExistingSymbolPresent);
    H = mix(H, R.ExistingSymbolExact); H = mix(H, R.NameAvailable);
    return mix(H, R.EffectiveAddressResolved);
}

inline uint64_t hashRecipe(uint64_t H,
                           const AtEndReplacementRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.SymbolId);
    H = mix(H, R.OldBlockId); H = mix(H, R.ReplacementBlockId);
    H = mix(H, R.EffectiveAddress); H = mix(H, R.WasAtEnd);
    H = mix(H, R.ReplacementExists); return mix(H, R.AddressPreserved);
}

inline uint64_t hashRecipe(uint64_t H,
                           const AtEndSymbolSnapshot &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.SymbolId);
    H = mix(H, R.OldBlockId); H = mix(H, R.EffectiveAddress);
    H = mix(H, R.Exists); H = mix(H, R.WasAtEnd);
    return mix(H, R.FingerprintMatches);
}

inline uint64_t hashRecipe(uint64_t H,
                           const ExpressionRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, enumValue(R.Action));
    H = mix(H, R.IntervalUuidId); H = mix(H, R.Offset);
    H = mix(H, R.Width); H = mix(H, R.Attributes);
    H = mix(H, R.SymbolId); H = mix(H, static_cast<uint64_t>(R.Addend));
    H = mix(H, R.ResolvedTarget); H = mix(H, R.ExistingExpressionCount);
    H = mix(H, R.ExistingExpressionMatches); H = mix(H, R.DestinationReserved);
    H = mix(H, R.InvalidByteEditConflict);
    return mix(H, R.EmbeddedRvaDestinationConflict);
}

inline uint64_t hashRecipe(uint64_t H,
                           const ExpressionSizeRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.IntervalUuidId);
    H = mix(H, R.Offset); return mix(H, R.Width);
}

inline uint64_t hashRecipe(uint64_t H, const JccMarkerRecipe &R) noexcept
{
    H = mix(H, R.CandidateId); H = mix(H, R.IntervalUuidId);
    H = mix(H, R.InstructionOffset); H = mix(H, R.InstructionSize);
    H = mix(H, R.OperandOffset); H = mix(H, R.OperandWidth);
    return mix(H, R.TargetSymbolId);
}

template <typename Recipe>
inline uint64_t hashRange(uint64_t H,
                          const std::vector<Recipe> &Recipes) noexcept
{
    H = mix(H, Recipes.size());
    for(const Recipe &R : Recipes)
        H = hashRecipe(H, R);
    return H;
}

inline const CandidateRecipe *findCandidate(
    const std::vector<const CandidateRecipe *> &Candidates,
    StableId CandidateId) noexcept
{
    auto It = std::lower_bound(
        Candidates.begin(), Candidates.end(), CandidateId,
        [](const CandidateRecipe *Candidate, StableId Id) {
            return Candidate->CandidateId < Id;
        });
    return It != Candidates.end() && (*It)->CandidateId == CandidateId
        ? *It : nullptr;
}

inline const IntervalSnapshot *findInterval(
    const std::vector<const IntervalSnapshot *> &Intervals,
    StableId IntervalUuidId) noexcept
{
    auto It = std::lower_bound(
        Intervals.begin(), Intervals.end(), IntervalUuidId,
        [](const IntervalSnapshot *Interval, StableId Id) {
            return Interval->IntervalUuidId < Id;
        });
    return It != Intervals.end() && (*It)->IntervalUuidId == IntervalUuidId
        ? *It : nullptr;
}

} // namespace detail

inline uint64_t mutationPlanFingerprint(
    const ImmutableMutationPlan &Plan) noexcept
{
    uint64_t H = 1469598103934665603ULL;
    H = detail::mix(H, Plan.PlanId);
    H = detail::mix(H, Plan.SourceFingerprint);
    H = detail::mix(H, Plan.ExpectedCandidateCount);
    H = detail::mix(H, Plan.ExpectedAtEndCount);
    H = detail::hashRange(H, Plan.Candidates);
    H = detail::hashRange(H, Plan.Intervals);
    H = detail::hashRange(H, Plan.Blocks);
    H = detail::hashRange(H, Plan.AuxData);
    H = detail::hashRange(H, Plan.Removals);
    H = detail::hashRange(H, Plan.Geometry);
    H = detail::hashRange(H, Plan.OwnerHandoffs);
    H = detail::hashRange(H, Plan.Symbols);
    H = detail::hashRange(H, Plan.SymbolBindings);
    H = detail::hashRange(H, Plan.AtEndSymbols);
    H = detail::hashRange(H, Plan.AtEndReplacements);
    H = detail::hashRange(H, Plan.Expressions);
    H = detail::hashRange(H, Plan.ExpressionSizes);
    return detail::hashRange(H, Plan.JccMarkers);
}

inline PlanCounts countPlan(const ImmutableMutationPlan &Plan) noexcept
{
    PlanCounts Counts;
    Counts.Candidates = Plan.Candidates.size();
    Counts.AuxDataOps = Plan.AuxData.size();
    Counts.RemovalOps = Plan.Removals.size();
    Counts.GeometryOps = Plan.Geometry.size();
    Counts.OwnerHandoffOps = Plan.OwnerHandoffs.size();
    Counts.SymbolOps = Plan.Symbols.size();
    Counts.SymbolBindingOps = Plan.SymbolBindings.size();
    Counts.AtEndOps = Plan.AtEndReplacements.size();
    Counts.ExpressionOps = Plan.Expressions.size();
    Counts.SizeOps = Plan.ExpressionSizes.size();
    Counts.MarkerOps = Plan.JccMarkers.size();
    return Counts;
}

// Validate the complete immutable recipe graph. All independent failures are
// appended; this routine never stops at the first bad candidate.
inline std::vector<Failure>
preflightMutationPlan(const ImmutableMutationPlan &Plan)
{
    using namespace detail;
    std::vector<Failure> Failures;
    if(Plan.Candidates.size() != Plan.ExpectedCandidateCount)
    {
        Failure F = makeFailure(FailureStage::Candidate,
                                FailureClass::CandidateCountMismatch);
        F.Source = Plan.ExpectedCandidateCount;
        F.Target = Plan.Candidates.size();
        Failures.push_back(F);
    }

    std::vector<const CandidateRecipe *> Candidates;
    Candidates.reserve(Plan.Candidates.size());
    for(const CandidateRecipe &Candidate : Plan.Candidates)
        Candidates.push_back(&Candidate);
    std::sort(Candidates.begin(), Candidates.end(),
              [](const CandidateRecipe *Left, const CandidateRecipe *Right) {
                  return Left->CandidateId < Right->CandidateId;
              });
    for(size_t I = 0; I < Candidates.size(); ++I)
    {
        const CandidateRecipe &Candidate = *Candidates[I];
        if(I && Candidates[I - 1]->CandidateId == Candidate.CandidateId)
            Failures.push_back(makeFailure(FailureStage::Candidate,
                                           FailureClass::DuplicateCandidate,
                                           Candidate.CandidateId));
        if(!Candidate.OriginalBytesVerified
           || !Candidate.InstructionBoundaryVerified
           || !Candidate.EncodedTargetVerified
           || !Candidate.SourceOwnerValidated
           || (Candidate.CodeTarget && !Candidate.TargetOwnerValidated)
           || Candidate.InstructionSize == 0
           || (Candidate.OperandWidth != 1 && Candidate.OperandWidth != 4)
           || (Candidate.Kind == OperandKind::Jcc8
               && Candidate.OperandWidth != 1)
           || (Candidate.Kind != OperandKind::Jcc8
               && Candidate.OperandWidth != 4))
        {
            Failure F = makeFailure(FailureStage::Candidate,
                                    FailureClass::CandidateEvidenceMismatch,
                                    Candidate.CandidateId);
            F.Source = Candidate.InstructionAddress;
            F.Target = Candidate.TargetAddress;
            F.Offset = Candidate.OperandOffset;
            F.Width = Candidate.OperandWidth;
            Failures.push_back(F);
        }
    }

    std::vector<const IntervalSnapshot *> Intervals;
    Intervals.reserve(Plan.Intervals.size());
    for(const IntervalSnapshot &Interval : Plan.Intervals)
        Intervals.push_back(&Interval);
    std::sort(Intervals.begin(), Intervals.end(),
              [](const IntervalSnapshot *Left, const IntervalSnapshot *Right) {
                  return Left->IntervalUuidId < Right->IntervalUuidId;
              });
    for(size_t I = 0; I < Intervals.size(); ++I)
    {
        const IntervalSnapshot &Interval = *Intervals[I];
        if(I && Intervals[I - 1]->IntervalUuidId == Interval.IntervalUuidId)
            Failures.push_back(makeFailure(FailureStage::Snapshot,
                                           FailureClass::DuplicateIntervalSnapshot,
                                           0, Interval.IntervalUuidId));
        if(!Interval.Exists || Interval.Size == 0
           || Interval.Address > UINT64_MAX - Interval.Size)
            Failures.push_back(makeFailure(FailureStage::Snapshot,
                                           FailureClass::InvalidIntervalExtent,
                                           0, Interval.IntervalUuidId));
    }
    for(const CandidateRecipe &Candidate : Plan.Candidates)
    {
        const IntervalSnapshot *Interval =
            findInterval(Intervals, Candidate.SourceIntervalUuidId);
        if(!Interval)
        {
            Failure F = makeFailure(FailureStage::Candidate,
                                    FailureClass::MissingIntervalSnapshot,
                                    Candidate.CandidateId);
            F.IntervalUuidId = Candidate.SourceIntervalUuidId;
            Failures.push_back(F);
        }
        else if(!spanFits(Candidate.InstructionOffset,
                          Candidate.InstructionSize, 0, Interval->Size)
                || Candidate.InstructionAddress
                       != Interval->Address + Candidate.InstructionOffset
                || Candidate.OperandOffset < Candidate.InstructionOffset
                || Candidate.OperandOffset - Candidate.InstructionOffset
                       > Candidate.InstructionSize
                || Candidate.OperandWidth
                       > Candidate.InstructionSize
                            - (Candidate.OperandOffset
                               - Candidate.InstructionOffset))
        {
            Failure F = makeFailure(FailureStage::Candidate,
                                    FailureClass::CandidateEvidenceMismatch,
                                    Candidate.CandidateId);
            F.IntervalUuidId = Candidate.SourceIntervalUuidId;
            F.Source = Candidate.InstructionAddress;
            F.Offset = Candidate.OperandOffset;
            F.Width = Candidate.OperandWidth;
            Failures.push_back(F);
        }
    }

    // Keep the immutable input inventory separate from the final block model.
    // Geometry sources and removal recipes are resolved against the snapshot;
    // every consumer of the transformed model is resolved against FinalBlocks.
    std::vector<StableId> SnapshotBlockIds;
    std::vector<BlockView> SnapshotBlockViews;
    std::vector<std::pair<StableId, const BlockSnapshot *>> BlockSnapshotIndex;
    SnapshotBlockIds.reserve(Plan.Blocks.size());
    SnapshotBlockViews.reserve(Plan.Blocks.size());
    BlockSnapshotIndex.reserve(Plan.Blocks.size());
    for(const BlockSnapshot &Block : Plan.Blocks)
    {
        SnapshotBlockIds.push_back(Block.BlockId);
        SnapshotBlockViews.push_back(
            {Block.BlockId, Block.Address, Block.Size, Block.Kind});
        BlockSnapshotIndex.emplace_back(Block.BlockId, &Block);
        if(!Block.Exists || !Block.FingerprintMatches)
        {
            Failure F = makeFailure(FailureStage::Snapshot,
                                    FailureClass::StaleBlockSnapshot,
                                    0, Block.BlockId);
            F.IntervalUuidId = Block.IntervalUuidId;
            F.Source = Block.Address;
            F.Width = Block.Size;
            Failures.push_back(F);
        }
        if(!findInterval(Intervals, Block.IntervalUuidId))
        {
            Failure F = makeFailure(FailureStage::Snapshot,
                                    FailureClass::MissingIntervalSnapshot,
                                    0, Block.BlockId);
            F.IntervalUuidId = Block.IntervalUuidId;
            Failures.push_back(F);
        }
    }
    std::sort(SnapshotBlockIds.begin(), SnapshotBlockIds.end());
    std::sort(BlockSnapshotIndex.begin(), BlockSnapshotIndex.end(),
              [](const auto &Left, const auto &Right) {
                  return Left.first < Right.first;
              });
    for(size_t I = 1; I < SnapshotBlockIds.size(); ++I)
        if(SnapshotBlockIds[I - 1] == SnapshotBlockIds[I])
            Failures.push_back(makeFailure(FailureStage::Snapshot,
                                           FailureClass::DuplicateBlockSnapshot,
                                           0, SnapshotBlockIds[I]));

    std::vector<StableId> RemovedBlockIds;
    RemovedBlockIds.reserve(Plan.Removals.size());
    for(const BlockRemovalRecipe &Recipe : Plan.Removals)
    {
        if(!findCandidate(Candidates, Recipe.CandidateId))
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId, Recipe.BlockId));
        const auto SnapshotIt = std::lower_bound(
            BlockSnapshotIndex.begin(), BlockSnapshotIndex.end(),
            Recipe.BlockId,
            [](const auto &Entry, StableId BlockId) {
                return Entry.first < BlockId;
            });
        const BlockSnapshot *Snapshot =
            SnapshotIt != BlockSnapshotIndex.end()
                    && SnapshotIt->first == Recipe.BlockId
                ? SnapshotIt->second
                : nullptr;
        if(!Snapshot || Snapshot->IntervalUuidId != Recipe.IntervalUuidId)
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::MissingPartitionSource,
                                           Recipe.CandidateId, Recipe.BlockId));
        if(!Recipe.SnapshotMatches)
            Failures.push_back(makeFailure(FailureStage::Snapshot,
                                           FailureClass::StaleBlockSnapshot,
                                           Recipe.CandidateId, Recipe.BlockId));
        RemovedBlockIds.push_back(Recipe.BlockId);
    }
    std::sort(RemovedBlockIds.begin(), RemovedBlockIds.end());
    for(size_t I = 1; I < RemovedBlockIds.size(); ++I)
        if(RemovedBlockIds[I - 1] == RemovedBlockIds[I])
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::DuplicateBlockDestination,
                                           0, RemovedBlockIds[I]));

    std::vector<std::tuple<StableId, BlockKind, StableId, uint64_t,
                           uint64_t, StableId>>
        Partitions;
    Partitions.reserve(Plan.Geometry.size());
    std::vector<StableId> ResultBlockIds;
    std::vector<StableId> IdentityResultBlockIds;
    ResultBlockIds.reserve(Plan.Geometry.size());
    IdentityResultBlockIds.reserve(Plan.Geometry.size());
    for(const GeometryPartitionRecipe &Recipe : Plan.Geometry)
    {
        if(!findCandidate(Candidates, Recipe.CandidateId))
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId,
                                           Recipe.ResultBlockId));
        const IntervalSnapshot *Interval =
            findInterval(Intervals, Recipe.IntervalUuidId);
        if(!Interval)
        {
            Failure F = makeFailure(FailureStage::Geometry,
                                    FailureClass::MissingIntervalSnapshot,
                                    Recipe.CandidateId,
                                    Recipe.ResultBlockId);
            F.IntervalUuidId = Recipe.IntervalUuidId;
            Failures.push_back(F);
        }
        if(Recipe.Size == 0 || Recipe.Address > UINT64_MAX - Recipe.Size)
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::InvalidPartitionExtent,
                                           Recipe.CandidateId,
                                           Recipe.ResultBlockId));
        else if(Interval
                && !spanFits(Recipe.Address, Recipe.Size, Interval->Address,
                             Interval->Size))
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::PartitionOutsideInterval,
                                           Recipe.CandidateId,
                                           Recipe.ResultBlockId));
        if(!hasSorted(SnapshotBlockIds, Recipe.SourceBlockId))
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::MissingPartitionSource,
                                           Recipe.CandidateId,
                                           Recipe.SourceBlockId));
        if(Recipe.ResultBlockId == Recipe.SourceBlockId)
        {
            const auto SourceIt = std::lower_bound(
                BlockSnapshotIndex.begin(), BlockSnapshotIndex.end(),
                Recipe.SourceBlockId,
                [](const auto &Entry, StableId BlockId) {
                    return Entry.first < BlockId;
                });
            if(SourceIt == BlockSnapshotIndex.end()
               || SourceIt->first != Recipe.SourceBlockId
               || SourceIt->second->Kind != Recipe.Kind
               || SourceIt->second->Address != Recipe.Address)
                Failures.push_back(makeFailure(
                    FailureStage::Geometry,
                    FailureClass::MetadataNotPreserved,
                    Recipe.CandidateId, Recipe.ResultBlockId));
        }
        if(!Recipe.SnapshotMatches)
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::StaleBlockSnapshot,
                                           Recipe.CandidateId,
                                           Recipe.SourceBlockId));
        if(!Recipe.PreserveEncoding || !Recipe.PreserveAlignment)
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::MetadataNotPreserved,
                                           Recipe.CandidateId,
                                           Recipe.ResultBlockId));
        ResultBlockIds.push_back(Recipe.ResultBlockId);
        if(Recipe.ResultBlockId == Recipe.SourceBlockId)
            IdentityResultBlockIds.push_back(Recipe.ResultBlockId);
        if(Recipe.Kind == BlockKind::Code && Recipe.ViewId != 0)
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::MetadataNotPreserved,
                                           Recipe.CandidateId,
                                           Recipe.ResultBlockId));
        Partitions.emplace_back(Recipe.IntervalUuidId, Recipe.Kind,
                                Recipe.Kind == BlockKind::Code ? 0
                                                               : Recipe.ViewId,
                                Recipe.Address,
                                Recipe.Address + Recipe.Size,
                                Recipe.ResultBlockId);
    }
    std::sort(ResultBlockIds.begin(), ResultBlockIds.end());
    std::sort(IdentityResultBlockIds.begin(), IdentityResultBlockIds.end());
    for(size_t I = 1; I < ResultBlockIds.size(); ++I)
        if(ResultBlockIds[I - 1] == ResultBlockIds[I])
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::DuplicateBlockDestination,
                                           0, ResultBlockIds[I]));
    std::sort(Partitions.begin(), Partitions.end());
    StableId ActiveInterval = 0;
    BlockKind ActiveKind = BlockKind::Data;
    StableId ActiveView = 0;
    uint64_t ActiveEnd = 0;
    StableId ActiveBlock = 0;
    bool HasActive = false;
    for(const auto &Partition : Partitions)
    {
        const auto &[Interval, Kind, View, Begin, End, Block] = Partition;
        if(!HasActive || Interval != ActiveInterval || Kind != ActiveKind
           || View != ActiveView)
        {
            ActiveInterval = Interval;
            ActiveKind = Kind;
            ActiveView = View;
            ActiveEnd = End;
            ActiveBlock = Block;
            HasActive = true;
            continue;
        }
        if(Begin < ActiveEnd)
        {
            Failure F = makeFailure(FailureStage::Geometry,
                                    FailureClass::OverlappingPartitions,
                                    0, Block, ActiveBlock);
            F.IntervalUuidId = Interval;
            F.Source = Begin;
            F.Target = End;
            Failures.push_back(F);
        }
        if(End > ActiveEnd)
        {
            ActiveEnd = End;
            ActiveBlock = Block;
        }
    }
    // FinalBlockSet = snapshots - removals + geometry results. Do not leave
    // removed source blocks visible to candidate/symbol/function validation.
    std::vector<StableId> FinalBlockIds;
    std::set_difference(SnapshotBlockIds.begin(), SnapshotBlockIds.end(),
                        RemovedBlockIds.begin(), RemovedBlockIds.end(),
                        std::back_inserter(FinalBlockIds));
    for(StableId ResultBlockId : ResultBlockIds)
        if(hasSorted(FinalBlockIds, ResultBlockId)
           && !hasSorted(IdentityResultBlockIds, ResultBlockId))
            Failures.push_back(makeFailure(
                FailureStage::Geometry,
                FailureClass::DuplicateBlockDestination, 0, ResultBlockId));
    FinalBlockIds.insert(
        FinalBlockIds.end(), ResultBlockIds.begin(), ResultBlockIds.end());
    std::sort(FinalBlockIds.begin(), FinalBlockIds.end());
    FinalBlockIds.erase(
        std::unique(FinalBlockIds.begin(), FinalBlockIds.end()),
        FinalBlockIds.end());

    std::vector<BlockView> FinalBlockViews;
    FinalBlockViews.reserve(FinalBlockIds.size());
    for(const BlockView &Block : SnapshotBlockViews)
        if(!hasSorted(RemovedBlockIds, Block.BlockId)
           && !hasSorted(ResultBlockIds, Block.BlockId))
            FinalBlockViews.push_back(Block);
    for(const GeometryPartitionRecipe &Recipe : Plan.Geometry)
        FinalBlockViews.push_back(
            {Recipe.ResultBlockId, Recipe.Address, Recipe.Size, Recipe.Kind});
    std::sort(FinalBlockViews.begin(), FinalBlockViews.end(),
              [](const BlockView &Left, const BlockView &Right) {
                  return Left.BlockId < Right.BlockId;
              });

    // Code has a single semantic view. Validate the complete final inventory,
    // including surviving snapshots, so a synthetic ViewId can never hide a
    // Code/Code overlap from the transaction validator.
    std::vector<std::tuple<StableId, uint64_t, uint64_t, StableId>>
        FinalCodeSpans;
    FinalCodeSpans.reserve(FinalBlockViews.size());
    for(const BlockSnapshot &Block : Plan.Blocks)
        if(Block.Kind == BlockKind::Code && Block.Size != 0
           && !hasSorted(RemovedBlockIds, Block.BlockId)
           && !hasSorted(ResultBlockIds, Block.BlockId))
            FinalCodeSpans.emplace_back(
                Block.IntervalUuidId, Block.Address,
                Block.Address + Block.Size, Block.BlockId);
    for(const GeometryPartitionRecipe &Recipe : Plan.Geometry)
        if(Recipe.Kind == BlockKind::Code && Recipe.Size != 0)
            FinalCodeSpans.emplace_back(
                Recipe.IntervalUuidId, Recipe.Address,
                Recipe.Address + Recipe.Size, Recipe.ResultBlockId);
    std::sort(FinalCodeSpans.begin(), FinalCodeSpans.end());
    StableId CodeInterval = 0;
    uint64_t CodeEnd = 0;
    StableId CodeBlock = 0;
    bool HasCodeSpan = false;
    for(const auto &[Interval, Begin, End, Block] : FinalCodeSpans)
    {
        if(!HasCodeSpan || Interval != CodeInterval)
        {
            CodeInterval = Interval;
            CodeEnd = End;
            CodeBlock = Block;
            HasCodeSpan = true;
            continue;
        }
        if(Begin < CodeEnd)
        {
            Failure F = makeFailure(FailureStage::Geometry,
                                    FailureClass::OverlappingPartitions,
                                    0, Block, CodeBlock);
            F.IntervalUuidId = Interval;
            F.Source = Begin;
            F.Target = End;
            Failures.push_back(F);
        }
        if(End > CodeEnd)
        {
            CodeEnd = End;
            CodeBlock = Block;
        }
    }

    std::vector<StableId> BoundSymbolIds;
    BoundSymbolIds.reserve(Plan.SymbolBindings.size());
    for(const SymbolBindingRecipe &Recipe : Plan.SymbolBindings)
    {
        if(!findCandidate(Candidates, Recipe.CandidateId))
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId, Recipe.SymbolId));
        if(!hasSorted(SnapshotBlockIds, Recipe.OldBlockId))
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::ExistingSymbolMissing,
                                           Recipe.CandidateId, Recipe.SymbolId,
                                           Recipe.OldBlockId));
        const BlockView *Destination =
            findBlock(FinalBlockViews, Recipe.DestinationBlockId);
        if(!Destination || !Recipe.DestinationExists)
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::MissingTargetBlock,
                                           Recipe.CandidateId, Recipe.SymbolId,
                                           Recipe.DestinationBlockId));
        else
        {
            const uint64_t Address = Recipe.AtEnd
                ? Destination->Address + Destination->Size
                : Destination->Address;
            if(Address != Recipe.EffectiveAddress
               || !Recipe.AddressPreserved)
                Failures.push_back(makeFailure(FailureStage::Symbol,
                                               FailureClass::SymbolAddressMismatch,
                                               Recipe.CandidateId,
                                               Recipe.SymbolId));
        }
        if(!Recipe.ExistingSymbolPresent || !Recipe.SnapshotMatches)
            Failures.push_back(makeFailure(FailureStage::Snapshot,
                                           FailureClass::StaleModel,
                                           Recipe.CandidateId, Recipe.SymbolId));
        BoundSymbolIds.push_back(Recipe.SymbolId);
    }
    std::sort(BoundSymbolIds.begin(), BoundSymbolIds.end());
    for(size_t I = 1; I < BoundSymbolIds.size(); ++I)
        if(BoundSymbolIds[I - 1] == BoundSymbolIds[I])
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::DuplicateSymbolRecipe,
                                           0, BoundSymbolIds[I]));

    std::vector<StableId> OwnedBlocks;
    OwnedBlocks.reserve(Plan.OwnerHandoffs.size());
    for(const OwnerHandoffRecipe &Recipe : Plan.OwnerHandoffs)
    {
        if(!findCandidate(Candidates, Recipe.CandidateId))
            Failures.push_back(makeFailure(FailureStage::Function,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId, Recipe.BlockId));
        if(!hasSorted(FinalBlockIds, Recipe.BlockId))
            Failures.push_back(makeFailure(FailureStage::Function,
                                           FailureClass::MissingTargetBlock,
                                           Recipe.CandidateId, Recipe.BlockId));
        if(!Recipe.UniqueOwnerEvidence)
            Failures.push_back(makeFailure(FailureStage::Function,
                                           FailureClass::ConflictingOwner,
                                           Recipe.CandidateId, Recipe.BlockId,
                                           Recipe.OwnerAddress));
        if((Recipe.OwnerAddress == 0) == !Recipe.ProvenOwnerless)
            Failures.push_back(makeFailure(FailureStage::Function,
                                           FailureClass::OwnerlessComponentUnproven,
                                           Recipe.CandidateId, Recipe.BlockId));
        OwnedBlocks.push_back(Recipe.BlockId);
    }
    std::sort(OwnedBlocks.begin(), OwnedBlocks.end());
    for(size_t I = 1; I < OwnedBlocks.size(); ++I)
        if(OwnedBlocks[I - 1] == OwnedBlocks[I])
            Failures.push_back(makeFailure(FailureStage::Function,
                                           FailureClass::ConflictingOwner,
                                           0, OwnedBlocks[I]));

    std::vector<StableId> SymbolIds;
    std::vector<std::tuple<StableId, StableId, uint64_t, SymbolAction>>
        SymbolBindings;
    std::vector<std::tuple<StableId, StableId, uint64_t>> SymbolNames;
    SymbolIds.reserve(Plan.Symbols.size());
    SymbolNames.reserve(Plan.Symbols.size());
    for(const ExactSymbolRecipe &Recipe : Plan.Symbols)
    {
        if(!findCandidate(Candidates, Recipe.CandidateId))
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId, Recipe.SymbolId));
        if(Recipe.Action != SymbolAction::ImageBaseProxy
           && !hasSorted(FinalBlockIds, Recipe.TargetBlockId))
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::MissingTargetBlock,
                                           Recipe.CandidateId,
                                           Recipe.TargetBlockId));
        if((Recipe.Action == SymbolAction::ReuseExact
            || Recipe.Action == SymbolAction::RebindExisting)
           && !Recipe.ExistingSymbolPresent)
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::ExistingSymbolMissing,
                                           Recipe.CandidateId, Recipe.SymbolId));
        if(Recipe.Action == SymbolAction::ReuseExact
           && !Recipe.ExistingSymbolExact)
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::ExistingSymbolNotExact,
                                           Recipe.CandidateId, Recipe.SymbolId));
        if(Recipe.Action == SymbolAction::CreateExact && !Recipe.NameAvailable)
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::NewSymbolUnavailable,
                                           Recipe.CandidateId, Recipe.SymbolId));
        if(!Recipe.EffectiveAddressResolved || Recipe.AtEnd)
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::SymbolAddressMismatch,
                                           Recipe.CandidateId, Recipe.SymbolId));
        SymbolIds.push_back(Recipe.SymbolId);
        SymbolBindings.emplace_back(Recipe.SymbolId, Recipe.TargetBlockId,
                                    Recipe.EffectiveAddress, Recipe.Action);
        SymbolNames.emplace_back(Recipe.NameId, Recipe.SymbolId,
                                 Recipe.EffectiveAddress);
    }
    std::sort(SymbolIds.begin(), SymbolIds.end());
    std::sort(SymbolBindings.begin(), SymbolBindings.end());
    for(size_t I = 1; I < SymbolIds.size(); ++I)
        if(SymbolIds[I - 1] == SymbolIds[I])
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::DuplicateSymbolRecipe,
                                           0, SymbolIds[I]));
    std::sort(SymbolNames.begin(), SymbolNames.end());
    for(size_t I = 1; I < SymbolNames.size(); ++I)
        if(std::get<0>(SymbolNames[I - 1]) == std::get<0>(SymbolNames[I])
           && (std::get<1>(SymbolNames[I - 1]) != std::get<1>(SymbolNames[I])
               || std::get<2>(SymbolNames[I - 1])
                      != std::get<2>(SymbolNames[I])))
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::SymbolNameCollision,
                                           0, std::get<1>(SymbolNames[I]),
                                           std::get<1>(SymbolNames[I - 1])));
    for(const CandidateRecipe &Candidate : Plan.Candidates)
    {
        const BlockView *SourceBlock =
            findBlock(FinalBlockViews, Candidate.SourceBlockId);
        if(!SourceBlock || SourceBlock->Kind != BlockKind::Code
           || !spanFits(Candidate.InstructionAddress,
                        Candidate.InstructionSize, SourceBlock->Address,
                        SourceBlock->Size))
            Failures.push_back(makeFailure(FailureStage::Geometry,
                                           FailureClass::MissingSourceCodeBlock,
                                           Candidate.CandidateId,
                                           Candidate.SourceBlockId));
        if(!hasSorted(OwnedBlocks, Candidate.SourceBlockId)
           && !Candidate.SourceOwnerValidated)
            Failures.push_back(makeFailure(FailureStage::Function,
                                           FailureClass::MissingOwnerFunction,
                                           Candidate.CandidateId,
                                           Candidate.SourceBlockId));
        auto It = std::lower_bound(
            SymbolBindings.begin(), SymbolBindings.end(),
            Candidate.TargetSymbolId,
            [](const auto &Binding, StableId SymbolId) {
                return std::get<0>(Binding) < SymbolId;
            });
        if(It == SymbolBindings.end()
           || std::get<0>(*It) != Candidate.TargetSymbolId)
        {
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::ExistingSymbolMissing,
                                           Candidate.CandidateId,
                                           Candidate.TargetSymbolId));
            continue;
        }
        const SymbolAction Action = std::get<3>(*It);
        if((Candidate.CodeTarget || Candidate.ExactDataTarget)
            && (Action == SymbolAction::ImageBaseProxy
                || std::get<1>(*It) != Candidate.TargetBlockId
                || std::get<2>(*It) != Candidate.TargetAddress))
            Failures.push_back(makeFailure(FailureStage::Symbol,
                                           FailureClass::SymbolAddressMismatch,
                                           Candidate.CandidateId,
                                           Candidate.TargetSymbolId));
        if(Candidate.CodeTarget
           && !hasSorted(OwnedBlocks, Candidate.TargetBlockId)
           && !Candidate.TargetOwnerValidated)
            Failures.push_back(makeFailure(FailureStage::Function,
                                           FailureClass::MissingOwnerFunction,
                                           Candidate.CandidateId,
                                           Candidate.TargetBlockId));
        if(Candidate.CodeTarget)
        {
            const BlockView *TargetBlock =
                findBlock(FinalBlockViews, Candidate.TargetBlockId);
            if(!TargetBlock || TargetBlock->Kind != BlockKind::Code
               || TargetBlock->Address != Candidate.TargetAddress
               || TargetBlock->Size == 0)
                Failures.push_back(makeFailure(FailureStage::Geometry,
                                               FailureClass::MissingTargetBlock,
                                               Candidate.CandidateId,
                                               Candidate.TargetBlockId));
        }
        else if(Candidate.ExactDataTarget)
        {
            const BlockView *TargetBlock =
                findBlock(FinalBlockViews, Candidate.TargetBlockId);
            if(!TargetBlock || TargetBlock->Kind != BlockKind::Data
               || TargetBlock->Address != Candidate.TargetAddress
               || TargetBlock->Size == 0)
                Failures.push_back(makeFailure(FailureStage::Geometry,
                                               FailureClass::MissingTargetBlock,
                                               Candidate.CandidateId,
                                               Candidate.TargetBlockId));
        }
    }

    if(Plan.AtEndSymbols.size() != Plan.ExpectedAtEndCount)
    {
        Failure F = makeFailure(FailureStage::AtEnd,
                                FailureClass::AtEndInventoryMismatch);
        F.Source = Plan.ExpectedAtEndCount;
        F.Target = Plan.AtEndSymbols.size();
        Failures.push_back(F);
    }
    std::vector<const AtEndSymbolSnapshot *> AtEndSnapshots;
    AtEndSnapshots.reserve(Plan.AtEndSymbols.size());
    for(const AtEndSymbolSnapshot &Snapshot : Plan.AtEndSymbols)
        AtEndSnapshots.push_back(&Snapshot);
    std::sort(AtEndSnapshots.begin(), AtEndSnapshots.end(),
              [](const AtEndSymbolSnapshot *Left,
                 const AtEndSymbolSnapshot *Right) {
                  return Left->SymbolId < Right->SymbolId;
              });
    for(size_t I = 0; I < AtEndSnapshots.size(); ++I)
    {
        const AtEndSymbolSnapshot &Snapshot = *AtEndSnapshots[I];
        if(I && AtEndSnapshots[I - 1]->SymbolId == Snapshot.SymbolId)
            Failures.push_back(makeFailure(FailureStage::AtEnd,
                                           FailureClass::DuplicateAtEndSnapshot,
                                           Snapshot.CandidateId,
                                           Snapshot.SymbolId));
        if(!Snapshot.Exists || !Snapshot.WasAtEnd
           || !Snapshot.FingerprintMatches)
            Failures.push_back(makeFailure(FailureStage::AtEnd,
                                           FailureClass::AtEndReplacementMissing,
                                           Snapshot.CandidateId,
                                           Snapshot.SymbolId));
    }
    std::vector<const AtEndReplacementRecipe *> AtEndRecipes;
    AtEndRecipes.reserve(Plan.AtEndReplacements.size());
    for(const AtEndReplacementRecipe &Recipe : Plan.AtEndReplacements)
        AtEndRecipes.push_back(&Recipe);
    std::sort(AtEndRecipes.begin(), AtEndRecipes.end(),
              [](const AtEndReplacementRecipe *Left,
                 const AtEndReplacementRecipe *Right) {
                  return Left->SymbolId < Right->SymbolId;
              });
    for(size_t I = 1; I < AtEndRecipes.size(); ++I)
        if(AtEndRecipes[I - 1]->SymbolId == AtEndRecipes[I]->SymbolId)
            Failures.push_back(makeFailure(FailureStage::AtEnd,
                                           FailureClass::AtEndReplacementMissing,
                                           AtEndRecipes[I]->CandidateId,
                                           AtEndRecipes[I]->SymbolId));
    for(const AtEndSymbolSnapshot *Snapshot : AtEndSnapshots)
    {
        auto It = std::lower_bound(
            AtEndRecipes.begin(), AtEndRecipes.end(), Snapshot->SymbolId,
            [](const AtEndReplacementRecipe *Recipe, StableId SymbolId) {
                return Recipe->SymbolId < SymbolId;
            });
        if(It == AtEndRecipes.end() || (*It)->SymbolId != Snapshot->SymbolId
           || (*It)->CandidateId != Snapshot->CandidateId
           || (*It)->OldBlockId != Snapshot->OldBlockId
           || (*It)->EffectiveAddress != Snapshot->EffectiveAddress)
            Failures.push_back(makeFailure(FailureStage::AtEnd,
                                           FailureClass::AtEndReplacementMissing,
                                           Snapshot->CandidateId,
                                           Snapshot->SymbolId));
    }
    for(const AtEndReplacementRecipe &Recipe : Plan.AtEndReplacements)
    {
        if(!findCandidate(Candidates, Recipe.CandidateId))
            Failures.push_back(makeFailure(FailureStage::AtEnd,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId, Recipe.SymbolId));
        if(!Recipe.WasAtEnd || !Recipe.ReplacementExists
           || !hasSorted(FinalBlockIds, Recipe.ReplacementBlockId))
            Failures.push_back(makeFailure(FailureStage::AtEnd,
                                           FailureClass::AtEndReplacementMissing,
                                           Recipe.CandidateId, Recipe.SymbolId,
                                           Recipe.ReplacementBlockId));
        if(!Recipe.AddressPreserved)
            Failures.push_back(makeFailure(FailureStage::AtEnd,
                                           FailureClass::AtEndAddressMismatch,
                                           Recipe.CandidateId, Recipe.SymbolId));
        auto It = std::lower_bound(
            AtEndSnapshots.begin(), AtEndSnapshots.end(), Recipe.SymbolId,
            [](const AtEndSymbolSnapshot *Snapshot, StableId SymbolId) {
                return Snapshot->SymbolId < SymbolId;
            });
        if(It == AtEndSnapshots.end() || (*It)->SymbolId != Recipe.SymbolId)
            Failures.push_back(makeFailure(FailureStage::AtEnd,
                                           FailureClass::AtEndReplacementMissing,
                                           Recipe.CandidateId,
                                           Recipe.SymbolId));
    }

    std::vector<ExpressionKey> ExpressionKeys;
    std::vector<StableId> ExpressionCandidates;
    ExpressionKeys.reserve(Plan.Expressions.size());
    for(const ExpressionRecipe &Recipe : Plan.Expressions)
    {
        const CandidateRecipe *Candidate =
            findCandidate(Candidates, Recipe.CandidateId);
        if(!Candidate)
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId));
        const IntervalSnapshot *Interval =
            findInterval(Intervals, Recipe.IntervalUuidId);
        if(!Interval
           || !spanFits(Recipe.Offset, Recipe.Width, 0, Interval->Size))
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::ExpressionIntervalInvalid,
                                           Recipe.CandidateId));
        if(!hasSorted(SymbolIds, Recipe.SymbolId))
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::ExistingSymbolMissing,
                                           Recipe.CandidateId, Recipe.SymbolId));
        const bool ActionValid =
            (Recipe.Action == ExpressionAction::Keep
             && Recipe.ExistingExpressionCount == 1
             && Recipe.ExistingExpressionMatches)
            || (Recipe.Action == ExpressionAction::Replace
                && Recipe.ExistingExpressionCount >= 1
                && Recipe.DestinationReserved)
            || (Recipe.Action == ExpressionAction::Create
                && Recipe.ExistingExpressionCount == 0
                && Recipe.DestinationReserved);
        if(!ActionValid)
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::ExpressionActionMismatch,
                                           Recipe.CandidateId));
        if(Candidate
           && (Recipe.IntervalUuidId != Candidate->SourceIntervalUuidId
               || Recipe.Offset != Candidate->OperandOffset))
            Failures.push_back(makeFailure(
                FailureStage::Expression,
                FailureClass::ExpressionDestinationMismatch,
                Recipe.CandidateId));
        std::optional<uint64_t> SemanticTarget;
        auto Symbol = std::lower_bound(
            SymbolBindings.begin(), SymbolBindings.end(), Recipe.SymbolId,
            [](const auto &Binding, StableId SymbolId) {
                return std::get<0>(Binding) < SymbolId;
            });
        if(Symbol != SymbolBindings.end()
           && std::get<0>(*Symbol) == Recipe.SymbolId)
            SemanticTarget = addSigned(std::get<2>(*Symbol), Recipe.Addend);
        if(Candidate && (Recipe.ResolvedTarget != Candidate->TargetAddress
                         || Recipe.SymbolId != Candidate->TargetSymbolId
                         || !SemanticTarget
                         || *SemanticTarget != Candidate->TargetAddress
                         || ((Candidate->CodeTarget
                              || Candidate->ExactDataTarget)
                             && Recipe.Addend != 0)))
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::ExpressionTargetMismatch,
                                           Recipe.CandidateId, Recipe.SymbolId));
        if(Candidate && Recipe.Width != Candidate->OperandWidth)
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::ExpressionWidthMismatch,
                                           Recipe.CandidateId));
        if(Recipe.Attributes != PcRelativeAttribute)
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::ExpressionAttributesMismatch,
                                           Recipe.CandidateId));
        if(Recipe.InvalidByteEditConflict)
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::InvalidByteEditConflict,
                                           Recipe.CandidateId));
        if(Recipe.EmbeddedRvaDestinationConflict)
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::EmbeddedRvaDestinationConflict,
                                           Recipe.CandidateId));
        ExpressionKeys.push_back({Recipe.IntervalUuidId, Recipe.Offset});
        ExpressionCandidates.push_back(Recipe.CandidateId);
    }
    std::sort(ExpressionKeys.begin(), ExpressionKeys.end());
    for(size_t I = 1; I < ExpressionKeys.size(); ++I)
        if(ExpressionKeys[I - 1] == ExpressionKeys[I])
        {
            Failure F = makeFailure(FailureStage::Expression,
                                    FailureClass::DuplicateExpressionDestination);
            F.IntervalUuidId = ExpressionKeys[I].IntervalUuidId;
            F.Offset = ExpressionKeys[I].Offset;
            Failures.push_back(F);
        }
    std::sort(ExpressionCandidates.begin(), ExpressionCandidates.end());
    for(size_t I = 1; I < ExpressionCandidates.size(); ++I)
        if(ExpressionCandidates[I - 1] == ExpressionCandidates[I])
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::DuplicateExpressionRecipe,
                                           ExpressionCandidates[I]));
    for(const CandidateRecipe &Candidate : Plan.Candidates)
        if(!hasSorted(ExpressionCandidates, Candidate.CandidateId))
            Failures.push_back(makeFailure(FailureStage::Expression,
                                           FailureClass::MissingExpressionRecipe,
                                           Candidate.CandidateId));

    std::vector<std::pair<ExpressionKey, uint64_t>> Sizes;
    Sizes.reserve(Plan.ExpressionSizes.size());
    for(const ExpressionSizeRecipe &Recipe : Plan.ExpressionSizes)
    {
        if(!findCandidate(Candidates, Recipe.CandidateId))
            Failures.push_back(makeFailure(FailureStage::Size,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId));
        Sizes.push_back({{Recipe.IntervalUuidId, Recipe.Offset}, Recipe.Width});
    }
    std::sort(Sizes.begin(), Sizes.end(),
              [](const auto &Left, const auto &Right) {
                  return Left.first < Right.first;
              });
    for(size_t I = 1; I < Sizes.size(); ++I)
        if(Sizes[I - 1].first == Sizes[I].first)
        {
            Failure F = makeFailure(FailureStage::Size,
                                    FailureClass::DuplicateExpressionSize);
            F.IntervalUuidId = Sizes[I].first.IntervalUuidId;
            F.Offset = Sizes[I].first.Offset;
            Failures.push_back(F);
        }
    for(const ExpressionRecipe &Recipe : Plan.Expressions)
    {
        const ExpressionKey Key{Recipe.IntervalUuidId, Recipe.Offset};
        auto It = std::lower_bound(
            Sizes.begin(), Sizes.end(), Key,
            [](const auto &Value, const ExpressionKey &Needle) {
                return Value.first < Needle;
            });
        if(It == Sizes.end() || !(It->first == Key))
            Failures.push_back(makeFailure(FailureStage::Size,
                                           FailureClass::MissingExpressionSize,
                                           Recipe.CandidateId));
        else if(It->second != Recipe.Width)
            Failures.push_back(makeFailure(FailureStage::Size,
                                           FailureClass::ExpressionSizeMismatch,
                                           Recipe.CandidateId));
    }

    std::vector<StableId> MarkerCandidates;
    MarkerCandidates.reserve(Plan.JccMarkers.size());
    for(const JccMarkerRecipe &Recipe : Plan.JccMarkers)
    {
        const CandidateRecipe *Candidate =
            findCandidate(Candidates, Recipe.CandidateId);
        if(!Candidate)
            Failures.push_back(makeFailure(FailureStage::Marker,
                                           FailureClass::RecipeWithoutCandidate,
                                           Recipe.CandidateId));
        else if(!isJcc(Candidate->Kind)
                || Recipe.OperandWidth != Candidate->OperandWidth
                || Recipe.InstructionSize != Candidate->InstructionSize
                || Recipe.TargetSymbolId != Candidate->TargetSymbolId
                || Recipe.IntervalUuidId != Candidate->SourceIntervalUuidId
                || Recipe.InstructionOffset != Candidate->InstructionOffset
                || Recipe.OperandOffset != Candidate->OperandOffset)
            Failures.push_back(makeFailure(FailureStage::Marker,
                                           FailureClass::InvalidJccMarker,
                                           Recipe.CandidateId));
        MarkerCandidates.push_back(Recipe.CandidateId);
    }
    std::sort(MarkerCandidates.begin(), MarkerCandidates.end());
    for(size_t I = 1; I < MarkerCandidates.size(); ++I)
        if(MarkerCandidates[I - 1] == MarkerCandidates[I])
            Failures.push_back(makeFailure(FailureStage::Marker,
                                           FailureClass::DuplicateJccMarker,
                                           MarkerCandidates[I]));
    for(const CandidateRecipe &Candidate : Plan.Candidates)
        if(isJcc(Candidate.Kind)
           && !hasSorted(MarkerCandidates, Candidate.CandidateId))
            Failures.push_back(makeFailure(FailureStage::Marker,
                                           FailureClass::MissingJccMarker,
                                           Candidate.CandidateId));

    std::vector<AuxDataKind> AuxKinds;
    AuxKinds.reserve(Plan.AuxData.size());
    for(const AuxDataRequirement &Requirement : Plan.AuxData)
    {
        AuxKinds.push_back(Requirement.Kind);
        if(Requirement.Action == AuxDataAction::Reuse && !Requirement.Exists)
            Failures.push_back(makeFailure(FailureStage::AuxData,
                                           FailureClass::MissingAuxData,
                                           0, Requirement.RecipeId));
        if(Requirement.Action == AuxDataAction::Create
           && !Requirement.Exists && !Requirement.CanCreate)
            Failures.push_back(makeFailure(FailureStage::AuxData,
                                           FailureClass::AuxDataCannotBeCreated,
                                           0, Requirement.RecipeId));
    }
    std::sort(AuxKinds.begin(), AuxKinds.end());
    for(size_t I = 1; I < AuxKinds.size(); ++I)
        if(AuxKinds[I - 1] == AuxKinds[I])
            Failures.push_back(makeFailure(FailureStage::AuxData,
                                           FailureClass::DuplicateAuxDataRequirement));
    const auto RequireAux = [&](AuxDataKind Kind, bool Required) {
        if(Required && !hasSorted(AuxKinds, Kind))
            Failures.push_back(makeFailure(FailureStage::AuxData,
                                           FailureClass::MissingAuxData));
    };
    RequireAux(AuxDataKind::SymbolicExpressionSizes,
               !Plan.ExpressionSizes.empty());
    RequireAux(AuxDataKind::MasmPcRelativeBranches,
               !Plan.JccMarkers.empty());
    RequireAux(AuxDataKind::Encodings, !Plan.Geometry.empty());
    RequireAux(AuxDataKind::Alignments, !Plan.Geometry.empty());
    return Failures;
}

template <typename State, typename Fingerprint, typename Prepare>
PreparationResult prepareMutationPlan(const State &Current,
                                      const ImmutableMutationPlan &Plan,
                                      Fingerprint &&GetFingerprint,
                                      Prepare &&PrepareRecipe)
{
    PreparationResult Result;
    Result.Counts = countPlan(Plan);
    if(GetFingerprint(Current) != Plan.SourceFingerprint)
        Result.Failures.push_back(detail::makeFailure(
            FailureStage::Snapshot, FailureClass::StaleModel));
    std::vector<Failure> StaticFailures = preflightMutationPlan(Plan);
    Result.Failures.insert(Result.Failures.end(), StaticFailures.begin(),
                           StaticFailures.end());

    // Preparation is read-only with respect to Current. Continue through every
    // recipe so a single run reports the complete dynamic failure set.
    uint64_t Index = 0;
    const auto PrepareOne = [&](FailureStage Stage, const auto &Recipe) {
        Failure F;
        ++Index;
        if(!PrepareRecipe(Current, Recipe, Index, F))
        {
            if(F.Class == FailureClass::None)
            {
                F = detail::makeFailure(Stage,
                                        FailureClass::PreparationFailure);
                F.Detail = Index;
            }
            Result.Failures.push_back(F);
        }
        else
            ++Result.Counts.PreparedOps;
    };
    for(const auto &Recipe : Plan.AuxData)
        PrepareOne(FailureStage::AuxData, Recipe);
    for(const auto &Recipe : Plan.Removals)
        PrepareOne(FailureStage::Geometry, Recipe);
    for(const auto &Recipe : Plan.Geometry)
        PrepareOne(FailureStage::Geometry, Recipe);
    for(const auto &Recipe : Plan.Symbols)
        PrepareOne(FailureStage::Symbol, Recipe);
    for(const auto &Recipe : Plan.SymbolBindings)
        PrepareOne(FailureStage::Symbol, Recipe);
    for(const auto &Recipe : Plan.AtEndReplacements)
        PrepareOne(FailureStage::AtEnd, Recipe);
    for(const auto &Recipe : Plan.OwnerHandoffs)
        PrepareOne(FailureStage::Function, Recipe);
    for(const auto &Recipe : Plan.Expressions)
        PrepareOne(FailureStage::Expression, Recipe);
    for(const auto &Recipe : Plan.ExpressionSizes)
        PrepareOne(FailureStage::Size, Recipe);
    for(const auto &Recipe : Plan.JccMarkers)
        PrepareOne(FailureStage::Marker, Recipe);

    if(Result.Failures.empty())
        Result.Ticket = PreparationTicket{
            Plan.PlanId, Plan.SourceFingerprint,
            mutationPlanFingerprint(Plan), detail::recipeCount(Plan)};
    return Result;
}

// Reject a stale ticket/model before the first write. Publication callbacks
// may allocate or throw; callers must let those exceptions escape as transform
// failures instead of converting them into std::terminate via false noexcept.
template <typename State, typename Fingerprint, typename Publish>
PublishResult publishMutationPlan(State &Current,
                                  const ImmutableMutationPlan &Plan,
                                  const PreparationTicket &Ticket,
                                  Fingerprint &&GetFingerprint,
                                  Publish &&PublishRecipe)
{
    if(Ticket.PlanId != Plan.PlanId
       || Ticket.SourceFingerprint != Plan.SourceFingerprint
       || Ticket.PlanFingerprint != mutationPlanFingerprint(Plan)
       || Ticket.MutationRecipes != detail::recipeCount(Plan)
       || GetFingerprint(Current) != Plan.SourceFingerprint)
        return {};

    PublishResult Result;
    for(const auto &Recipe : Plan.AuxData)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.Removals)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.Geometry)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.Symbols)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.SymbolBindings)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.OwnerHandoffs)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.AtEndReplacements)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.Expressions)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.ExpressionSizes)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    for(const auto &Recipe : Plan.JccMarkers)
    {
        PublishRecipe(Current, Recipe);
        ++Result.PublishedOps;
    }
    Result.Published = Result.PublishedOps == Ticket.MutationRecipes;
    return Result;
}

} // namespace ddisasm::pcrel::atomic

#endif // DDISASM_PASSES_PCRELATIVEATOMICPLAN_H
