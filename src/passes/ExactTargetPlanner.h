//===- ExactTargetPlanner.h ------------------------------------*- C++ -*-===//

#ifndef DDISASM_PASSES_EXACTTARGETPLANNER_H
#define DDISASM_PASSES_EXACTTARGETPLANNER_H

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <tuple>
#include <utility>
#include <vector>

namespace ddisasm::exact_target
{

    using StableId = uint64_t;

    enum class BlockKind : uint8_t
    {
        Code,
        Data,
    };

    enum class PartitionAction : uint8_t
    {
        Keep,
        Create,
    };

    enum class FailureClass : uint8_t
    {
        InvalidInterval,
        DuplicateInterval,
        InvalidBlock,
        UnknownBlockInterval,
        InvalidAnchor,
        UnknownAnchorInterval,
        ConflictingAnchorOwner,
        ConflictingDecodeMode,
        InvalidCarve,
        UnknownCarveInterval,
        UncoveredCarve,
        UncoveredAnchor,
        MissingPositiveAnchor,
        AmbiguousAnchor,
        UnknownSymbolBlock,
        InvalidSymbolAddress,
        MissingSymbolPartition,
        AmbiguousSymbolPartition,
        MissingOwner,
        ConflictingOwner,
        ZeroPositiveAmbiguity,
        AtEndDestinationMissing,
        FallbackMismatch,
        NameCollision,
        InvalidPlanPartition,
        DuplicateExpressionDestination,
        InvalidExpressionBytes,
        MissingImageBase,
        EmbeddedConflict,
        MarkerDestinationConflict,
    };

    enum class ExpressionOperation : uint8_t
    {
        Remove,
        RewriteSymAddrConst,
        RewriteSymAddrAddr,
        RecoverRva,
    };

    struct IntervalExtent
    {
        StableId IntervalId;
        uint64_t Begin;
        uint64_t End;
    };

    struct BlockSpan
    {
        StableId IntervalId;
        StableId BlockId;
        uint64_t Begin;
        uint64_t End;
        BlockKind Kind;
        uint64_t DecodeMode;
        bool HasEncoding;
        StableId EncodingId;
        bool HasAlignment;
        uint64_t Alignment;
        bool HasOwner;
        StableId OwnerId;
    };

    /// A point identity. It never implies an instruction-sized carve.
    struct AnchorRequest
    {
        StableId IntervalId;
        StableId AnchorId;
        uint64_t Address;
        BlockKind RequestedKind;
        bool RequirePositive;
        bool RequireCovered;
        bool HasOwner;
        StableId OwnerId;
        bool HasDecodeMode;
        uint64_t DecodeMode;
        bool ForceZero;
    };

    /// Remove only the requested block view over this exact range. Alternate
    /// Code/Data views survive independently.
    struct CarveRequest
    {
        StableId IntervalId;
        StableId CarveId;
        uint64_t Begin;
        uint64_t End;
        BlockKind RemoveKind;
        bool RequireCovered;
    };

    struct SymbolDescriptor
    {
        StableId SymbolId;
        StableId IntervalId;
        StableId SourceBlockId;
        uint64_t EffectiveAddress;
        BlockKind PreferredKind;
        bool AtEnd;
    };

    struct PartitionDescriptor
    {
        PartitionAction Action;
        StableId IntervalId;
        uint64_t Begin;
        uint64_t End;
        BlockKind Kind;
        StableId PrimarySourceBlockId;
        StableId AnchorId;
        uint64_t OriginalBlockBegin;
        uint64_t DecodeMode;
        bool HasEncoding;
        StableId EncodingId;
        bool HasAlignment;
        uint64_t Alignment;
        bool HasOwner;
        StableId OwnerId;
        size_t SourceBegin;
        size_t SourceCount;
    };

    struct SourceContributionDescriptor
    {
        size_t PartitionIndex;
        StableId SourceBlockId;
        uint64_t OverlapBegin;
        uint64_t OverlapEnd;
        BlockKind SourceKind;
    };

    struct RemovalDescriptor
    {
        StableId SourceBlockId;
        StableId CarveId;
        BlockKind RemovedKind;
        uint64_t Begin;
        uint64_t End;
    };

    struct AnchorBindingDescriptor
    {
        StableId AnchorId;
        size_t PartitionIndex;
        bool Positive;
    };

    struct SymbolBindingDescriptor
    {
        StableId SymbolId;
        size_t PartitionIndex;
        uint64_t EffectiveAddress;
        bool AtEnd;
    };

    struct AuxMetadataDescriptor
    {
        size_t PartitionIndex;
        StableId SourceBlockId;
        bool HasEncoding;
        StableId EncodingId;
        bool HasAlignment;
        uint64_t Alignment;
    };

    struct FunctionEntryRequest
    {
        StableId PlanId;
        uint64_t Entry;
        size_t EntryPartitionIndex;
        StableId NameId;
        StableId ExistingSymbolId;
        bool CreateName;
        bool AnalyzerEvidence;
        bool SelfOwnerEvidence;
        bool NameAvailable;
        bool NotNested;
        bool HasOwner;
        StableId OwnerId;
        uint64_t EntryBlockSize;
        uint64_t EntryInstructionSize;
    };

    struct PlannedFunctionEntry
    {
        StableId PlanId;
        uint64_t Entry;
        size_t EntryPartitionIndex;
        StableId NameId;
        StableId ExistingSymbolId;
        bool CreateName;
        StableId OwnerId;
        uint64_t EntryBlockSize;
        uint64_t EntryInstructionSize;
    };

    struct SymbolPlanRequest
    {
        StableId PlanId;
        StableId SymbolId;
        StableId NameId;
        uint64_t EffectiveAddress;
        bool AtEnd;
        size_t DestinationPartitionIndex;
        bool DestinationResolved;
        bool HasFallback;
        uint64_t FallbackEffectiveAddress;
        bool Create;
    };

    struct PlannedSymbol
    {
        StableId PlanId;
        StableId SymbolId;
        StableId NameId;
        uint64_t EffectiveAddress;
        bool AtEnd;
        size_t DestinationPartitionIndex;
        bool Create;
    };

    struct ExpressionPlanRequest
    {
        StableId PlanId;
        StableId IntervalId;
        uint64_t Source;
        uint64_t Target;
        uint64_t SourceOffset;
        uint64_t DestinationOffset;
        uint64_t Width;
        int64_t OldOffset;
        int64_t NewOffset;
        StableId SymbolPlanId;
        ExpressionOperation Operation;
        bool DestinationFree;
        bool ValidBytes;
        bool RequiresImageBase;
        bool HasImageBase;
        bool EmbeddedConflict;
    };

    struct PlannedExpression
    {
        StableId PlanId;
        StableId IntervalId;
        uint64_t Source;
        uint64_t Target;
        uint64_t SourceOffset;
        uint64_t DestinationOffset;
        uint64_t Width;
        int64_t OldOffset;
        int64_t NewOffset;
        StableId SymbolPlanId;
        ExpressionOperation Operation;
    };

    struct MarkerPlanRequest
    {
        StableId PlanId;
        StableId IntervalId;
        uint64_t SourceOffset;
        uint64_t DestinationOffset;
        uint64_t Width;
        bool DestinationFree;
        bool RemoveSource;
        bool RemoveDestination;
    };

    struct PlannedMarker
    {
        StableId PlanId;
        StableId IntervalId;
        uint64_t SourceOffset;
        uint64_t DestinationOffset;
        uint64_t Width;
        bool RemoveSource;
        bool RemoveDestination;
    };

    struct FinalizationRequests
    {
        std::vector<FunctionEntryRequest> Functions;
        std::vector<SymbolPlanRequest> Symbols;
        std::vector<ExpressionPlanRequest> Expressions;
        std::vector<MarkerPlanRequest> Markers;
    };

    struct FinalizationCounters
    {
        size_t InputFunctions{0};
        size_t InputSymbols{0};
        size_t InputExpressions{0};
        size_t InputMarkers{0};
        size_t PlannedFunctions{0};
        size_t PlannedSymbols{0};
        size_t PlannedExpressions{0};
        size_t PlannedMarkers{0};
        size_t Failures{0};
    };

    struct Failure
    {
        FailureClass Class;
        StableId IntervalId;
        StableId ItemId;
        StableId OtherId;
        uint64_t Begin;
        uint64_t End;
    };

    struct PlannerCounters
    {
        size_t InputIntervals;
        size_t InputBlocks;
        size_t InputAnchors;
        size_t InputCarves;
        size_t InputSymbols;
        size_t NormalizedAnchors;
        size_t NormalizedCarves;
        size_t BlockVisits;
        size_t AnchorVisits;
        size_t CarveVisits;
        size_t OverlapChecks;
        size_t Intersections;
        size_t Partitions;
        size_t KeptBlocks;
        size_t CreatedPartitions;
        size_t RemovedBlocks;
        size_t AnchorBindings;
        size_t AnchorPartitionLookups;
        size_t AnchorCarveLookups;
        size_t SymbolIndexLookups;
        size_t SymbolBindings;
        size_t Failures;
    };

    struct ExactTargetPlan
    {
        bool Accepted{false};
        PlannerCounters Counters{};
        std::vector<PartitionDescriptor> Partitions;
        std::vector<SourceContributionDescriptor> Sources;
        std::vector<RemovalDescriptor> Removals;
        std::vector<AnchorBindingDescriptor> AnchorBindings;
        std::vector<SymbolBindingDescriptor> SymbolBindings;
        std::vector<AuxMetadataDescriptor> AuxMetadata;
        std::vector<PlannedFunctionEntry> PlannedFunctions;
        std::vector<PlannedSymbol> PlannedSymbols;
        std::vector<PlannedExpression> PlannedExpressions;
        std::vector<PlannedMarker> PlannedMarkers;
        FinalizationCounters Finalization;
        std::vector<Failure> Failures;
    };

    inline void accumulatePlannerCounters(PlannerCounters &Total, const PlannerCounters &Pass)
    {
#define DDISASM_ADD_COUNTER(Field) Total.Field += Pass.Field
        DDISASM_ADD_COUNTER(InputIntervals);
        DDISASM_ADD_COUNTER(InputBlocks);
        DDISASM_ADD_COUNTER(InputAnchors);
        DDISASM_ADD_COUNTER(InputCarves);
        DDISASM_ADD_COUNTER(InputSymbols);
        DDISASM_ADD_COUNTER(NormalizedAnchors);
        DDISASM_ADD_COUNTER(NormalizedCarves);
        DDISASM_ADD_COUNTER(BlockVisits);
        DDISASM_ADD_COUNTER(AnchorVisits);
        DDISASM_ADD_COUNTER(CarveVisits);
        DDISASM_ADD_COUNTER(OverlapChecks);
        DDISASM_ADD_COUNTER(Intersections);
        DDISASM_ADD_COUNTER(Partitions);
        DDISASM_ADD_COUNTER(KeptBlocks);
        DDISASM_ADD_COUNTER(CreatedPartitions);
        DDISASM_ADD_COUNTER(RemovedBlocks);
        DDISASM_ADD_COUNTER(AnchorBindings);
        DDISASM_ADD_COUNTER(AnchorPartitionLookups);
        DDISASM_ADD_COUNTER(AnchorCarveLookups);
        DDISASM_ADD_COUNTER(SymbolIndexLookups);
        DDISASM_ADD_COUNTER(SymbolBindings);
        DDISASM_ADD_COUNTER(Failures);
#undef DDISASM_ADD_COUNTER
    }

    struct IntervalSweepCounters
    {
        size_t IntervalEnters{0};
        size_t IntervalExits{0};
        size_t TargetVisits{0};
    };

    inline std::map<uint64_t, StableId> resolveUniqueIntervals(
        std::vector<IntervalExtent> Intervals, std::vector<uint64_t> Targets,
        IntervalSweepCounters &Counters)
    {
        std::sort(Intervals.begin(), Intervals.end(),
                  [](const IntervalExtent &Left, const IntervalExtent &Right)
                  {
                      return std::tie(Left.Begin, Left.End, Left.IntervalId)
                             < std::tie(Right.Begin, Right.End, Right.IntervalId);
                  });
        std::sort(Targets.begin(), Targets.end());
        Targets.erase(std::unique(Targets.begin(), Targets.end()), Targets.end());
        std::multimap<uint64_t, StableId> Active;
        std::map<uint64_t, StableId> Result;
        size_t Next = 0;
        for(uint64_t Target : Targets)
        {
            ++Counters.TargetVisits;
            while(Next < Intervals.size() && Intervals[Next].Begin <= Target)
            {
                Active.emplace(Intervals[Next].End, Intervals[Next].IntervalId);
                ++Next;
                ++Counters.IntervalEnters;
            }
            while(!Active.empty() && Active.begin()->first <= Target)
            {
                Active.erase(Active.begin());
                ++Counters.IntervalExits;
            }
            if(Active.size() == 1)
                Result.emplace(Target, Active.begin()->second);
        }
        return Result;
    }

    inline bool hasStrictlyOverlappingCarves(std::vector<CarveRequest> Carves)
    {
        std::sort(Carves.begin(), Carves.end(),
                  [](const CarveRequest &Left, const CarveRequest &Right)
                  {
                      return std::tie(Left.IntervalId, Left.Begin, Left.End, Left.CarveId)
                             < std::tie(Right.IntervalId, Right.Begin, Right.End, Right.CarveId);
                  });
        for(size_t Index = 1; Index < Carves.size(); ++Index)
            if(Carves[Index - 1].IntervalId == Carves[Index].IntervalId
               && Carves[Index].Begin < Carves[Index - 1].End)
                return true;
        return false;
    }

    inline bool canMaterializeAnalyzerFunction(bool AnalyzerFunctionEvidence,
                                               size_t PositiveEntryBlocks, bool SelfOwnerEvidence,
                                               bool NameConflict, bool NestedEntry)
    {
        return AnalyzerFunctionEvidence && PositiveEntryBlocks == 1 && SelfOwnerEvidence
               && !NameConflict && !NestedEntry;
    }

    namespace detail
    {

        inline void fail(ExactTargetPlan &Plan, FailureClass Class, StableId Interval,
                         StableId Item, StableId Other, uint64_t Begin, uint64_t End)
        {
            Plan.Failures.push_back({Class, Interval, Item, Other, Begin, End});
        }

        inline auto viewKey(StableId Interval, BlockKind Kind)
        {
            return std::make_pair(Interval, Kind);
        }

        struct AnchorWork
        {
            AnchorRequest Request;
            std::vector<StableId> Aliases;
        };

        struct CarveWork
        {
            CarveRequest Request;
            std::vector<StableId> Aliases;
        };

        struct PartitionWork
        {
            PartitionDescriptor Partition;
            std::vector<SourceContributionDescriptor> Sources;
        };

        inline bool partitionLess(const PartitionWork &Left, const PartitionWork &Right)
        {
            const auto &A = Left.Partition;
            const auto &B = Right.Partition;
            return std::tie(A.IntervalId, A.Kind, A.Begin, A.End, A.Action, A.PrimarySourceBlockId,
                            A.AnchorId)
                   < std::tie(B.IntervalId, B.Kind, B.Begin, B.End, B.Action,
                              B.PrimarySourceBlockId, B.AnchorId);
        }

    } // namespace detail

    inline ExactTargetPlan planExactTargets(const std::vector<IntervalExtent> &InputIntervals,
                                            const std::vector<BlockSpan> &InputBlocks,
                                            const std::vector<AnchorRequest> &InputAnchors,
                                            const std::vector<CarveRequest> &InputCarves,
                                            const std::vector<SymbolDescriptor> &InputSymbols = {})
    {
        using namespace detail;
        ExactTargetPlan Plan;
        Plan.Counters.InputIntervals = InputIntervals.size();
        Plan.Counters.InputBlocks = InputBlocks.size();
        Plan.Counters.InputAnchors = InputAnchors.size();
        Plan.Counters.InputCarves = InputCarves.size();
        Plan.Counters.InputSymbols = InputSymbols.size();

        std::map<StableId, IntervalExtent> Intervals;
        for(const auto &Interval : InputIntervals)
        {
            if(Interval.Begin > Interval.End)
                fail(Plan, FailureClass::InvalidInterval, Interval.IntervalId, Interval.IntervalId,
                     0, Interval.Begin, Interval.End);
            else if(!Intervals.emplace(Interval.IntervalId, Interval).second)
                fail(Plan, FailureClass::DuplicateInterval, Interval.IntervalId,
                     Interval.IntervalId, 0, Interval.Begin, Interval.End);
        }

        std::vector<BlockSpan> Blocks = InputBlocks;
        std::sort(Blocks.begin(), Blocks.end(),
                  [](const auto &Left, const auto &Right)
                  {
                      return std::tie(Left.IntervalId, Left.Kind, Left.Begin, Left.End,
                                      Left.BlockId)
                             < std::tie(Right.IntervalId, Right.Kind, Right.Begin, Right.End,
                                        Right.BlockId);
                  });
        std::map<StableId, BlockSpan> BlocksById;
        for(const auto &Block : Blocks)
        {
            auto Interval = Intervals.find(Block.IntervalId);
            if(Block.Begin >= Block.End)
                fail(Plan, FailureClass::InvalidBlock, Block.IntervalId, Block.BlockId, 0,
                     Block.Begin, Block.End);
            else if(Interval == Intervals.end() || Block.Begin < Interval->second.Begin
                    || Interval->second.End < Block.End)
                fail(Plan, FailureClass::UnknownBlockInterval, Block.IntervalId, Block.BlockId, 0,
                     Block.Begin, Block.End);
            if(!BlocksById.emplace(Block.BlockId, Block).second)
                fail(Plan, FailureClass::InvalidBlock, Block.IntervalId, Block.BlockId,
                     Block.BlockId, Block.Begin, Block.End);
        }

        std::vector<AnchorRequest> SortedAnchors = InputAnchors;
        std::sort(SortedAnchors.begin(), SortedAnchors.end(),
                  [](const auto &Left, const auto &Right)
                  {
                      return std::tie(Left.IntervalId, Left.RequestedKind, Left.Address,
                                      Left.ForceZero, Left.AnchorId)
                             < std::tie(Right.IntervalId, Right.RequestedKind, Right.Address,
                                        Right.ForceZero, Right.AnchorId);
                  });
        std::vector<AnchorWork> Anchors;
        for(const auto &Anchor : SortedAnchors)
        {
            ++Plan.Counters.AnchorVisits;
            auto Interval = Intervals.find(Anchor.IntervalId);
            if(Interval == Intervals.end() || Anchor.Address < Interval->second.Begin
               || Interval->second.End < Anchor.Address)
            {
                fail(Plan, FailureClass::UnknownAnchorInterval, Anchor.IntervalId, Anchor.AnchorId,
                     0, Anchor.Address, Anchor.Address);
                continue;
            }
            if(!Anchors.empty()
               && viewKey(Anchors.back().Request.IntervalId, Anchors.back().Request.RequestedKind)
                      == viewKey(Anchor.IntervalId, Anchor.RequestedKind)
               && Anchors.back().Request.Address == Anchor.Address
               && Anchors.back().Request.ForceZero == Anchor.ForceZero)
            {
                auto &Existing = Anchors.back().Request;
                if(Existing.HasOwner != Anchor.HasOwner
                   || (Existing.HasOwner && Existing.OwnerId != Anchor.OwnerId))
                    fail(Plan, FailureClass::ConflictingAnchorOwner, Anchor.IntervalId,
                         Anchor.AnchorId, Existing.AnchorId, Anchor.Address, Anchor.Address);
                else if(Existing.HasDecodeMode != Anchor.HasDecodeMode
                        || (Existing.HasDecodeMode && Existing.DecodeMode != Anchor.DecodeMode))
                    fail(Plan, FailureClass::ConflictingDecodeMode, Anchor.IntervalId,
                         Anchor.AnchorId, Existing.AnchorId, Anchor.Address, Anchor.Address);
                else
                {
                    Existing.RequirePositive |= Anchor.RequirePositive;
                    Existing.RequireCovered |= Anchor.RequireCovered;
                    Anchors.back().Aliases.push_back(Anchor.AnchorId);
                }
                continue;
            }
            Anchors.push_back({Anchor, {}});
        }
        Plan.Counters.NormalizedAnchors = Anchors.size();

        std::vector<CarveRequest> SortedCarves = InputCarves;
        std::sort(SortedCarves.begin(), SortedCarves.end(),
                  [](const auto &Left, const auto &Right)
                  {
                      return std::tie(Left.IntervalId, Left.RemoveKind, Left.Begin, Left.End,
                                      Left.CarveId)
                             < std::tie(Right.IntervalId, Right.RemoveKind, Right.Begin, Right.End,
                                        Right.CarveId);
                  });
        std::vector<CarveWork> Carves;
        for(const auto &Carve : SortedCarves)
        {
            ++Plan.Counters.CarveVisits;
            auto Interval = Intervals.find(Carve.IntervalId);
            if(Carve.Begin >= Carve.End)
            {
                fail(Plan, FailureClass::InvalidCarve, Carve.IntervalId, Carve.CarveId, 0,
                     Carve.Begin, Carve.End);
                continue;
            }
            if(Interval == Intervals.end() || Carve.Begin < Interval->second.Begin
               || Interval->second.End < Carve.End)
            {
                fail(Plan, FailureClass::UnknownCarveInterval, Carve.IntervalId, Carve.CarveId, 0,
                     Carve.Begin, Carve.End);
                continue;
            }
            if(!Carves.empty()
               && viewKey(Carves.back().Request.IntervalId, Carves.back().Request.RemoveKind)
                      == viewKey(Carve.IntervalId, Carve.RemoveKind)
               // Adjacent instruction carves share a boundary but each exact
               // begin may independently provide a positive alternate Code
               // extent for an AnchorRequest.  Merge true overlaps only;
               // collapsing adjacency would erase the later anchor's extent.
               && Carve.Begin < Carves.back().Request.End)
            {
                Carves.back().Request.End = std::max(Carves.back().Request.End, Carve.End);
                Carves.back().Request.RequireCovered |= Carve.RequireCovered;
                Carves.back().Aliases.push_back(Carve.CarveId);
                continue;
            }
            Carves.push_back({Carve, {}});
        }
        Plan.Counters.NormalizedCarves = Carves.size();

        std::map<StableId, std::vector<SymbolDescriptor>> SymbolsByBlock;
        for(const auto &Symbol : InputSymbols)
        {
            auto Block = BlocksById.find(Symbol.SourceBlockId);
            if(Block == BlocksById.end() || Block->second.IntervalId != Symbol.IntervalId)
            {
                fail(Plan, FailureClass::UnknownSymbolBlock, Symbol.IntervalId, Symbol.SymbolId,
                     Symbol.SourceBlockId, Symbol.EffectiveAddress, Symbol.EffectiveAddress);
                continue;
            }
            if(Symbol.EffectiveAddress < Block->second.Begin
               || Block->second.End < Symbol.EffectiveAddress)
            {
                fail(Plan, FailureClass::InvalidSymbolAddress, Symbol.IntervalId, Symbol.SymbolId,
                     Symbol.SourceBlockId, Symbol.EffectiveAddress, Symbol.EffectiveAddress);
                continue;
            }
            SymbolsByBlock[Symbol.SourceBlockId].push_back(Symbol);
        }

        std::vector<PartitionWork> Work;
        std::vector<std::vector<std::pair<uint64_t, uint64_t>>> CarveCoverage(Carves.size());
        std::vector<std::vector<SourceContributionDescriptor>> CarveSources(Carves.size());
        size_t FirstAnchor = 0;
        size_t FirstCarve = 0;
        for(const auto &Block : Blocks)
        {
            ++Plan.Counters.BlockVisits;
            const auto Key = viewKey(Block.IntervalId, Block.Kind);
            while(FirstAnchor < Anchors.size()
                  && (viewKey(Anchors[FirstAnchor].Request.IntervalId,
                              Anchors[FirstAnchor].Request.RequestedKind)
                          < Key
                      || (viewKey(Anchors[FirstAnchor].Request.IntervalId,
                                  Anchors[FirstAnchor].Request.RequestedKind)
                              == Key
                          && Anchors[FirstAnchor].Request.Address <= Block.Begin)))
                ++FirstAnchor;
            while(FirstCarve < Carves.size()
                  && (viewKey(Carves[FirstCarve].Request.IntervalId,
                              Carves[FirstCarve].Request.RemoveKind)
                          < Key
                      || (viewKey(Carves[FirstCarve].Request.IntervalId,
                                  Carves[FirstCarve].Request.RemoveKind)
                              == Key
                          && Carves[FirstCarve].Request.End <= Block.Begin)))
                ++FirstCarve;

            std::vector<uint64_t> Cuts = {Block.Begin, Block.End};
            for(size_t Index = FirstAnchor; Index < Anchors.size(); ++Index)
            {
                const auto &Anchor = Anchors[Index].Request;
                if(viewKey(Anchor.IntervalId, Anchor.RequestedKind) != Key
                   || Block.End <= Anchor.Address)
                    break;
                ++Plan.Counters.OverlapChecks;
                if(Block.Begin < Anchor.Address && Anchor.Address < Block.End)
                {
                    Cuts.push_back(Anchor.Address);
                    ++Plan.Counters.Intersections;
                }
            }
            for(size_t Index = FirstCarve; Index < Carves.size(); ++Index)
            {
                const auto &Carve = Carves[Index].Request;
                if(viewKey(Carve.IntervalId, Carve.RemoveKind) != Key || Block.End <= Carve.Begin)
                    break;
                ++Plan.Counters.OverlapChecks;
                if(Carve.End <= Block.Begin)
                    continue;
                Cuts.push_back(std::max(Block.Begin, Carve.Begin));
                Cuts.push_back(std::min(Block.End, Carve.End));
                CarveCoverage[Index].emplace_back(std::max(Block.Begin, Carve.Begin),
                                                  std::min(Block.End, Carve.End));
                CarveSources[Index].push_back({0, Block.BlockId, std::max(Block.Begin, Carve.Begin),
                                               std::min(Block.End, Carve.End), Block.Kind});
                ++Plan.Counters.Intersections;
            }
            if(auto It = SymbolsByBlock.find(Block.BlockId); It != SymbolsByBlock.end())
                for(const auto &Symbol : It->second)
                    if(Block.Begin < Symbol.EffectiveAddress && Symbol.EffectiveAddress < Block.End)
                        Cuts.push_back(Symbol.EffectiveAddress);
            std::sort(Cuts.begin(), Cuts.end());
            Cuts.erase(std::unique(Cuts.begin(), Cuts.end()), Cuts.end());

            bool Removed = false;
            std::vector<PartitionWork> BlockPartitions;
            size_t CarveIndex = FirstCarve;
            for(size_t Cut = 1; Cut < Cuts.size(); ++Cut)
            {
                const uint64_t Begin = Cuts[Cut - 1];
                const uint64_t End = Cuts[Cut];
                while(CarveIndex < Carves.size()
                      && (viewKey(Carves[CarveIndex].Request.IntervalId,
                                  Carves[CarveIndex].Request.RemoveKind)
                              < Key
                          || (viewKey(Carves[CarveIndex].Request.IntervalId,
                                      Carves[CarveIndex].Request.RemoveKind)
                                  == Key
                              && Carves[CarveIndex].Request.End <= Begin)))
                    ++CarveIndex;
                const bool IsRemoved = CarveIndex < Carves.size()
                                       && viewKey(Carves[CarveIndex].Request.IntervalId,
                                                  Carves[CarveIndex].Request.RemoveKind)
                                              == Key
                                       && Carves[CarveIndex].Request.Begin <= Begin
                                       && End <= Carves[CarveIndex].Request.End;
                if(IsRemoved)
                {
                    if(!Removed)
                        Plan.Removals.push_back({Block.BlockId, Carves[CarveIndex].Request.CarveId,
                                                 Block.Kind, Block.Begin, Block.End});
                    Removed = true;
                    continue;
                }
                PartitionDescriptor Partition{PartitionAction::Create,
                                              Block.IntervalId,
                                              Begin,
                                              End,
                                              Block.Kind,
                                              Block.BlockId,
                                              0,
                                              Block.Begin,
                                              Block.DecodeMode,
                                              Block.HasEncoding,
                                              Block.EncodingId,
                                              Block.HasAlignment && Begin == Block.Begin,
                                              Block.Alignment,
                                              Block.HasOwner,
                                              Block.OwnerId,
                                              0,
                                              0};
                BlockPartitions.push_back(
                    {Partition, {{0, Block.BlockId, Begin, End, Block.Kind}}});
            }
            if(!Removed && BlockPartitions.size() == 1
               && BlockPartitions[0].Partition.Begin == Block.Begin
               && BlockPartitions[0].Partition.End == Block.End)
                BlockPartitions[0].Partition.Action = PartitionAction::Keep;
            Work.insert(Work.end(), BlockPartitions.begin(), BlockPartitions.end());
        }

        for(size_t Index = 0; Index < Carves.size(); ++Index)
        {
            if(!Carves[Index].Request.RequireCovered)
                continue;
            auto &Coverage = CarveCoverage[Index];
            std::sort(Coverage.begin(), Coverage.end());
            uint64_t Covered = Carves[Index].Request.Begin;
            for(const auto &[Begin, End] : Coverage)
            {
                if(Begin > Covered)
                    break;
                Covered = std::max(Covered, End);
            }
            if(Covered < Carves[Index].Request.End)
                fail(Plan, FailureClass::UncoveredCarve, Carves[Index].Request.IntervalId,
                     Carves[Index].Request.CarveId, 0, Covered, Carves[Index].Request.End);
        }

        using AnchorPartitionKey = std::tuple<StableId, BlockKind, uint64_t>;
        std::map<AnchorPartitionKey, std::vector<size_t>> AnchorPartitionIndex;
        for(size_t Index = 0; Index < Work.size(); ++Index)
        {
            const auto &Partition = Work[Index].Partition;
            if(Partition.Begin != Partition.End)
                AnchorPartitionIndex[{Partition.IntervalId, Partition.Kind, Partition.Begin}]
                    .push_back(Index);
        }
        using AnchorCarveKey = std::tuple<StableId, uint64_t, BlockKind>;
        std::map<AnchorCarveKey, std::vector<size_t>> AnchorCarveIndex;
        for(size_t Index = 0; Index < Carves.size(); ++Index)
        {
            const auto &Carve = Carves[Index].Request;
            AnchorCarveIndex[{Carve.IntervalId, Carve.Begin, Carve.RemoveKind}].push_back(Index);
        }

        // Apply requested owner/decode metadata at exact partition starts and add
        // zero anchors only when explicitly permitted.
        for(const auto &AnchorWork : Anchors)
        {
            const auto &Anchor = AnchorWork.Request;
            std::vector<size_t> Positive;
            ++Plan.Counters.AnchorPartitionLookups;
            auto ExistingPartitions = AnchorPartitionIndex.find(
                {Anchor.IntervalId, Anchor.RequestedKind, Anchor.Address});
            if(!Anchor.ForceZero && ExistingPartitions != AnchorPartitionIndex.end())
            {
                Positive = ExistingPartitions->second;
                for(size_t Index : Positive)
                {
                    auto &Partition = Work[Index].Partition;
                    if(Anchor.HasOwner)
                    {
                        if(Partition.HasOwner && Partition.OwnerId != Anchor.OwnerId
                           && Partition.OriginalBlockBegin == Partition.Begin)
                            fail(Plan, FailureClass::ConflictingAnchorOwner, Anchor.IntervalId,
                                 Anchor.AnchorId, Partition.PrimarySourceBlockId, Anchor.Address,
                                 Anchor.Address);
                        else
                        {
                            Partition.HasOwner = true;
                            Partition.OwnerId = Anchor.OwnerId;
                        }
                    }
                    if(Anchor.HasDecodeMode)
                        Partition.DecodeMode = Anchor.DecodeMode;
                    Partition.AnchorId = Anchor.AnchorId;
                }
            }
            bool Covered = !Positive.empty();
            // A carve may provide the independently validated positive extent for
            // a new alternate view. The anchor supplies only the begin identity;
            // it never invents Carve.End from an instruction size.
            if(Positive.empty() && Anchor.RequirePositive && !Anchor.ForceZero)
            {
                ++Plan.Counters.AnchorCarveLookups;
                const BlockKind OppositeKind =
                    Anchor.RequestedKind == BlockKind::Code ? BlockKind::Data : BlockKind::Code;
                std::vector<size_t> MatchingCarves;
                if(auto Found =
                       AnchorCarveIndex.find({Anchor.IntervalId, Anchor.Address, OppositeKind});
                   Found != AnchorCarveIndex.end())
                    MatchingCarves = Found->second;
                if(MatchingCarves.size() == 1)
                {
                    const size_t CarveIndex = MatchingCarves.front();
                    const auto &Carve = Carves[CarveIndex].Request;
                    auto Sources = CarveSources[CarveIndex];
                    StableId Primary =
                        Sources.empty() ? StableId{0} : Sources.front().SourceBlockId;
                    uint64_t OriginalBegin =
                        Primary == 0 ? Carve.Begin : BlocksById.at(Primary).Begin;
                    PartitionDescriptor Partition{
                        PartitionAction::Create,
                        Anchor.IntervalId,
                        Carve.Begin,
                        Carve.End,
                        Anchor.RequestedKind,
                        Primary,
                        Anchor.AnchorId,
                        OriginalBegin,
                        Anchor.HasDecodeMode ? Anchor.DecodeMode : uint64_t{0},
                        false,
                        0,
                        false,
                        0,
                        Anchor.HasOwner,
                        Anchor.OwnerId,
                        0,
                        0};
                    Work.push_back({Partition, std::move(Sources)});
                    Positive.push_back(Work.size() - 1);
                    AnchorPartitionIndex[{Anchor.IntervalId, Anchor.RequestedKind, Anchor.Address}]
                        .push_back(Work.size() - 1);
                    Covered = true;
                }
                else if(MatchingCarves.size() > 1)
                    fail(Plan, FailureClass::AmbiguousAnchor, Anchor.IntervalId, Anchor.AnchorId, 0,
                         Anchor.Address, Anchor.Address);
            }
            if(Anchor.RequireCovered && !Covered)
                fail(Plan, FailureClass::UncoveredAnchor, Anchor.IntervalId, Anchor.AnchorId, 0,
                     Anchor.Address, Anchor.Address);
            if(Positive.size() > 1)
                fail(Plan, FailureClass::AmbiguousAnchor, Anchor.IntervalId, Anchor.AnchorId, 0,
                     Anchor.Address, Anchor.Address);
            else if(Positive.empty() && Anchor.RequirePositive && !Anchor.ForceZero)
                fail(Plan, FailureClass::MissingPositiveAnchor, Anchor.IntervalId, Anchor.AnchorId,
                     0, Anchor.Address, Anchor.Address);
            else if(Positive.empty())
            {
                PartitionDescriptor Zero{PartitionAction::Create,
                                         Anchor.IntervalId,
                                         Anchor.Address,
                                         Anchor.Address,
                                         Anchor.RequestedKind,
                                         0,
                                         Anchor.AnchorId,
                                         Anchor.Address,
                                         Anchor.HasDecodeMode ? Anchor.DecodeMode : uint64_t{0},
                                         false,
                                         0,
                                         false,
                                         0,
                                         Anchor.HasOwner,
                                         Anchor.OwnerId,
                                         0,
                                         0};
                Work.push_back({Zero, {}});
            }
        }

        std::sort(Work.begin(), Work.end(), partitionLess);
        for(size_t Index = 0; Index < Work.size(); ++Index)
        {
            auto &Item = Work[Index];
            Item.Partition.SourceBegin = Plan.Sources.size();
            Item.Partition.SourceCount = Item.Sources.size();
            for(auto Source : Item.Sources)
            {
                Source.PartitionIndex = Index;
                Plan.Sources.push_back(Source);
            }
            if(Item.Partition.HasEncoding || Item.Partition.HasAlignment)
                Plan.AuxMetadata.push_back({Index, Item.Partition.PrimarySourceBlockId,
                                            Item.Partition.HasEncoding, Item.Partition.EncodingId,
                                            Item.Partition.HasAlignment, Item.Partition.Alignment});
            if(Item.Partition.Action == PartitionAction::Keep)
                ++Plan.Counters.KeptBlocks;
            else
                ++Plan.Counters.CreatedPartitions;
            Plan.Partitions.push_back(Item.Partition);
        }

        using IndexKey = std::tuple<StableId, BlockKind, uint64_t>;
        std::map<IndexKey, std::vector<size_t>> BeginIndex;
        std::map<IndexKey, std::vector<size_t>> EndIndex;
        for(size_t Index = 0; Index < Plan.Partitions.size(); ++Index)
        {
            const auto &Partition = Plan.Partitions[Index];
            BeginIndex[{Partition.IntervalId, Partition.Kind, Partition.Begin}].push_back(Index);
            EndIndex[{Partition.IntervalId, Partition.Kind, Partition.End}].push_back(Index);
        }
        for(const auto &AnchorWork : Anchors)
        {
            const auto &Anchor = AnchorWork.Request;
            const auto Found =
                BeginIndex.find({Anchor.IntervalId, Anchor.RequestedKind, Anchor.Address});
            if(Found == BeginIndex.end())
                continue;
            std::vector<size_t> Candidates;
            for(size_t Index : Found->second)
                if(Plan.Partitions[Index].AnchorId == Anchor.AnchorId)
                    Candidates.push_back(Index);
            if(Candidates.empty() && Found->second.size() == 1)
                Candidates = Found->second;
            if(Candidates.size() != 1)
                continue;
            const size_t Index = Candidates.front();
            Plan.AnchorBindings.push_back(
                {Anchor.AnchorId, Index,
                 Plan.Partitions[Index].Begin != Plan.Partitions[Index].End});
            for(StableId Alias : AnchorWork.Aliases)
                Plan.AnchorBindings.push_back(
                    {Alias, Index, Plan.Partitions[Index].Begin != Plan.Partitions[Index].End});
        }

        for(const auto &Symbol : InputSymbols)
        {
            ++Plan.Counters.SymbolIndexLookups;
            const IndexKey Key{Symbol.IntervalId, Symbol.PreferredKind, Symbol.EffectiveAddress};
            const auto &Index = Symbol.AtEnd ? EndIndex : BeginIndex;
            auto Found = Index.find(Key);
            std::vector<size_t> Candidates;
            if(Found != Index.end())
                for(size_t PartitionIndex : Found->second)
                {
                    const auto &Partition = Plan.Partitions[PartitionIndex];
                    bool FromSource = Partition.PrimarySourceBlockId == Symbol.SourceBlockId;
                    for(size_t Source = Partition.SourceBegin;
                        !FromSource && Source < Partition.SourceBegin + Partition.SourceCount;
                        ++Source)
                        FromSource = Plan.Sources[Source].SourceBlockId == Symbol.SourceBlockId;
                    if(FromSource)
                        Candidates.push_back(PartitionIndex);
                }
            if(Candidates.empty())
                fail(Plan, FailureClass::MissingSymbolPartition, Symbol.IntervalId, Symbol.SymbolId,
                     Symbol.SourceBlockId, Symbol.EffectiveAddress, Symbol.EffectiveAddress);
            else if(Candidates.size() > 1)
                fail(Plan, FailureClass::AmbiguousSymbolPartition, Symbol.IntervalId,
                     Symbol.SymbolId, Symbol.SourceBlockId, Symbol.EffectiveAddress,
                     Symbol.EffectiveAddress);
            else
                Plan.SymbolBindings.push_back(
                    {Symbol.SymbolId, Candidates.front(), Symbol.EffectiveAddress, Symbol.AtEnd});
        }

        Plan.Counters.Partitions = Plan.Partitions.size();
        Plan.Counters.RemovedBlocks = Plan.Removals.size();
        Plan.Counters.AnchorBindings = Plan.AnchorBindings.size();
        Plan.Counters.SymbolBindings = Plan.SymbolBindings.size();
        Plan.Counters.Failures = Plan.Failures.size();
        Plan.Accepted = Plan.Failures.empty();
        return Plan;
    }

    /// Complete a geometry plan with immutable function, symbol, expression,
    /// and marker operations.  The routine is deliberately pure: every
    /// request is validated, all failures are accumulated, and no caller-owned
    /// state is mutated.  Consumers must commit the returned operations only
    /// when Accepted is true.
    inline ExactTargetPlan finalizeExactTargetPlan(ExactTargetPlan Plan,
                                                   const FinalizationRequests &Requests)
    {
        Plan.PlannedFunctions.clear();
        Plan.PlannedSymbols.clear();
        Plan.PlannedExpressions.clear();
        Plan.PlannedMarkers.clear();
        Plan.Finalization = {};
        Plan.Finalization.InputFunctions = Requests.Functions.size();
        Plan.Finalization.InputSymbols = Requests.Symbols.size();
        Plan.Finalization.InputExpressions = Requests.Expressions.size();
        Plan.Finalization.InputMarkers = Requests.Markers.size();
        const size_t InitialFailureCount = Plan.Failures.size();

        const auto AddFailure = [&Plan](FailureClass Class, StableId IntervalId, StableId ItemId,
                                        StableId OtherId, uint64_t Begin, uint64_t End)
        { Plan.Failures.push_back({Class, IntervalId, ItemId, OtherId, Begin, End}); };
        const auto CheckedEnd = [](uint64_t Begin, uint64_t Width)
        {
            if(Width > std::numeric_limits<uint64_t>::max() - Begin)
                return std::numeric_limits<uint64_t>::max();
            return Begin + Width;
        };

        struct PartitionShape
        {
            size_t ZeroCount{0};
            size_t PositiveCount{0};
            size_t FirstZero{0};
            size_t FirstPositive{0};
        };
        using PartitionPoint = std::tuple<StableId, BlockKind, uint64_t>;
        std::map<PartitionPoint, PartitionShape> PartitionShapes;
        for(size_t Index = 0; Index < Plan.Partitions.size(); ++Index)
        {
            const auto &Partition = Plan.Partitions[Index];
            auto &Shape = PartitionShapes[{Partition.IntervalId, Partition.Kind, Partition.Begin}];
            if(Partition.Begin == Partition.End)
            {
                if(Shape.ZeroCount++ == 0)
                    Shape.FirstZero = Index;
            }
            else
            {
                if(Shape.PositiveCount++ == 0)
                    Shape.FirstPositive = Index;
            }
        }
        for(const auto &[Point, Shape] : PartitionShapes)
            if(Shape.ZeroCount != 0 && Shape.PositiveCount != 0)
            {
                const auto &[IntervalId, Kind, Address] = Point;
                (void)Kind;
                AddFailure(FailureClass::ZeroPositiveAmbiguity, IntervalId, Shape.FirstZero,
                           Shape.FirstPositive, Address, Address);
            }

        std::map<StableId, StableId> FunctionPlanIds;
        std::map<uint64_t, StableId> FunctionEntries;
        std::map<StableId, uint64_t> Names;
        for(const auto &Request : Requests.Functions)
        {
            bool Valid = true;
            auto [PlanIdIt, UniquePlanId] = FunctionPlanIds.emplace(Request.PlanId, Request.PlanId);
            if(!UniquePlanId)
            {
                AddFailure(FailureClass::NameCollision, 0, Request.PlanId, PlanIdIt->second,
                           Request.Entry, Request.Entry);
                Valid = false;
            }

            const PartitionDescriptor *Partition = nullptr;
            if(Request.EntryPartitionIndex >= Plan.Partitions.size())
            {
                AddFailure(FailureClass::InvalidPlanPartition, 0, Request.PlanId,
                           Request.EntryPartitionIndex, Request.Entry, Request.Entry);
                Valid = false;
            }
            else
            {
                Partition = &Plan.Partitions[Request.EntryPartitionIndex];
                if(Partition->Kind != BlockKind::Code || Partition->Begin != Request.Entry
                   || Partition->Begin >= Partition->End)
                {
                    AddFailure(FailureClass::InvalidPlanPartition, Partition->IntervalId,
                               Request.PlanId, Request.EntryPartitionIndex, Request.Entry,
                               Request.Entry);
                    Valid = false;
                }
                else
                {
                    const auto Shape = PartitionShapes.find(
                        {Partition->IntervalId, BlockKind::Code, Request.Entry});
                    if(Shape == PartitionShapes.end() || Shape->second.PositiveCount != 1)
                    {
                        AddFailure(FailureClass::ZeroPositiveAmbiguity, Partition->IntervalId,
                                   Request.PlanId, Request.EntryPartitionIndex, Request.Entry,
                                   Request.Entry);
                        Valid = false;
                    }
                }
            }

            if(!Request.AnalyzerEvidence || !Request.HasOwner)
            {
                AddFailure(FailureClass::MissingOwner, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, Request.OwnerId, Request.Entry, Request.Entry);
                Valid = false;
            }
            if(!Request.SelfOwnerEvidence || (Request.HasOwner && Request.OwnerId != Request.Entry))
            {
                AddFailure(FailureClass::ConflictingOwner, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, Request.OwnerId, Request.Entry, Request.Entry);
                Valid = false;
            }

            const bool InvalidSizes =
                Request.EntryInstructionSize == 0
                || Request.EntryBlockSize < Request.EntryInstructionSize
                || (Partition
                    && Request.EntryInstructionSize
                           > Partition->End - Partition->Begin);
            if(InvalidSizes)
            {
                AddFailure(FailureClass::InvalidPlanPartition,
                           Partition ? Partition->IntervalId : 0, Request.PlanId,
                           Request.EntryInstructionSize, Request.Entry,
                           CheckedEnd(Request.Entry, Request.EntryBlockSize));
                Valid = false;
            }
            if(!Request.NameAvailable)
            {
                AddFailure(FailureClass::NameCollision, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, Request.NameId, Request.Entry, Request.Entry);
                Valid = false;
            }
            if(!Request.NotNested)
            {
                AddFailure(FailureClass::EmbeddedConflict, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, Request.OwnerId, Request.Entry,
                           CheckedEnd(Request.Entry, Request.EntryBlockSize));
                Valid = false;
            }

            auto [EntryIt, UniqueEntry] = FunctionEntries.emplace(Request.Entry, Request.PlanId);
            if(!UniqueEntry && EntryIt->second != Request.PlanId)
            {
                AddFailure(FailureClass::ConflictingOwner, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, EntryIt->second, Request.Entry, Request.Entry);
                Valid = false;
            }
            auto [NameIt, UniqueName] = Names.emplace(Request.NameId, Request.Entry);
            if(!UniqueName && NameIt->second != Request.Entry)
            {
                AddFailure(FailureClass::NameCollision, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, Request.NameId, Request.Entry, NameIt->second);
                Valid = false;
            }
            if(Valid)
                Plan.PlannedFunctions.push_back(
                    {Request.PlanId, Request.Entry, Request.EntryPartitionIndex, Request.NameId,
                     Request.ExistingSymbolId, Request.CreateName, Request.OwnerId,
                     Request.EntryBlockSize, Request.EntryInstructionSize});
        }

        std::map<StableId, StableId> SymbolPlanIds;
        std::map<StableId, std::pair<uint64_t, StableId>> SymbolNames;
        std::map<StableId, std::pair<uint64_t, bool>> SymbolIdentities;
        for(const auto &Request : Requests.Symbols)
        {
            bool Valid = true;
            auto [PlanIdIt, UniquePlanId] = SymbolPlanIds.emplace(Request.PlanId, Request.PlanId);
            if(!UniquePlanId)
            {
                AddFailure(FailureClass::NameCollision, 0, Request.PlanId, PlanIdIt->second,
                           Request.EffectiveAddress, Request.EffectiveAddress);
                Valid = false;
            }

            const PartitionDescriptor *Partition = nullptr;
            if(!Request.DestinationResolved
               || Request.DestinationPartitionIndex >= Plan.Partitions.size())
            {
                AddFailure(Request.AtEnd ? FailureClass::AtEndDestinationMissing
                                         : FailureClass::InvalidPlanPartition,
                           0, Request.PlanId, Request.DestinationPartitionIndex,
                           Request.EffectiveAddress, Request.EffectiveAddress);
                Valid = false;
            }
            else
            {
                Partition = &Plan.Partitions[Request.DestinationPartitionIndex];
                const uint64_t Destination = Request.AtEnd ? Partition->End : Partition->Begin;
                if(Destination != Request.EffectiveAddress)
                {
                    AddFailure(Request.AtEnd ? FailureClass::AtEndDestinationMissing
                                             : FailureClass::InvalidPlanPartition,
                               Partition->IntervalId, Request.PlanId,
                               Request.DestinationPartitionIndex, Request.EffectiveAddress,
                               Destination);
                    Valid = false;
                }
            }
            if(Request.HasFallback && Request.FallbackEffectiveAddress != Request.EffectiveAddress)
            {
                AddFailure(FailureClass::FallbackMismatch, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, Request.SymbolId, Request.EffectiveAddress,
                           Request.FallbackEffectiveAddress);
                Valid = false;
            }

            auto [NameIt, UniqueName] = SymbolNames.emplace(
                Request.NameId, std::make_pair(Request.EffectiveAddress, Request.SymbolId));
            if(!UniqueName
               && (NameIt->second.first != Request.EffectiveAddress
                   || NameIt->second.second != Request.SymbolId))
            {
                AddFailure(FailureClass::NameCollision, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, Request.NameId, Request.EffectiveAddress,
                           NameIt->second.first);
                Valid = false;
            }
            auto [SymbolIt, UniqueSymbol] = SymbolIdentities.emplace(
                Request.SymbolId, std::make_pair(Request.EffectiveAddress, Request.AtEnd));
            if(!UniqueSymbol
               && SymbolIt->second != std::make_pair(Request.EffectiveAddress, Request.AtEnd))
            {
                AddFailure(FailureClass::NameCollision, Partition ? Partition->IntervalId : 0,
                           Request.PlanId, Request.SymbolId, Request.EffectiveAddress,
                           SymbolIt->second.first);
                Valid = false;
            }
            if(Valid)
                Plan.PlannedSymbols.push_back({Request.PlanId, Request.SymbolId, Request.NameId,
                                               Request.EffectiveAddress, Request.AtEnd,
                                               Request.DestinationPartitionIndex, Request.Create});
        }

        std::map<StableId, size_t> ValidSymbols;
        for(size_t Index = 0; Index < Plan.PlannedSymbols.size(); ++Index)
            ValidSymbols.emplace(Plan.PlannedSymbols[Index].PlanId, Index);

        using DestinationKey = std::tuple<StableId, uint64_t, uint64_t>;
        std::map<StableId, StableId> ExpressionPlanIds;
        std::map<DestinationKey, StableId> ExpressionDestinations;
        for(const auto &Request : Requests.Expressions)
        {
            bool Valid = true;
            auto [PlanIdIt, UniquePlanId] =
                ExpressionPlanIds.emplace(Request.PlanId, Request.PlanId);
            if(!UniquePlanId)
            {
                AddFailure(FailureClass::DuplicateExpressionDestination, Request.IntervalId,
                           Request.PlanId, PlanIdIt->second, Request.DestinationOffset,
                           CheckedEnd(Request.DestinationOffset, Request.Width));
                Valid = false;
            }

            const bool Overflow =
                Request.Width > std::numeric_limits<uint64_t>::max() - Request.SourceOffset
                || Request.Width > std::numeric_limits<uint64_t>::max() - Request.DestinationOffset;
            if(Request.Width == 0 || !Request.ValidBytes || Overflow)
            {
                AddFailure(FailureClass::InvalidExpressionBytes, Request.IntervalId, Request.PlanId,
                           0, Request.SourceOffset,
                           CheckedEnd(Request.SourceOffset, Request.Width));
                Valid = false;
            }
            if(Request.EmbeddedConflict)
            {
                AddFailure(FailureClass::EmbeddedConflict, Request.IntervalId, Request.PlanId, 0,
                           Request.SourceOffset, CheckedEnd(Request.SourceOffset, Request.Width));
                Valid = false;
            }
            if(Request.RequiresImageBase && !Request.HasImageBase)
            {
                AddFailure(FailureClass::MissingImageBase, Request.IntervalId, Request.PlanId, 0,
                           Request.SourceOffset, CheckedEnd(Request.SourceOffset, Request.Width));
                Valid = false;
            }

            switch(Request.Operation)
            {
                case ExpressionOperation::Remove:
                    if(Request.SourceOffset != Request.DestinationOffset)
                    {
                        AddFailure(FailureClass::InvalidPlanPartition, Request.IntervalId,
                                   Request.PlanId, 0, Request.SourceOffset,
                                   Request.DestinationOffset);
                        Valid = false;
                    }
                    break;
                case ExpressionOperation::RewriteSymAddrConst:
                case ExpressionOperation::RewriteSymAddrAddr:
                case ExpressionOperation::RecoverRva:
                    if(ValidSymbols.find(Request.SymbolPlanId) == ValidSymbols.end())
                    {
                        AddFailure(FailureClass::InvalidPlanPartition, Request.IntervalId,
                                   Request.PlanId, Request.SymbolPlanId, Request.DestinationOffset,
                                   CheckedEnd(Request.DestinationOffset, Request.Width));
                        Valid = false;
                    }
                    break;
                default:
                    AddFailure(FailureClass::InvalidExpressionBytes, Request.IntervalId,
                               Request.PlanId, 0, Request.SourceOffset,
                               CheckedEnd(Request.SourceOffset, Request.Width));
                    Valid = false;
                    break;
            }

            if(Request.SourceOffset != Request.DestinationOffset && !Request.DestinationFree)
            {
                AddFailure(FailureClass::DuplicateExpressionDestination, Request.IntervalId,
                           Request.PlanId, 0, Request.DestinationOffset,
                           CheckedEnd(Request.DestinationOffset, Request.Width));
                Valid = false;
            }
            const DestinationKey Destination{Request.IntervalId, Request.DestinationOffset,
                                             Request.Width};
            auto [DestinationIt, UniqueDestination] =
                ExpressionDestinations.emplace(Destination, Request.PlanId);
            if(!UniqueDestination && DestinationIt->second != Request.PlanId)
            {
                AddFailure(FailureClass::DuplicateExpressionDestination, Request.IntervalId,
                           Request.PlanId, DestinationIt->second, Request.DestinationOffset,
                           CheckedEnd(Request.DestinationOffset, Request.Width));
                Valid = false;
            }
            if(Valid)
                Plan.PlannedExpressions.push_back(
                    {Request.PlanId, Request.IntervalId, Request.Source, Request.Target,
                     Request.SourceOffset, Request.DestinationOffset, Request.Width,
                     Request.OldOffset, Request.NewOffset, Request.SymbolPlanId,
                     Request.Operation});
        }

        std::map<StableId, StableId> MarkerPlanIds;
        std::map<DestinationKey, StableId> MarkerDestinations;
        for(const auto &Request : Requests.Markers)
        {
            bool Valid = true;
            auto [PlanIdIt, UniquePlanId] = MarkerPlanIds.emplace(Request.PlanId, Request.PlanId);
            if(!UniquePlanId)
            {
                AddFailure(FailureClass::MarkerDestinationConflict, Request.IntervalId,
                           Request.PlanId, PlanIdIt->second, Request.DestinationOffset,
                           CheckedEnd(Request.DestinationOffset, Request.Width));
                Valid = false;
            }
            const bool Overflow =
                Request.Width > std::numeric_limits<uint64_t>::max() - Request.SourceOffset
                || Request.Width > std::numeric_limits<uint64_t>::max() - Request.DestinationOffset;
            if(Request.Width == 0 || Overflow)
            {
                AddFailure(FailureClass::InvalidExpressionBytes, Request.IntervalId, Request.PlanId,
                           0, Request.SourceOffset,
                           CheckedEnd(Request.SourceOffset, Request.Width));
                Valid = false;
            }
            if(Request.SourceOffset != Request.DestinationOffset && !Request.DestinationFree
               && !Request.RemoveDestination)
            {
                AddFailure(FailureClass::MarkerDestinationConflict, Request.IntervalId,
                           Request.PlanId, 0, Request.DestinationOffset,
                           CheckedEnd(Request.DestinationOffset, Request.Width));
                Valid = false;
            }
            const DestinationKey Destination{Request.IntervalId, Request.DestinationOffset,
                                             Request.Width};
            auto [DestinationIt, UniqueDestination] =
                MarkerDestinations.emplace(Destination, Request.PlanId);
            if(!UniqueDestination && DestinationIt->second != Request.PlanId)
            {
                AddFailure(FailureClass::MarkerDestinationConflict, Request.IntervalId,
                           Request.PlanId, DestinationIt->second, Request.DestinationOffset,
                           CheckedEnd(Request.DestinationOffset, Request.Width));
                Valid = false;
            }
            if(Valid)
                Plan.PlannedMarkers.push_back({Request.PlanId, Request.IntervalId,
                                               Request.SourceOffset, Request.DestinationOffset,
                                               Request.Width, Request.RemoveSource,
                                               Request.RemoveDestination});
        }

        Plan.Finalization.PlannedFunctions = Plan.PlannedFunctions.size();
        Plan.Finalization.PlannedSymbols = Plan.PlannedSymbols.size();
        Plan.Finalization.PlannedExpressions = Plan.PlannedExpressions.size();
        Plan.Finalization.PlannedMarkers = Plan.PlannedMarkers.size();
        Plan.Finalization.Failures = Plan.Failures.size() - InitialFailureCount;
        Plan.Accepted = Plan.Failures.empty();
        return Plan;
    }

} // namespace ddisasm::exact_target

#endif // DDISASM_PASSES_EXACTTARGETPLANNER_H
