#include <iostream>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>

#include "../src/passes/ExactTargetPlanner.h"

namespace
{
    using namespace ddisasm::exact_target;

    size_t Checks = 0;
    PlannerCounters Large{};

    void check(bool Condition, const std::string &Message)
    {
        ++Checks;
        if(!Condition)
            throw std::runtime_error(Message);
    }

    void largeLinearCarveSweep()
    {
        constexpr size_t Count = 10000;
        constexpr uint64_t Width = 16;
        std::vector<IntervalExtent> Intervals = {{1, 0, Count * Width}};
        std::vector<BlockSpan> Blocks;
        std::vector<AnchorRequest> Anchors;
        std::vector<CarveRequest> Carves;
        std::vector<SymbolDescriptor> Symbols;
        Blocks.reserve(Count);
        Anchors.reserve(Count);
        Carves.reserve(Count);
        Symbols.reserve(Count);
        for(size_t I = 0; I < Count; ++I)
        {
            const uint64_t Begin = I * Width;
            Blocks.push_back({1, I + 1, Begin, Begin + Width, BlockKind::Data, 0, true, 7, true,
                              Width, false, 0});
            Anchors.push_back(
                {1, 100000 + I, Begin + 4, BlockKind::Code, true, true, true,
                 90000 + I, true, 3, false});
            Carves.push_back({1, 300000 + I, Begin + 4, Begin + 12, BlockKind::Data, true});
            Symbols.push_back({200000 + I, 1, I + 1, Begin + 4, BlockKind::Code, false});
        }
        const ExactTargetPlan Plan = planExactTargets(Intervals, Blocks, Anchors, Carves, Symbols);
        Large = Plan.Counters;
        check(Plan.Accepted, "large point plan rejected");
        check(Plan.Counters.BlockVisits == Count, "block visit count");
        check(Plan.Counters.AnchorVisits == Count, "anchor visit count");
        check(Plan.Counters.CarveVisits == Count, "carve visit count");
        check(Plan.Counters.Intersections == Count, "carve intersection count");
        check(Plan.Counters.OverlapChecks <= 3 * (Count + Count + Count),
              "carve sweep is not output-linear");
        check(Plan.Partitions.size() == 3 * Count, "left/code/right partition count");
        check(Plan.Removals.size() == Count, "data removal count");
        check(Plan.AnchorBindings.size() == Count, "anchor binding count");
        check(Plan.SymbolBindings.size() == Count, "symbol binding count");
        check(Plan.Counters.SymbolIndexLookups == Count, "symbol lookup is not indexed O(S)");
        check(Plan.Counters.AnchorPartitionLookups == Count,
              "anchor partition lookup is not indexed O(A)");
        check(Plan.Counters.AnchorCarveLookups == Count,
              "anchor carve lookup is not indexed O(A)");
        check(Plan.Counters.KeptBlocks == 0, "split block was kept");
        check(Plan.Counters.CreatedPartitions == 3 * Count, "created left/code/right count");
        size_t Code = 0, Left = 0, Right = 0;
        for(const auto &Partition : Plan.Partitions)
        {
            const uint64_t BlockBegin = (Partition.Begin / Width) * Width;
            if(Partition.Kind == BlockKind::Code)
            {
                ++Code;
                check(Partition.Begin == BlockBegin + 4 && Partition.End == BlockBegin + 12,
                      "code extent was not supplied by carve");
                check(Partition.OriginalBlockBegin == BlockBegin,
                      "code plan lost original data block begin");
            }
            else if(Partition.Begin == BlockBegin)
            {
                ++Left;
                check(Partition.End == BlockBegin + 4, "left data fragment extent");
                check(Partition.HasAlignment, "left alignment transfer");
            }
            else
            {
                ++Right;
                check(Partition.Begin == BlockBegin + 12 && Partition.End == BlockBegin + Width,
                      "right data fragment extent");
                check(!Partition.HasAlignment, "right fragment inherited start alignment");
            }
        }
        check(Code == Count && Left == Count && Right == Count, "large partition class totals");
        for(const auto &Binding : Plan.SymbolBindings)
        {
            const auto &Partition = Plan.Partitions.at(Binding.PartitionIndex);
            check(Partition.Begin == Binding.EffectiveAddress && !Binding.AtEnd,
                  "non-AtEnd binding is not at partition begin");
        }
    }

    void alternateViewsCarveAndZeroAnchor()
    {
        const std::vector<IntervalExtent> Intervals = {{7, 0, 64}};
        const std::vector<BlockSpan> Blocks = {
            {7, 1, 0, 32, BlockKind::Code, 5, false, 0, false, 0, true, 70},
            {7, 2, 0, 32, BlockKind::Data, 0, true, 22, true, 16, false, 0}};
        // Deliberately out of order. Code is cut only at points 8/16/24. The
        // instruction-sized [8,12) carve removes Data only and must not cut Code
        // at 12. Address 40 has no block and therefore becomes a zero Data anchor.
        const std::vector<AnchorRequest> Anchors = {
            {7, 103, 24, BlockKind::Code, true, true, true, 70, true, 5, false},
            {7, 101, 8, BlockKind::Code, true, true, true, 70, true, 5, false},
            {7, 104, 40, BlockKind::Data, false, false, false, 0, false, 0, false},
            {7, 102, 16, BlockKind::Code, true, true, true, 70, true, 5, false}};
        const std::vector<CarveRequest> Carves = {{7, 201, 8, 12, BlockKind::Data, true}};
        const std::vector<SymbolDescriptor> Symbols = {{301, 7, 1, 8, BlockKind::Code, false},
                                                       {302, 7, 1, 32, BlockKind::Code, true}};
        const ExactTargetPlan Plan = planExactTargets(Intervals, Blocks, Anchors, Carves, Symbols);
        check(Plan.Accepted, "alternate-view plan rejected");
        check(Plan.Removals.size() == 1 && Plan.Removals[0].SourceBlockId == 2
                  && Plan.Removals[0].RemovedKind == BlockKind::Data,
              "carve did not remove Data view only");
        bool CodeAt12 = false, DataAt12 = false, Zero40 = false;
        size_t CodePieces = 0;
        for(const auto &Partition : Plan.Partitions)
        {
            if(Partition.Kind == BlockKind::Code)
            {
                ++CodePieces;
                CodeAt12 |= Partition.Begin == 12 || Partition.End == 12;
            }
            if(Partition.Kind == BlockKind::Data)
                DataAt12 |= Partition.Begin == 12;
            Zero40 |= Partition.Kind == BlockKind::Data && Partition.Begin == 40
                      && Partition.End == 40 && Partition.AnchorId == 104;
        }
        check(CodePieces == 4, "out-of-order code point cuts");
        check(!CodeAt12, "data carve incorrectly cut alternate Code view");
        check(DataAt12, "data right fragment missing");
        check(Zero40, "uncovered zero-size Data anchor missing");
        check(Plan.AnchorBindings.size() == Anchors.size(), "anchor binding population");
        check(Plan.SymbolBindings.size() == Symbols.size(), "symbol/AtEnd bindings");
        const auto &DataRight =
            *std::find_if(Plan.Partitions.begin(), Plan.Partitions.end(),
                          [](const auto &P) { return P.Kind == BlockKind::Data && P.Begin == 12; });
        check(DataRight.HasEncoding && DataRight.EncodingId == 22,
              "data fragment encoding transfer");
        check(!DataRight.HasAlignment, "right data fragment inherited start alignment");
    }

    void failureLedger()
    {
        const std::vector<IntervalExtent> Intervals = {{1, 0, 64}};
        const std::vector<BlockSpan> Blocks = {
            {1, 1, 0, 16, BlockKind::Code, 1, false, 0, false, 0, true, 9},
            {1, 2, 0, 16, BlockKind::Code, 1, false, 0, false, 0, true, 9}};
        const std::vector<AnchorRequest> Anchors = {
            {1, 10, 0, BlockKind::Code, true, true, true, 9, true, 1, false}};
        const std::vector<CarveRequest> Carves = {{1, 20, 32, 40, BlockKind::Data, true}};
        const ExactTargetPlan Plan = planExactTargets(Intervals, Blocks, Anchors, Carves);
        check(!Plan.Accepted, "ambiguous/uncovered plan accepted");
        bool Ambiguous = false, Uncovered = false;
        for(const auto &Failure : Plan.Failures)
        {
            Ambiguous |= Failure.Class == FailureClass::AmbiguousAnchor;
            Uncovered |= Failure.Class == FailureClass::UncoveredCarve;
        }
        check(Ambiguous, "ambiguous anchor not reported");
        check(Uncovered, "uncovered carve not reported");
    }

    void adversarialOverlapIsOutputSensitive()
    {
        constexpr size_t Count = 64;
        std::vector<BlockSpan> Blocks;
        std::vector<AnchorRequest> Anchors;
        for(size_t I = 0; I < Count; ++I)
        {
            Blocks.push_back({1, I + 1, 0, 512, BlockKind::Code, 1, false, 0, false, 0, true, 9});
            Anchors.push_back({1, 1000 + I, I + 1, BlockKind::Code,
                               true, true, true, 9, true, 1, false});
        }
        const ExactTargetPlan Plan = planExactTargets({{1, 0, 512}}, Blocks, Anchors, {});
        const size_t Intersections = Count * Count;
        check(!Plan.Accepted, "overlapping views should make anchors ambiguous");
        check(Plan.Counters.BlockVisits == Count && Plan.Counters.AnchorVisits == Count,
              "adversarial outer visits");
        check(Plan.Counters.Intersections == Intersections, "adversarial intersection accounting");
        check(Plan.Counters.OverlapChecks <= Blocks.size() + Anchors.size() + 2 * Intersections,
              "adversarial sweep exceeded O(B+R+K)");
    }

    void forceZeroDoesNotDowngradeSemanticAnchor()
    {
        const std::vector<IntervalExtent> Intervals = {{1, 0, 32}};
        const std::vector<BlockSpan> Blocks = {
            {1, 1, 0, 32, BlockKind::Code, 1, false, 0,
             false, 0, true, 9}};
        const std::vector<AnchorRequest> Anchors = {
            {1, 10, 8, BlockKind::Code, true, true, true, 9,
             true, 1, false},
            {1, 11, 8, BlockKind::Code, false, false, false, 0,
             false, 0, true}};
        const ExactTargetPlan Plan =
            planExactTargets(Intervals, Blocks, Anchors, {});
        check(Plan.Accepted,
              "ForceZero fallback conflicted with semantic anchor");
        bool Positive = false, Zero = false;
        for(const auto &Partition : Plan.Partitions)
        {
            Positive |= Partition.Kind == BlockKind::Code
                     && Partition.Begin == 8 && Partition.End > 8
                     && Partition.AnchorId == 10;
            Zero |= Partition.Kind == BlockKind::Code
                 && Partition.Begin == 8 && Partition.End == 8
                 && Partition.AnchorId == 11;
        }
        check(Positive && Zero,
              "semantic positive and forced-zero fallback were not separated");
    }

    void inheritedOwnerConflictFailsClosed()
    {
        const ExactTargetPlan Plan = planExactTargets(
            {{1, 0, 16}},
            {{1, 1, 0, 16, BlockKind::Code, 1, false, 0,
              false, 0, true, 9}},
            {{1, 10, 0, BlockKind::Code, true, true, true, 10,
              true, 1, false}}, {});
        check(!Plan.Accepted, "inherited owner conflict was overwritten");
        check(std::any_of(
                  Plan.Failures.begin(), Plan.Failures.end(),
                  [](const Failure &Failure) {
                      return Failure.Class
                          == FailureClass::ConflictingAnchorOwner;
                  }),
              "inherited owner conflict missing from ledger");
        check(canMaterializeAnalyzerFunction(
                  true, 1, true, false, false),
              "paired self-owned analyzer function evidence rejected");
        check(!canMaterializeAnalyzerFunction(
                  true, 1, false, false, false),
              "single-sided owner evidence accepted for function synthesis");
    }

    void intervalResolutionSweepIsLinear()
    {
        constexpr size_t Count = 10000;
        std::vector<IntervalExtent> Intervals;
        std::vector<uint64_t> Targets;
        Intervals.reserve(Count);
        Targets.reserve(Count);
        for(size_t Index = 0; Index < Count; ++Index)
        {
            const uint64_t Begin = Index * 4;
            Intervals.push_back({Index + 1, Begin, Begin + 2});
            Targets.push_back(Begin + 1);
        }
        IntervalSweepCounters Counters;
        const auto Resolved = resolveUniqueIntervals(
            Intervals, Targets, Counters);
        check(Resolved.size() == Count,
              "unique interval sweep lost targets");
        check(Counters.IntervalEnters == Count,
              "interval sweep did not enter each interval once");
        check(Counters.IntervalExits <= Count,
              "interval sweep exited an interval more than once");
        check(Counters.TargetVisits == Count,
              "interval sweep did not visit each target once");
    }

    void fallbackPassCountersAreAggregated()
    {
        const std::vector<IntervalExtent> Intervals = {{1, 0, 16}};
        const std::vector<BlockSpan> Blocks = {
            {1, 1, 0, 16, BlockKind::Data, 0, false, 0,
             false, 0, false, 0}};
        const std::vector<CarveRequest> Carves = {
            {1, 20, 0, 16, BlockKind::Data, true}};
        ExactTargetPlan First = planExactTargets(
            Intervals, Blocks, {}, Carves,
            {{30, 1, 1, 8, BlockKind::Data, false}});
        check(!First.Accepted,
              "fully carved symbol unexpectedly survived first pass");
        ExactTargetPlan Second = planExactTargets(
            Intervals, Blocks,
            {{1, 40, 8, BlockKind::Data, false, false,
              false, 0, false, 0, true}},
            Carves, {});
        check(Second.Accepted, "ForceZero fallback pass rejected");
        PlannerCounters Total{};
        accumulatePlannerCounters(Total, First.Counters);
        accumulatePlannerCounters(Total, Second.Counters);
        check(Total.BlockVisits == 2 * Blocks.size(),
              "fallback planner pass hid block visits");
        check(Total.CarveVisits == 2 * Carves.size(),
              "fallback planner pass hid carve visits");
    }

    void adjacentCarvesPreserveEachPositiveAnchor()
    {
        check(!hasStrictlyOverlappingCarves(
                  {{1, 20, 0, 1, BlockKind::Data, false},
                   {1, 21, 1, 6, BlockKind::Data, false}}),
              "adjacent exact instructions were classified as overlap");
        check(hasStrictlyOverlappingCarves(
                  {{1, 20, 0, 2, BlockKind::Data, false},
                   {1, 21, 1, 6, BlockKind::Data, false}}),
              "true overlapping exact instructions were not rejected");
        const ExactTargetPlan Plan = planExactTargets(
            {{1, 0, 6}},
            {{1, 1, 0, 6, BlockKind::Data, 0, false, 0,
              false, 0, false, 0}},
            {{1, 10, 0, BlockKind::Code, true, true, true, 100,
              true, 1, false},
             {1, 11, 1, BlockKind::Code, true, true, true, 100,
              true, 1, false}},
            {{1, 20, 0, 1, BlockKind::Data, false},
             {1, 21, 1, 6, BlockKind::Data, false}},
            {});
        check(Plan.Accepted,
              "adjacent exact-instruction carves lost a positive anchor");
        bool First = false, Second = false;
        for(const auto &Partition : Plan.Partitions)
        {
            First |= Partition.Kind == BlockKind::Code
                  && Partition.Begin == 0 && Partition.End == 1
                  && Partition.AnchorId == 10;
            Second |= Partition.Kind == BlockKind::Code
                   && Partition.Begin == 1 && Partition.End == 6
                   && Partition.AnchorId == 11;
        }
        check(First && Second,
              "adjacent code anchors did not retain separate extents");
    }

} // namespace

int main()
{
    static_assert(std::is_trivial_v<BlockSpan> && std::is_standard_layout_v<BlockSpan>);
    static_assert(std::is_trivial_v<AnchorRequest> && std::is_standard_layout_v<AnchorRequest>);
    static_assert(std::is_trivial_v<CarveRequest> && std::is_standard_layout_v<CarveRequest>);
    static_assert(std::is_trivial_v<PartitionDescriptor>
                  && std::is_standard_layout_v<PartitionDescriptor>);
    try
    {
        largeLinearCarveSweep();
        alternateViewsCarveAndZeroAnchor();
        failureLedger();
        adversarialOverlapIsOutputSensitive();
        forceZeroDoesNotDowngradeSemanticAnchor();
        inheritedOwnerConflictFailsClosed();
        intervalResolutionSweepIsLinear();
        fallbackPassCountersAreAggregated();
        adjacentCarvesPreserveEachPositiveAnchor();
        std::cout << "exact-target-planner-selftest: PASS checks=" << Checks
                  << " blocks=10000 anchors=10000 block_visits=" << Large.BlockVisits
                  << " anchor_visits=" << Large.AnchorVisits
                  << " carve_visits=" << Large.CarveVisits
                  << " overlap_checks=" << Large.OverlapChecks
                  << " intersections=" << Large.Intersections << " partitions=" << Large.Partitions
                  << " anchor_partition_lookups=" << Large.AnchorPartitionLookups
                  << " anchor_carve_lookups=" << Large.AnchorCarveLookups
                  << " symbol_index_lookups=" << Large.SymbolIndexLookups << '\n';
        return 0;
    }
    catch(const std::exception &Error)
    {
        std::cerr << "exact-target-planner-selftest: FAIL checks=" << Checks
                  << " error=" << Error.what() << '\n';
        return 1;
    }
}
