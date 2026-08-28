#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <type_traits>

#include "../src/passes/ExactTargetPlanner.h"

namespace
{
    using namespace ddisasm::exact_target;

    size_t Checks = 0;

    void check(bool Condition, const std::string &Message)
    {
        ++Checks;
        if(!Condition)
            throw std::runtime_error(Message);
    }

    PartitionDescriptor partition(StableId IntervalId, uint64_t Begin, uint64_t End, BlockKind Kind)
    {
        PartitionDescriptor Result{};
        Result.Action = PartitionAction::Create;
        Result.IntervalId = IntervalId;
        Result.Begin = Begin;
        Result.End = End;
        Result.Kind = Kind;
        Result.OriginalBlockBegin = Begin;
        return Result;
    }

    bool hasFailure(const ExactTargetPlan &Plan, FailureClass Class)
    {
        return std::any_of(Plan.Failures.begin(), Plan.Failures.end(),
                           [Class](const Failure &Item) { return Item.Class == Class; });
    }

    ExactTargetPlan basePlan()
    {
        ExactTargetPlan Plan;
        Plan.Accepted = true;
        Plan.Partitions.push_back(partition(1, 0x1000, 0x1020, BlockKind::Code));
        Plan.Partitions.push_back(partition(1, 0x2000, 0x2010, BlockKind::Data));
        Plan.Partitions.push_back(partition(1, 0x3000, 0x3000, BlockKind::Data));
        return Plan;
    }

    void validCompletePlan()
    {
        FinalizationRequests Requests;
        Requests.Functions.push_back(
            {10, 0x1000, 0, 100, 1000, true, true, true, true, true, true, 0x1000, 0x10, 5});
        Requests.Symbols.push_back({20, 200, 300, 0x1000, false, 0, true, false, 0, true});
        Requests.Symbols.push_back({21, 201, 301, 0x2010, true, 1, true, true, 0x2010, true});
        Requests.Expressions.push_back({30, 1, 0x4000, 0x1000, 0x4004, 0x4004, 4, 8, 0, 20,
                                        ExpressionOperation::RewriteSymAddrConst, false, true,
                                        false, false, false});
        Requests.Expressions.push_back({31, 1, 0x4010, 0x2010, 0x4014, 0x4020, 4, 0, 0, 21,
                                        ExpressionOperation::RecoverRva, true, true, true, true,
                                        false});
        Requests.Expressions.push_back({32, 1, 0, 0, 0x4030, 0x4030, 4, 0, 0, 0,
                                        ExpressionOperation::Remove, false, true, false, false,
                                        false});
        Requests.Markers.push_back({40, 1, 0x4004, 0x4004, 4, false, true, false});
        Requests.Markers.push_back({41, 1, 0x4014, 0x4020, 4, true, true, true});

        const ExactTargetPlan Plan = finalizeExactTargetPlan(basePlan(), Requests);
        check(Plan.Accepted, "valid finalization was rejected");
        check(Plan.Failures.empty(), "valid finalization has failures");
        check(Plan.PlannedFunctions.size() == 1, "valid function count");
        check(Plan.PlannedSymbols.size() == 2, "valid symbol count");
        check(Plan.PlannedExpressions.size() == 3, "valid expression count");
        check(Plan.PlannedMarkers.size() == 2, "valid marker count");
        check(Plan.Finalization.InputFunctions == 1 && Plan.Finalization.InputSymbols == 2
                  && Plan.Finalization.InputExpressions == 3 && Plan.Finalization.InputMarkers == 2,
              "input counters");
        check(Plan.Finalization.PlannedFunctions == 1 && Plan.Finalization.PlannedSymbols == 2
                  && Plan.Finalization.PlannedExpressions == 3
                  && Plan.Finalization.PlannedMarkers == 2 && Plan.Finalization.Failures == 0,
              "planned counters");
        check(Plan.PlannedFunctions.front().EntryInstructionSize == 5
                  && Plan.PlannedFunctions.front().EntryBlockSize == 0x10,
              "function evidence sizes preserved");
        check(Plan.PlannedSymbols.back().AtEnd
                  && Plan.PlannedSymbols.back().EffectiveAddress == 0x2010,
              "AtEnd symbol preserved");
        check(Plan.PlannedExpressions[1].SourceOffset == 0x4014
                  && Plan.PlannedExpressions[1].DestinationOffset == 0x4020
                  && Plan.PlannedExpressions[1].Operation == ExpressionOperation::RecoverRva,
              "expression move semantics preserved");
        check(
            Plan.PlannedMarkers.back().RemoveSource && Plan.PlannedMarkers.back().RemoveDestination,
            "marker removal flags preserved");
    }

    void aggregateEveryFailureClass()
    {
        ExactTargetPlan Geometry;
        Geometry.Accepted = true;
        Geometry.Partitions.push_back(partition(7, 0x1000, 0x1010, BlockKind::Code));
        Geometry.Partitions.push_back(partition(7, 0x1000, 0x1000, BlockKind::Code));
        Geometry.Partitions.push_back(partition(7, 0x2000, 0x2010, BlockKind::Data));

        FinalizationRequests Requests;
        Requests.Functions.push_back(
            {100, 0x1000, 0, 500, 0, true, false, false, false, false, false, 0x2000, 1, 2});
        Requests.Functions.push_back(
            {101, 0x9000, 99, 501, 0, true, true, true, true, true, true, 0x9000, 1, 1});

        Requests.Symbols.push_back({200, 2000, 600, 0x200f, true, 2, true, false, 0, true});
        Requests.Symbols.push_back({201, 2001, 601, 0x1000, false, 0, true, true, 0x1001, false});
        Requests.Symbols.push_back({202, 2002, 601, 0x2000, false, 2, true, false, 0, true});
        Requests.Symbols.push_back({210, 2010, 610, 0x1000, false, 0, true, false, 0, false});

        Requests.Expressions.push_back({300, 7, 0, 0, 0x5000, 0x5010, 0, 0, 0, 999,
                                        ExpressionOperation::RecoverRva, false, false, true, false,
                                        true});
        Requests.Expressions.push_back({301, 7, 0, 0x1000, 0x6000, 0x6000, 4, 0, 0, 210,
                                        ExpressionOperation::RewriteSymAddrConst, false, true,
                                        false, false, false});
        Requests.Expressions.push_back({302, 7, 0, 0x1000, 0x6010, 0x6000, 4, 0, 0, 210,
                                        ExpressionOperation::RewriteSymAddrAddr, true, true, false,
                                        false, false});
        Requests.Expressions.push_back({303, 7, 0, 0, 0x6020, 0x6030, 4, 0, 0, 0,
                                        ExpressionOperation::Remove, true, true, false, false,
                                        false});

        Requests.Markers.push_back({400, 7, 0x7000, 0x7010, 4, false, false, false});
        Requests.Markers.push_back({401, 7, 0x7020, 0x7010, 4, true, true, false});
        Requests.Markers.push_back({402, 7, 0x7030, 0x7030, 0, false, false, false});

        const ExactTargetPlan Plan = finalizeExactTargetPlan(std::move(Geometry), Requests);
        check(!Plan.Accepted, "invalid aggregate was accepted");
        check(Plan.Finalization.Failures >= 16, "failures stopped at first request");
        check(hasFailure(Plan, FailureClass::ZeroPositiveAmbiguity),
              "zero/positive ambiguity missing");
        check(hasFailure(Plan, FailureClass::MissingOwner), "missing owner failure missing");
        check(hasFailure(Plan, FailureClass::ConflictingOwner),
              "conflicting owner failure missing");
        check(hasFailure(Plan, FailureClass::AtEndDestinationMissing),
              "AtEnd destination failure missing");
        check(hasFailure(Plan, FailureClass::FallbackMismatch), "fallback mismatch missing");
        check(hasFailure(Plan, FailureClass::NameCollision), "name collision missing");
        check(hasFailure(Plan, FailureClass::InvalidPlanPartition), "invalid partition missing");
        check(hasFailure(Plan, FailureClass::DuplicateExpressionDestination),
              "duplicate expression destination missing");
        check(hasFailure(Plan, FailureClass::InvalidExpressionBytes), "invalid bytes missing");
        check(hasFailure(Plan, FailureClass::MissingImageBase), "missing ImageBase missing");
        check(hasFailure(Plan, FailureClass::EmbeddedConflict), "embedded conflict missing");
        check(hasFailure(Plan, FailureClass::MarkerDestinationConflict),
              "marker destination conflict missing");
        check(Plan.PlannedFunctions.empty(), "invalid function escaped validation");
        check(Plan.PlannedSymbols.size() == 1, "only structurally valid symbol should be planned");
        check(Plan.PlannedExpressions.size() == 1, "only first valid expression should be planned");
        check(Plan.PlannedMarkers.empty(), "invalid markers escaped validation");
    }

    void preserveGeometryFailure()
    {
        ExactTargetPlan Geometry = basePlan();
        Geometry.Failures.push_back({FailureClass::InvalidInterval, 99, 1, 0, 10, 9});
        Geometry.Accepted = false;
        const ExactTargetPlan Plan = finalizeExactTargetPlan(std::move(Geometry), {});
        check(!Plan.Accepted, "geometry failure was forgotten");
        check(Plan.Failures.size() == 1
                  && Plan.Failures.front().Class == FailureClass::InvalidInterval,
              "geometry failure was changed");
        check(Plan.Finalization.Failures == 0, "geometry failure counted as finalization failure");
    }

} // namespace

int main()
{
    static_assert(std::is_trivially_copyable_v<FunctionEntryRequest>);
    static_assert(std::is_trivially_copyable_v<PlannedFunctionEntry>);
    static_assert(std::is_trivially_copyable_v<SymbolPlanRequest>);
    static_assert(std::is_trivially_copyable_v<PlannedSymbol>);
    static_assert(std::is_trivially_copyable_v<ExpressionPlanRequest>);
    static_assert(std::is_trivially_copyable_v<PlannedExpression>);
    static_assert(std::is_trivially_copyable_v<MarkerPlanRequest>);
    static_assert(std::is_trivially_copyable_v<PlannedMarker>);

    try
    {
        validCompletePlan();
        aggregateEveryFailureClass();
        preserveGeometryFailure();
        std::cout << "exact-target finalize selftest: PASS checks=" << Checks << '\n';
        return 0;
    }
    catch(const std::exception &Error)
    {
        std::cerr << "exact-target finalize selftest: FAIL after checks=" << Checks << ": "
                  << Error.what() << '\n';
        return 1;
    }
}
