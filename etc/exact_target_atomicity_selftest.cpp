#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "../src/passes/ExactTargetAtomicPlan.h"

namespace
{
    using namespace ddisasm::exact_target::atomic;

    size_t Checks = 0;

    void check(bool Condition, const std::string &Message)
    {
        ++Checks;
        if(!Condition)
            throw std::runtime_error(Message);
    }

    struct ShadowState
    {
        uint64_t Epoch{0};
        std::vector<uint64_t> Applied;

        friend void swap(ShadowState &Left, ShadowState &Right) noexcept
        {
            using std::swap;
            swap(Left.Epoch, Right.Epoch);
            swap(Left.Applied, Right.Applied);
        }
    };

    uint64_t fingerprint(const ShadowState &State)
    {
        uint64_t Hash = 1469598103934665603ULL ^ State.Epoch;
        for(uint64_t Value : State.Applied)
            Hash = (Hash ^ Value) * 1099511628211ULL;
        return Hash;
    }

    ImmutableMutationPlan validPlan(const ShadowState &State)
    {
        ImmutableMutationPlan Plan;
        Plan.SnapshotFingerprint = fingerprint(State);
        Plan.Diagnostic = {700, true};
        Plan.Geometry = {{1, 10, 1010, 5010, 0x1000, 0x1010, 1, false, false},
                         {1, 11, 1011, 5011, 0x1010, 0x1020, 1, false, false},
                         {1, 12, 1012, 5012, 0x1020, 0x1020, 0, true, false}};
        Plan.Symbols = {{20, 2020, 3020, 1010, 0x1000, false, true, false, 0},
                        {21, 2021, 3021, 1011, 0x1020, true, true, true, 0x1020}};
        Plan.Expressions = {{1, 30, 1030, 0x2000, 0x3000, 4, 0, 4, 2020, true, true, false},
                            {1, 31, 1031, 0x2004, 0x3010, 8, 0, 4, 2021, false, false, false},
                            {1, 32, 1032, 0x2008, 0x3020, 0, 0, 4, 2020, true, true, false},
                            {1, 33, 1033, 0x200c, 0x3030, 0, 0, 4, 2021, false, false, false}};
        Plan.Markers = {{40, 1040, 0x2000, 4}};
        Plan.Functions = {{50, 1050, 0x1000, true, 0x1000},
                          {51, 1051, 0x1100, true, 0x1100},
                          {52, 1052, 0x1200, true, 0x1200}};
        return Plan;
    }

    template <typename Mutation>
    uint64_t encoded(const Mutation &Value)
    {
        return Value.ItemId;
    }

    void staticFailureAggregation()
    {
        ShadowState State{9, {1, 2, 3}};
        const uint64_t Before = fingerprint(State);
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.Geometry.push_back({1, 13, 1013, 5013, 0x1020, 0x1030, 0, false, false});
        Plan.Symbols.push_back({22, 2022, 3020, 1013, 0x1050, false, true, false, 0});
        Plan.Symbols.push_back({23, 2023, 3023, 0, 0x1060, true, false, true, 0x1061});
        Plan.Expressions.push_back({1, 34, 1030, 0x2010, 0x3040, 1, 0, 4, 2022, true, false, true});
        Plan.Functions.push_back({53, 1053, 0x1300, false, 0});
        Plan.Functions.push_back({54, 1054, 0x1400, false, 0});

        size_t PrepareCalls = 0;
        auto Prepare = [&](ShadowState &, const auto &, size_t, AtomicFailure &)
        {
            ++PrepareCalls;
            return true;
        };
        size_t DiagnosticWrites = 0;
        const auto Result = executeAtomicPlan(
            State, Plan, fingerprint, [](const DiagnosticDescriptor &) { return false; },
            [&](const DiagnosticDescriptor &, const std::vector<AtomicFailure> &)
            {
                ++DiagnosticWrites;
                return true;
            },
            Prepare, Prepare, Prepare, Prepare, Prepare);
        check(!Result.Committed, "invalid plan committed");
        check(fingerprint(State) == Before, "static failure changed state");
        check(PrepareCalls == 0, "preparation started before static preflight");
        check(DiagnosticWrites == 0 && Result.Counts.DiagnosticsWritten == 0,
              "unwritable diagnostic was written");
        std::map<FailureClass, size_t> Counts;
        for(const auto &Failure : Result.Failures)
            ++Counts[Failure.Class];
        check(Counts[FailureClass::MissingOwner] == 2, "multiple missing owners not aggregated");
        check(Counts[FailureClass::FallbackMismatch] == 1, "fallback mismatch missing");
        check(Counts[FailureClass::ZeroPositiveAmbiguity] == 1, "zero/positive ambiguity missing");
        check(Counts[FailureClass::AtEndDestinationMissing] == 1,
              "AtEnd missing destination absent");
        check(Counts[FailureClass::DuplicateDestination] >= 1, "duplicate destination absent");
        check(Counts[FailureClass::SymbolCollision] == 1, "symbol collision absent");
        check(Counts[FailureClass::MissingImageBase] == 1, "missing ImageBase absent");
        check(Counts[FailureClass::EmbeddedConflict] == 1, "embedded conflict absent");
        check(Counts[FailureClass::UnwritableDiagnostic] == 1, "unwritable diagnostic absent");
    }

    void faultAtEveryOperation()
    {
        ShadowState Initial{3, {7, 8}};
        const ImmutableMutationPlan Plan = validPlan(Initial);
        const size_t Total = Plan.Geometry.size() + Plan.Symbols.size() + Plan.Expressions.size()
                             + Plan.Markers.size() + Plan.Functions.size();
        for(size_t Fault = 1; Fault <= Total; ++Fault)
        {
            ShadowState State = Initial;
            const uint64_t Before = fingerprint(State);
            size_t Writes = 0;
            auto Prepare =
                [&](ShadowState &Staged, const auto &Mutation, size_t Index, AtomicFailure &)
            {
                if(Index == Fault)
                    return false;
                Staged.Applied.push_back(encoded(Mutation));
                ++Staged.Epoch;
                return true;
            };
            const auto Result = executeAtomicPlan(
                State, Plan, fingerprint, [](const DiagnosticDescriptor &) { return true; },
                [&](const DiagnosticDescriptor &, const std::vector<AtomicFailure> &)
                {
                    ++Writes;
                    return true;
                },
                Prepare, Prepare, Prepare, Prepare, Prepare);
            check(!Result.Committed, "fault-injected plan committed");
            check(fingerprint(State) == Before, "N-th preparation failure changed state");
            check(Result.Failures.size() == 1, "N-th fault failure count");
            check(Writes == 1 && Result.Counts.DiagnosticsWritten == 1,
                  "N-th fault diagnostic count");
        }
    }

    void diagnosticFailureAfterPreparation()
    {
        ShadowState State{4, {10}};
        const uint64_t Before = fingerprint(State);
        const ImmutableMutationPlan Plan = validPlan(State);
        size_t Prepared = 0;
        auto Prepare = [&](ShadowState &Staged, const auto &Mutation, size_t, AtomicFailure &)
        {
            Staged.Applied.push_back(encoded(Mutation));
            ++Prepared;
            return true;
        };
        const auto Result = executeAtomicPlan(
            State, Plan, fingerprint, [](const DiagnosticDescriptor &) { return true; },
            [](const DiagnosticDescriptor &, const std::vector<AtomicFailure> &) { return false; },
            Prepare, Prepare, Prepare, Prepare, Prepare);
        check(Prepared == 13, "not all operations prepared");
        check(!Result.Committed, "diagnostic-write failure committed");
        check(fingerprint(State) == Before, "diagnostic-write failure changed state");
        check(Result.Failures.size() == 1
                  && Result.Failures[0].Class == FailureClass::DiagnosticWriteFailure,
              "diagnostic-write failure class");
    }

    void successfulPublishAndStaleSnapshot()
    {
        ShadowState State{5, {1}};
        ImmutableMutationPlan Plan = validPlan(State);
        size_t Writes = 0;
        auto Prepare = [](ShadowState &Staged, const auto &Mutation, size_t, AtomicFailure &)
        {
            Staged.Applied.push_back(encoded(Mutation));
            ++Staged.Epoch;
            return true;
        };
        auto Result = executeAtomicPlan(
            State, Plan, fingerprint, [](const DiagnosticDescriptor &) { return true; },
            [&](const DiagnosticDescriptor &, const std::vector<AtomicFailure> &)
            {
                ++Writes;
                return true;
            },
            Prepare, Prepare, Prepare, Prepare, Prepare);
        check(Result.Committed && Result.Counts.Committed, "valid plan not committed");
        check(Result.Counts.PreparedOps == 13 && State.Applied.size() == 14,
              "successful prepared/published operation count");
        check(Writes == 1 && Result.Counts.DiagnosticsWritten == 1, "success diagnostic count");

        Plan.SnapshotFingerprint ^= 1;
        const uint64_t Before = fingerprint(State);
        size_t PrepareCalls = 0;
        auto NoPrepare = [&](ShadowState &, const auto &, size_t, AtomicFailure &)
        {
            ++PrepareCalls;
            return true;
        };
        Result = executeAtomicPlan(
            State, Plan, fingerprint, [](const DiagnosticDescriptor &) { return true; },
            [](const DiagnosticDescriptor &, const std::vector<AtomicFailure> &) { return true; },
            NoPrepare, NoPrepare, NoPrepare, NoPrepare, NoPrepare);
        check(!Result.Committed && PrepareCalls == 0, "stale snapshot entered preparation");
        check(fingerprint(State) == Before, "stale snapshot changed state");
    }

} // namespace

int main()
{
    static_assert(std::is_trivial_v<AtomicFailure> && std::is_standard_layout_v<AtomicFailure>);
    static_assert(std::is_trivial_v<GeometryMutation>
                  && std::is_standard_layout_v<GeometryMutation>);
    static_assert(std::is_trivial_v<ExpressionMutation>
                  && std::is_standard_layout_v<ExpressionMutation>);
    try
    {
        staticFailureAggregation();
        faultAtEveryOperation();
        diagnosticFailureAfterPreparation();
        successfulPublishAndStaleSnapshot();
        std::cout << "exact-target-atomicity-selftest: PASS checks=" << Checks
                  << " static_classes=9 fault_indices=13 committed_ops=13\n";
        return 0;
    }
    catch(const std::exception &Error)
    {
        std::cerr << "exact-target-atomicity-selftest: FAIL checks=" << Checks
                  << " error=" << Error.what() << '\n';
        return 1;
    }
}
