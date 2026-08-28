//===- ExactTargetAtomicPlan.h ---------------------------------*- C++ -*-===//

#ifndef DDISASM_PASSES_EXACTTARGETATOMICPLAN_H
#define DDISASM_PASSES_EXACTTARGETATOMICPLAN_H

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <set>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace ddisasm::exact_target::atomic
{

    using StableId = uint64_t;

    enum class Stage : uint8_t
    {
        Snapshot,
        Diagnostic,
        Geometry,
        Symbol,
        Expression,
        Marker,
        Function,
        Commit,
    };

    enum class FailureClass : uint8_t
    {
        None,
        StaleSnapshot,
        MissingOwner,
        FallbackMismatch,
        ZeroPositiveAmbiguity,
        AtEndDestinationMissing,
        DuplicateDestination,
        SymbolCollision,
        MissingImageBase,
        EmbeddedConflict,
        UnwritableDiagnostic,
        DiagnosticWriteFailure,
        GeometryPreparationFailure,
        SymbolPreparationFailure,
        ExpressionPreparationFailure,
        MarkerPreparationFailure,
        FunctionPreparationFailure,
    };

    struct AtomicFailure
    {
        Stage FailureStage;
        FailureClass Class;
        StableId IntervalId;
        StableId ItemId;
        StableId OtherId;
        uint64_t Source;
        uint64_t Target;
        uint64_t Begin;
        uint64_t End;
        StableId OwnerId;
        int64_t OldOffset;
        int64_t NewOffset;
        uint64_t Width;
        StableId SymbolId;
        StableId NameId;
        uint64_t EffectiveAddress;
        bool AtEnd;
        StableId SnapshotBlockId;
        uint64_t DetailCode;
    };

    struct GeometryMutation
    {
        StableId IntervalId;
        StableId ItemId;
        StableId DestinationId;
        StableId SnapshotBlockId;
        uint64_t Begin;
        uint64_t End;
        uint8_t Kind;
        bool IsZero;
        bool AllowZeroPositiveCoexistence;
    };

    struct SymbolMutation
    {
        StableId ItemId;
        StableId SymbolId;
        StableId NameId;
        StableId DestinationId;
        uint64_t EffectiveAddress;
        bool AtEnd;
        bool DestinationResolved;
        bool HasFallback;
        uint64_t FallbackEffectiveAddress;
    };

    struct ExpressionMutation
    {
        StableId IntervalId;
        StableId ItemId;
        StableId DestinationId;
        uint64_t Source;
        uint64_t Target;
        int64_t OldOffset;
        int64_t NewOffset;
        uint64_t Width;
        StableId SymbolId;
        bool RequiresImageBase;
        bool HasImageBase;
        bool EmbeddedConflict;
    };

    struct MarkerMutation
    {
        StableId ItemId;
        StableId DestinationId;
        uint64_t Source;
        uint64_t Width;
    };

    struct FunctionMutation
    {
        StableId ItemId;
        StableId DestinationId;
        uint64_t Entry;
        bool HasOwner;
        StableId OwnerId;
    };

    struct StaticCheck
    {
        bool Satisfied;
        AtomicFailure Failure;
    };

    struct DiagnosticDescriptor
    {
        StableId DiagnosticId;
        bool Required;
    };

    struct ImmutableMutationPlan
    {
        uint64_t SnapshotFingerprint{0};
        DiagnosticDescriptor Diagnostic{};
        std::vector<GeometryMutation> Geometry;
        std::vector<SymbolMutation> Symbols;
        std::vector<ExpressionMutation> Expressions;
        std::vector<MarkerMutation> Markers;
        std::vector<FunctionMutation> Functions;
        std::vector<StaticCheck> Checks;
    };

    struct PlanCounts
    {
        size_t GeometryOps{0};
        size_t SymbolOps{0};
        size_t ExpressionOps{0};
        size_t MarkerOps{0};
        size_t FunctionOps{0};
        size_t PreparedOps{0};
        size_t Failures{0};
        size_t DiagnosticsWritten{0};
        bool Committed{false};
    };

    struct AtomicExecutionResult
    {
        bool Committed{false};
        PlanCounts Counts;
        std::vector<AtomicFailure> Failures;
    };

    inline AtomicFailure baseFailure(Stage FailureStage, FailureClass Class, StableId ItemId,
                                     StableId DestinationId = 0)
    {
        AtomicFailure Failure{};
        Failure.FailureStage = FailureStage;
        Failure.Class = Class;
        Failure.ItemId = ItemId;
        Failure.OtherId = DestinationId;
        return Failure;
    }

    inline std::vector<AtomicFailure> preflightAtomicPlan(const ImmutableMutationPlan &Plan)
    {
        std::vector<AtomicFailure> Failures;
        for(const StaticCheck &Check : Plan.Checks)
            if(!Check.Satisfied)
                Failures.push_back(Check.Failure);

        std::set<std::tuple<Stage, StableId>> Destinations;
        const auto CheckDestination = [&](Stage MutationStage, StableId Item, StableId Destination)
        {
            if(Destination == 0)
                return;
            if(!Destinations.emplace(MutationStage, Destination).second)
                Failures.push_back(baseFailure(MutationStage, FailureClass::DuplicateDestination,
                                               Item, Destination));
        };

        using GeometryKey = std::tuple<StableId, uint8_t, uint64_t>;
        std::map<GeometryKey, std::pair<StableId, bool>> GeometryAt;
        for(const GeometryMutation &Mutation : Plan.Geometry)
        {
            CheckDestination(Stage::Geometry, Mutation.ItemId, Mutation.DestinationId);
            const GeometryKey Key{Mutation.IntervalId, Mutation.Kind, Mutation.Begin};
            auto [It, Inserted] =
                GeometryAt.emplace(Key, std::make_pair(Mutation.ItemId, Mutation.IsZero));
            if(!Inserted && It->second.second != Mutation.IsZero
               && !Mutation.AllowZeroPositiveCoexistence)
            {
                AtomicFailure Failure =
                    baseFailure(Stage::Geometry, FailureClass::ZeroPositiveAmbiguity,
                                Mutation.ItemId, It->second.first);
                Failure.IntervalId = Mutation.IntervalId;
                Failure.Begin = Mutation.Begin;
                Failure.End = Mutation.End;
                Failure.SnapshotBlockId = Mutation.SnapshotBlockId;
                Failures.push_back(Failure);
            }
        }

        std::map<StableId, std::pair<StableId, uint64_t>> SymbolNames;
        std::set<StableId> SymbolIds;
        for(const SymbolMutation &Mutation : Plan.Symbols)
        {
            if(!SymbolIds.insert(Mutation.SymbolId).second)
            {
                AtomicFailure Failure = baseFailure(
                    Stage::Symbol, FailureClass::SymbolCollision,
                    Mutation.ItemId, Mutation.SymbolId);
                Failure.SymbolId = Mutation.SymbolId;
                Failure.NameId = Mutation.NameId;
                Failure.EffectiveAddress = Mutation.EffectiveAddress;
                Failures.push_back(Failure);
            }
            if(Mutation.AtEnd && !Mutation.DestinationResolved)
            {
                AtomicFailure Failure =
                    baseFailure(Stage::Symbol, FailureClass::AtEndDestinationMissing,
                                Mutation.ItemId, Mutation.DestinationId);
                Failure.SymbolId = Mutation.SymbolId;
                Failure.NameId = Mutation.NameId;
                Failure.EffectiveAddress = Mutation.EffectiveAddress;
                Failure.AtEnd = true;
                Failures.push_back(Failure);
            }
            if(Mutation.HasFallback
               && Mutation.FallbackEffectiveAddress != Mutation.EffectiveAddress)
            {
                AtomicFailure Failure = baseFailure(Stage::Symbol, FailureClass::FallbackMismatch,
                                                    Mutation.ItemId, Mutation.DestinationId);
                Failure.SymbolId = Mutation.SymbolId;
                Failure.NameId = Mutation.NameId;
                Failure.EffectiveAddress = Mutation.EffectiveAddress;
                Failure.Target = Mutation.FallbackEffectiveAddress;
                Failure.AtEnd = Mutation.AtEnd;
                Failures.push_back(Failure);
            }
            auto [It, Inserted] = SymbolNames.emplace(
                Mutation.NameId, std::make_pair(Mutation.SymbolId, Mutation.EffectiveAddress));
            if(!Inserted
               && (It->second.first != Mutation.SymbolId
                   || It->second.second != Mutation.EffectiveAddress))
            {
                AtomicFailure Failure = baseFailure(Stage::Symbol, FailureClass::SymbolCollision,
                                                    Mutation.ItemId, It->second.first);
                Failure.SymbolId = Mutation.SymbolId;
                Failure.NameId = Mutation.NameId;
                Failure.EffectiveAddress = Mutation.EffectiveAddress;
                Failure.Target = It->second.second;
                Failures.push_back(Failure);
            }
        }

        for(const ExpressionMutation &Mutation : Plan.Expressions)
        {
            CheckDestination(Stage::Expression, Mutation.ItemId, Mutation.DestinationId);
            if(Mutation.RequiresImageBase && !Mutation.HasImageBase)
            {
                AtomicFailure Failure =
                    baseFailure(Stage::Expression, FailureClass::MissingImageBase, Mutation.ItemId,
                                Mutation.DestinationId);
                Failure.IntervalId = Mutation.IntervalId;
                Failure.Source = Mutation.Source;
                Failure.Target = Mutation.Target;
                Failure.OldOffset = Mutation.OldOffset;
                Failure.NewOffset = Mutation.NewOffset;
                Failure.Width = Mutation.Width;
                Failure.SymbolId = Mutation.SymbolId;
                Failures.push_back(Failure);
            }
            if(Mutation.EmbeddedConflict)
            {
                AtomicFailure Failure =
                    baseFailure(Stage::Expression, FailureClass::EmbeddedConflict, Mutation.ItemId,
                                Mutation.DestinationId);
                Failure.IntervalId = Mutation.IntervalId;
                Failure.Source = Mutation.Source;
                Failure.Target = Mutation.Target;
                Failure.OldOffset = Mutation.OldOffset;
                Failure.NewOffset = Mutation.NewOffset;
                Failure.Width = Mutation.Width;
                Failure.SymbolId = Mutation.SymbolId;
                Failures.push_back(Failure);
            }
        }
        for(const MarkerMutation &Mutation : Plan.Markers)
            CheckDestination(Stage::Marker, Mutation.ItemId, Mutation.DestinationId);
        for(const FunctionMutation &Mutation : Plan.Functions)
        {
            CheckDestination(Stage::Function, Mutation.ItemId, Mutation.DestinationId);
            if(!Mutation.HasOwner)
            {
                AtomicFailure Failure = baseFailure(Stage::Function, FailureClass::MissingOwner,
                                                    Mutation.ItemId, Mutation.DestinationId);
                Failure.Source = Mutation.Entry;
                Failure.OwnerId = Mutation.OwnerId;
                Failures.push_back(Failure);
            }
        }
        return Failures;
    }

    template <typename State, typename Fingerprint, typename CanWriteDiagnostic,
              typename WriteDiagnostic, typename PrepareGeometry, typename PrepareSymbol,
              typename PrepareExpression, typename PrepareMarker, typename PrepareFunction>
    AtomicExecutionResult executeAtomicPlan(State &Current, const ImmutableMutationPlan &Plan,
                                            Fingerprint &&GetFingerprint,
                                            CanWriteDiagnostic &&CanWrite, WriteDiagnostic &&Write,
                                            PrepareGeometry &&Geometry, PrepareSymbol &&Symbol,
                                            PrepareExpression &&Expression, PrepareMarker &&Marker,
                                            PrepareFunction &&Function)
    {
        static_assert(std::is_copy_constructible_v<State>,
                      "atomic preparation requires a copyable shadow state");
        static_assert(std::is_nothrow_swappable_v<State>,
                      "publishing the prepared shadow state must be noexcept");
        AtomicExecutionResult Result;
        Result.Counts.GeometryOps = Plan.Geometry.size();
        Result.Counts.SymbolOps = Plan.Symbols.size();
        Result.Counts.ExpressionOps = Plan.Expressions.size();
        Result.Counts.MarkerOps = Plan.Markers.size();
        Result.Counts.FunctionOps = Plan.Functions.size();

        if(GetFingerprint(Current) != Plan.SnapshotFingerprint)
            Result.Failures.push_back(baseFailure(Stage::Snapshot, FailureClass::StaleSnapshot, 0));
        std::vector<AtomicFailure> StaticFailures = preflightAtomicPlan(Plan);
        Result.Failures.insert(Result.Failures.end(), StaticFailures.begin(), StaticFailures.end());

        const bool DiagnosticWritable = !Plan.Diagnostic.Required || CanWrite(Plan.Diagnostic);
        if(!DiagnosticWritable)
            Result.Failures.push_back(baseFailure(Stage::Diagnostic,
                                                  FailureClass::UnwritableDiagnostic,
                                                  Plan.Diagnostic.DiagnosticId));
        if(!Result.Failures.empty())
        {
            if(DiagnosticWritable && Plan.Diagnostic.Required
               && Write(Plan.Diagnostic, Result.Failures))
                ++Result.Counts.DiagnosticsWritten;
            Result.Counts.Failures = Result.Failures.size();
            return Result;
        }

        State Staged = Current;
        size_t GlobalIndex = 0;
        const auto Prepare = [&](Stage MutationStage, const auto &Mutation, auto &Callback,
                                 FailureClass FailureType) -> bool
        {
            AtomicFailure Failure{};
            ++GlobalIndex;
            if(!Callback(Staged, Mutation, GlobalIndex, Failure))
            {
                if(Failure.Class == FailureClass::None)
                {
                    Failure = baseFailure(MutationStage, FailureType, Mutation.ItemId,
                                          Mutation.DestinationId);
                    Failure.DetailCode = GlobalIndex;
                }
                Result.Failures.push_back(Failure);
                return false;
            }
            ++Result.Counts.PreparedOps;
            return true;
        };

        for(const auto &Mutation : Plan.Geometry)
            if(!Prepare(Stage::Geometry, Mutation, Geometry,
                        FailureClass::GeometryPreparationFailure))
                break;
        if(Result.Failures.empty())
            for(const auto &Mutation : Plan.Symbols)
                if(!Prepare(Stage::Symbol, Mutation, Symbol,
                            FailureClass::SymbolPreparationFailure))
                    break;
        if(Result.Failures.empty())
            for(const auto &Mutation : Plan.Expressions)
                if(!Prepare(Stage::Expression, Mutation, Expression,
                            FailureClass::ExpressionPreparationFailure))
                    break;
        if(Result.Failures.empty())
            for(const auto &Mutation : Plan.Markers)
                if(!Prepare(Stage::Marker, Mutation, Marker,
                            FailureClass::MarkerPreparationFailure))
                    break;
        if(Result.Failures.empty())
            for(const auto &Mutation : Plan.Functions)
                if(!Prepare(Stage::Function, Mutation, Function,
                            FailureClass::FunctionPreparationFailure))
                    break;

        if(!Result.Failures.empty())
        {
            if(Plan.Diagnostic.Required && Write(Plan.Diagnostic, Result.Failures))
                ++Result.Counts.DiagnosticsWritten;
            Result.Counts.Failures = Result.Failures.size();
            return Result;
        }
        if(Plan.Diagnostic.Required && !Write(Plan.Diagnostic, Result.Failures))
        {
            Result.Failures.push_back(baseFailure(Stage::Diagnostic,
                                                  FailureClass::DiagnosticWriteFailure,
                                                  Plan.Diagnostic.DiagnosticId));
            Result.Counts.Failures = 1;
            return Result;
        }
        if(Plan.Diagnostic.Required)
            ++Result.Counts.DiagnosticsWritten;
        if(GetFingerprint(Current) != Plan.SnapshotFingerprint)
        {
            Result.Failures.push_back(baseFailure(Stage::Snapshot, FailureClass::StaleSnapshot, 0));
            Result.Counts.Failures = 1;
            return Result;
        }
        using std::swap;
        swap(Current, Staged);
        Result.Committed = true;
        Result.Counts.Committed = true;
        return Result;
    }

} // namespace ddisasm::exact_target::atomic

#endif // DDISASM_PASSES_EXACTTARGETATOMICPLAN_H
