#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <type_traits>

#include "../src/passes/PcRelativeAtomicPlan.h"

namespace
{
using namespace ddisasm::pcrel::atomic;

size_t Checks = 0;

void check(bool Condition, const std::string &Message)
{
    ++Checks;
    if(!Condition)
        throw std::runtime_error(Message);
}

struct ByteModel
{
    std::array<uint8_t, 4096> Bytes{};
    uint64_t Epoch{0};
    uint64_t PublishedRecipes{0};

    friend bool operator==(const ByteModel &Left,
                           const ByteModel &Right) noexcept
    {
        return Left.Bytes == Right.Bytes && Left.Epoch == Right.Epoch
            && Left.PublishedRecipes == Right.PublishedRecipes;
    }
};

uint64_t fingerprint(const ByteModel &Model) noexcept
{
    uint64_t Hash = 1469598103934665603ULL ^ Model.Epoch;
    for(uint8_t Byte : Model.Bytes)
        Hash = (Hash ^ Byte) * 1099511628211ULL;
    return Hash;
}

template <typename Recipe>
void publishRecipe(ByteModel &Model, const Recipe &) noexcept
{
    const size_t Index = static_cast<size_t>(Model.PublishedRecipes
                                              % Model.Bytes.size());
    Model.Bytes[Index] ^= static_cast<uint8_t>(
        0x5aU + static_cast<uint8_t>(Model.PublishedRecipes));
    ++Model.PublishedRecipes;
    ++Model.Epoch;
}

CandidateRecipe candidate(StableId Id, OperandKind Kind, uint64_t Instruction,
                          uint64_t Size, uint64_t OperandOffset,
                          uint64_t Width, uint64_t Target,
                          StableId TargetBlock, StableId TargetSymbol,
                          bool CodeTarget)
{
    CandidateRecipe Result;
    Result.CandidateId = Id;
    Result.Kind = Kind;
    Result.SourceIntervalUuidId = 1;
    Result.SourceBlockId = 105;
    Result.InstructionOffset = Instruction - 0x1000;
    Result.InstructionAddress = Instruction;
    Result.InstructionSize = Size;
    Result.OperandOffset = Result.InstructionOffset + OperandOffset;
    Result.OperandWidth = Width;
    Result.TargetAddress = Target;
    Result.TargetBlockId = TargetBlock;
    Result.TargetSymbolId = TargetSymbol;
    Result.CodeTarget = CodeTarget;
    Result.OriginalBytesVerified = true;
    Result.InstructionBoundaryVerified = true;
    Result.EncodedTargetVerified = true;
    Result.SourceOwnerValidated = true;
    Result.TargetOwnerValidated = true;
    return Result;
}

ExpressionRecipe expression(const CandidateRecipe &Candidate,
                            ExpressionAction Action, uint64_t Offset,
                            uint32_t ExistingCount, bool ExistingMatches,
                            bool Reserved, int64_t Addend = 0)
{
    ExpressionRecipe Result;
    Result.CandidateId = Candidate.CandidateId;
    Result.Action = Action;
    Result.IntervalUuidId = Candidate.SourceIntervalUuidId;
    Result.Offset = Offset;
    Result.Width = Candidate.OperandWidth;
    Result.Attributes = PcRelativeAttribute;
    Result.SymbolId = Candidate.TargetSymbolId;
    Result.Addend = Addend;
    Result.ResolvedTarget = Candidate.TargetAddress;
    Result.ExistingExpressionCount = ExistingCount;
    Result.ExistingExpressionMatches = ExistingMatches;
    Result.DestinationReserved = Reserved;
    return Result;
}

ImmutableMutationPlan validPlan(const ByteModel &Model)
{
    ImmutableMutationPlan Plan;
    Plan.PlanId = 0x504352454cULL;
    Plan.SourceFingerprint = fingerprint(Model);
    Plan.ExpectedCandidateCount = 5;
    Plan.ExpectedAtEndCount = 1;
    Plan.Candidates = {
        candidate(1, OperandKind::Jcc8, 0x1010, 2, 1, 1, 0x4000, 100,
                  1000, true),
        candidate(2, OperandKind::Jcc32, 0x1020, 6, 2, 4, 0x4068, 200,
                  1001, true),
        candidate(3, OperandKind::CallRel32, 0x1030, 5, 1, 4, 0x4020,
                  101, 1002, true),
        candidate(4, OperandKind::JumpRel32, 0x1040, 5, 1, 4, 0x8020,
                  201, 1003, true),
        candidate(5, OperandKind::RipRelativeData, 0x1050, 7, 3, 4,
                  0x14000003cULL, 0, 1004, false),
    };
    Plan.Intervals = {
        {1, 0x1000, 0x1000, 0x101, true},
        {2, 0x4000, 0x1000, 0x202, true},
        {3, 0x8000, 0x1000, 0x303, true},
    };
    Plan.Blocks = {
        {100, 2, 0x4000, 0x10, 1, 11, 21, BlockKind::Code, true, true},
        {101, 2, 0x4020, 0x20, 2, 12, 22, BlockKind::Code, true, true},
        {102, 2, 0x4060, 0x20, 3, 13, 23, BlockKind::Code, true, true},
        {103, 3, 0x8000, 0x20, 4, 14, 24, BlockKind::Data, true, true},
        {104, 3, 0x8020, 0x20, 5, 15, 25, BlockKind::Data, true, true},
        {105, 1, 0x1000, 0x100, 6, 16, 26, BlockKind::Code, true, true},
    };
    Plan.AuxData = {
        {300, AuxDataKind::SymbolicExpressionSizes, AuxDataAction::Reuse,
         true, false},
        {301, AuxDataKind::MasmPcRelativeBranches, AuxDataAction::Create,
         false, true},
        {305, AuxDataKind::Encodings, AuxDataAction::Reuse, true, false},
        {306, AuxDataKind::Alignments, AuxDataAction::Reuse, true, false},
    };
    Plan.Geometry = {
        {2, 2, 102, 199, 0x4060, 8, BlockKind::Code, 13, 23, true, true,
         true},
        {2, 2, 102, 200, 0x4068, 0x18, BlockKind::Code, 13, 23, true,
         true, true},
        {4, 3, 104, 201, 0x8020, 4, BlockKind::Code, 15, 25, true, true,
         true},
        {4, 3, 104, 202, 0x8024, 0x1c, BlockKind::Data, 15, 25, true, true,
         true},
    };
    Plan.Removals = {
        {4, 3, 104, true},
    };
    Plan.OwnerHandoffs = {
        {1, 100, 0x4000, true, false},
        {2, 200, 0x4068, true, false},
        {3, 101, 0x4020, true, false},
        {4, 201, 0, true, true},
        {1, 105, 0x4000, true, false},
    };
    Plan.Symbols = {
        {1, 1000, 2000, SymbolAction::ReuseExact, 100, 0x4000, false, true,
         true, false, true},
        {2, 1001, 2001, SymbolAction::CreateExact, 200, 0x4068, false,
         false, false, true, true},
        {3, 1002, 2002, SymbolAction::RebindExisting, 101, 0x4020, false,
         true, false, false, true},
        {4, 1003, 2003, SymbolAction::CreateExact, 201, 0x8020, false,
         false, false, true, true},
        {5, 1004, 2004, SymbolAction::ImageBaseProxy, 0, 0x140000000ULL,
         false, true, true, false, true},
    };
    Plan.SymbolBindings = {
        {4, 9001, 104, 202, 0x8024, false, true, true, true, true},
    };
    Plan.AtEndSymbols = {
        {4, 9000, 104, 0x8040, true, true, true},
    };
    Plan.AtEndReplacements = {
        {4, 9000, 104, 202, 0x8040, true, true, true},
    };
    Plan.Expressions = {
        expression(Plan.Candidates[0], ExpressionAction::Keep, 0x11, 1,
                   true, false),
        expression(Plan.Candidates[1], ExpressionAction::Replace, 0x22, 1,
                   false, true),
        expression(Plan.Candidates[2], ExpressionAction::Create, 0x31, 0,
                   false, true),
        expression(Plan.Candidates[3], ExpressionAction::Replace, 0x41, 2,
                   false, true),
        expression(Plan.Candidates[4], ExpressionAction::Create, 0x53, 0,
                   false, true, 0x3c),
    };
    for(const ExpressionRecipe &Expression : Plan.Expressions)
        Plan.ExpressionSizes.push_back(
            {Expression.CandidateId, Expression.IntervalUuidId,
             Expression.Offset, Expression.Width});
    Plan.JccMarkers = {
        {1, 1, 0x10, 2, 0x11, 1, 1000},
        {2, 1, 0x20, 6, 0x22, 4, 1001},
    };
    return Plan;
}

void validSchemaAndPublish()
{
    ByteModel State;
    const ImmutableMutationPlan Plan = validPlan(State);
    const auto StaticFailures = preflightMutationPlan(Plan);
    check(StaticFailures.empty(), "valid plan has static failures");
    uint64_t PrepareCalls = 0;
    const auto Prepared = prepareMutationPlan(
        State, Plan, fingerprint,
        [&](const ByteModel &, const auto &, uint64_t, Failure &) {
            ++PrepareCalls;
            return true;
        });
    check(Prepared.ready(), "valid plan did not prepare");
    check(PrepareCalls == 33 && Prepared.Counts.PreparedOps == 33,
          "valid preparation count");
    check(Prepared.Counts.Candidates == 5
              && Prepared.Counts.GeometryOps == 4
              && Prepared.Counts.OwnerHandoffOps == 5
              && Prepared.Counts.ExpressionOps == 5,
          "category counts");
    const auto Published = publishMutationPlan(
        State, Plan, *Prepared.Ticket, fingerprint,
        [](ByteModel &Model, const auto &Recipe) noexcept {
            publishRecipe(Model, Recipe);
        });
    check(Published.Published, "prepared plan was not published");
    check(Published.PublishedOps == 33, "publish result count");
    check(State.PublishedRecipes == 33, "publish recipe count");
}

void faultInjectionLeavesBytesUnchanged()
{
    const ByteModel Initial;
    const ImmutableMutationPlan Plan = validPlan(Initial);
    constexpr uint64_t LastRecipe = 33;
    for(uint64_t Fault = 1; Fault <= LastRecipe; ++Fault)
    {
        ByteModel State = Initial;
        const ByteModel Before = State;
        const auto Prepared = prepareMutationPlan(
            State, Plan, fingerprint,
            [&](const ByteModel &, const auto &, uint64_t Index, Failure &F) {
                if(Index != Fault)
                    return true;
                F.Stage = FailureStage::Preparation;
                F.Class = FailureClass::PreparationFailure;
                F.Detail = Index;
                return false;
            });
        check(!Prepared.ready(), "fault-injected preparation became ready");
        check(Prepared.Failures.size() == 1,
              "fault-injected failure was not aggregated once");
        check(State == Before, "preparation fault changed byte model");
    }
}

void aggregateMultiFailureFixture()
{
    ByteModel State;
    ImmutableMutationPlan Plan = validPlan(State);
    ++Plan.ExpectedCandidateCount;
    Plan.Candidates.push_back(Plan.Candidates.front());
    Plan.Candidates[0].OriginalBytesVerified = false;
    Plan.Intervals.push_back(Plan.Intervals.front());
    Plan.Blocks[0].FingerprintMatches = false;
    Plan.Geometry[0].PreserveEncoding = false;
    Plan.Geometry[1].Address = Plan.Geometry[0].Address + 1;
    Plan.OwnerHandoffs[0].UniqueOwnerEvidence = false;
    Plan.OwnerHandoffs[3].ProvenOwnerless = false;
    Plan.OwnerHandoffs.push_back(Plan.OwnerHandoffs[0]);
    Plan.Symbols[0].ExistingSymbolPresent = false;
    Plan.Symbols[1].NameAvailable = false;
    Plan.Symbols[2].EffectiveAddressResolved = false;
    Plan.Symbols[3].NameId = Plan.Symbols[1].NameId;
    Plan.AtEndReplacements[0].ReplacementExists = false;
    Plan.AtEndReplacements[0].AddressPreserved = false;
    Plan.Expressions[0].Attributes = 0;
    Plan.Expressions[1].ResolvedTarget ^= 1;
    Plan.Expressions[2].Width = 1;
    Plan.Expressions[3].InvalidByteEditConflict = true;
    Plan.Expressions[4].EmbeddedRvaDestinationConflict = true;
    Plan.Expressions.push_back(Plan.Expressions[0]);
    Plan.ExpressionSizes.pop_back();
    Plan.ExpressionSizes[0].Width = 4;
    Plan.JccMarkers.pop_back();
    Plan.JccMarkers.push_back(Plan.JccMarkers.front());
    Plan.AuxData[0].Exists = false;
    Plan.AuxData[1].CanCreate = false;
    Plan.AuxData.push_back(Plan.AuxData.front());

    uint64_t DynamicCalls = 0;
    const auto Result = prepareMutationPlan(
        State, Plan, fingerprint,
        [&](const ByteModel &, const auto &, uint64_t Index, Failure &F) {
            ++DynamicCalls;
            if(Index != 2 && Index != 31)
                return true;
            F.Stage = FailureStage::Preparation;
            F.Class = FailureClass::PreparationFailure;
            F.Detail = Index;
            return false;
        });
    check(!Result.ready(), "multi-failure plan became ready");
    check(DynamicCalls == 35, "multi-failure preparation stopped early");
    std::map<FailureClass, size_t> Classes;
    for(const Failure &F : Result.Failures)
        ++Classes[F.Class];
    check(Classes[FailureClass::CandidateEvidenceMismatch] >= 1,
          "candidate evidence failure missing");
    check(Classes[FailureClass::DuplicateCandidate] >= 1,
          "duplicate candidate failure missing");
    check(Classes[FailureClass::StaleBlockSnapshot] >= 1,
          "stale block failure missing");
    check(Classes[FailureClass::OverlappingPartitions] >= 1,
          "overlap failure missing");
    check(Classes[FailureClass::MissingOwnerFunction] >= 2,
          "missing owner functions not aggregated");
    check(Classes[FailureClass::OwnerlessComponentUnproven] == 1,
          "ownerless failure missing");
    check(Classes[FailureClass::ExistingSymbolMissing] >= 1,
          "existing symbol failure missing");
    check(Classes[FailureClass::SymbolNameCollision] >= 1,
          "symbol collision missing");
    check(Classes[FailureClass::AtEndReplacementMissing] == 1,
          "AtEnd replacement failure missing");
    check(Classes[FailureClass::DuplicateExpressionDestination] >= 1,
          "duplicate expression destination missing");
    check(Classes[FailureClass::ExpressionTargetMismatch] >= 1,
          "expression target failure missing");
    check(Classes[FailureClass::ExpressionWidthMismatch] >= 1,
          "expression width failure missing");
    check(Classes[FailureClass::ExpressionAttributesMismatch] >= 1,
          "expression attributes failure missing");
    check(Classes[FailureClass::InvalidByteEditConflict] == 1,
          "invalid-byte collision missing");
    check(Classes[FailureClass::EmbeddedRvaDestinationConflict] == 1,
          "embedded-RVA collision missing");
    check(Classes[FailureClass::MissingExpressionSize] >= 1,
          "missing expression size missing");
    check(Classes[FailureClass::ExpressionSizeMismatch] >= 1,
          "size mismatch missing");
    check(Classes[FailureClass::MissingJccMarker] >= 1,
          "missing Jcc marker missing");
    check(Classes[FailureClass::DuplicateJccMarker] >= 1,
          "duplicate Jcc marker missing");
    check(Classes[FailureClass::MissingAuxData] >= 1,
          "missing AuxData failure missing");
    check(Classes[FailureClass::AuxDataCannotBeCreated] >= 1,
          "AuxData create failure missing");
    check(Classes[FailureClass::DuplicateAuxDataRequirement] >= 1,
          "duplicate AuxData requirement missing");
    check(Classes[FailureClass::PreparationFailure] == 2,
          "dynamic failures were not aggregated");
}

void staleTicketRejectsBeforeWrite()
{
    ByteModel State;
    const ImmutableMutationPlan Plan = validPlan(State);
    auto Prepared = prepareMutationPlan(
        State, Plan, fingerprint,
        [](const ByteModel &, const auto &, uint64_t, Failure &) {
            return true;
        });
    check(Prepared.ready(), "stale-ticket fixture did not prepare");
    ++State.Epoch;
    const ByteModel Before = State;
    const auto Published = publishMutationPlan(
        State, Plan, *Prepared.Ticket, fingerprint,
        [](ByteModel &Model, const auto &Recipe) noexcept {
            publishRecipe(Model, Recipe);
        });
    check(!Published.Published && Published.PublishedOps == 0,
          "stale ticket published");
    check(State == Before, "stale ticket wrote before rejection");
}

void mutatedPlanRejectsBeforeWrite()
{
    ByteModel State;
    ImmutableMutationPlan Plan = validPlan(State);
    const auto Prepared = prepareMutationPlan(
        State, Plan, fingerprint,
        [](const ByteModel &, const auto &, uint64_t, Failure &) {
            return true;
        });
    check(Prepared.ready(), "plan-fingerprint fixture did not prepare");
    ++Plan.Expressions.back().Offset;
    const ByteModel Before = State;
    const auto Published = publishMutationPlan(
        State, Plan, *Prepared.Ticket, fingerprint,
        [](ByteModel &Model, const auto &Recipe) noexcept {
            publishRecipe(Model, Recipe);
        });
    check(!Published.Published && Published.PublishedOps == 0,
          "modified immutable plan published");
    check(State == Before, "modified plan wrote before rejection");
}

size_t failureCount(const ImmutableMutationPlan &Plan, FailureClass Class)
{
    size_t Count = 0;
    for(const Failure &F : preflightMutationPlan(Plan))
        Count += F.Class == Class;
    return Count;
}

void completenessAndOffsetGates()
{
    ByteModel State;
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.Expressions.erase(Plan.Expressions.begin() + 2);
        Plan.ExpressionSizes.erase(Plan.ExpressionSizes.begin() + 2);
        check(failureCount(Plan, FailureClass::MissingExpressionRecipe) == 1,
              "missing middle expression was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.Expressions.pop_back();
        Plan.ExpressionSizes.pop_back();
        check(failureCount(Plan, FailureClass::MissingExpressionRecipe) == 1,
              "missing last expression was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.Symbols.erase(Plan.Symbols.begin() + 2);
        check(failureCount(Plan, FailureClass::ExistingSymbolMissing) >= 1,
              "missing target-symbol recipe was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.OwnerHandoffs.erase(Plan.OwnerHandoffs.begin() + 2);
        check(failureCount(Plan, FailureClass::MissingOwnerFunction) == 1,
              "missing code-owner recipe was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.Candidates[0].SourceBlockId = 0xdead;
        check(failureCount(Plan, FailureClass::MissingSourceCodeBlock) == 1,
              "missing source CodeBlock recipe was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.OwnerHandoffs[1].UniqueOwnerEvidence = false;
        check(failureCount(Plan, FailureClass::ConflictingOwner) == 1,
              "owner handoff without unique evidence was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        ++Plan.Expressions[2].Offset;
        check(failureCount(Plan,
                           FailureClass::ExpressionDestinationMismatch) == 1,
              "wrong expression destination offset was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        ++Plan.JccMarkers[0].OperandOffset;
        check(failureCount(Plan, FailureClass::InvalidJccMarker) == 1,
              "wrong marker operand offset was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.AtEndReplacements.clear();
        check(failureCount(Plan,
                           FailureClass::AtEndReplacementMissing) >= 1,
              "omitted AtEnd replacement was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.AtEndSymbols.clear();
        check(failureCount(Plan,
                           FailureClass::AtEndInventoryMismatch) == 1,
              "omitted AtEnd inventory was accepted");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.Geometry.push_back(
            {2, 2, 102, 203, 0x4068, 8, BlockKind::Data, 13, 23, true,
             true, true});
        check(failureCount(Plan, FailureClass::OverlappingPartitions) == 0,
              "legitimate alternate Code/Data views conflict");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.Candidates[4].TargetAddress = 0x8008;
        Plan.Candidates[4].TargetBlockId = 103;
        Plan.Symbols[4].Action = SymbolAction::ReuseExact;
        Plan.Symbols[4].TargetBlockId = 103;
        Plan.Symbols[4].EffectiveAddress = 0x8000;
        Plan.Expressions[4].Addend = 8;
        Plan.Expressions[4].ResolvedTarget = 0x8008;
        check(preflightMutationPlan(Plan).empty(),
              "relocatable RIP-data anchor plus addend was rejected");
    }
    {
        ImmutableMutationPlan Plan = validPlan(State);
        Plan.Symbols[4].EffectiveAddress = 0;
        Plan.Expressions[4].Addend = -1;
        check(failureCount(Plan,
                           FailureClass::ExpressionTargetMismatch) == 1,
              "signed anchor underflow was accepted");
    }
}

} // namespace

int main()
{
    static_assert(std::is_standard_layout_v<CandidateRecipe>);
    static_assert(std::is_standard_layout_v<GeometryPartitionRecipe>);
    static_assert(std::is_standard_layout_v<ExpressionRecipe>);
    static_assert(noexcept(fingerprint(std::declval<const ByteModel &>())));
    try
    {
        validSchemaAndPublish();
        faultInjectionLeavesBytesUnchanged();
        aggregateMultiFailureFixture();
        staleTicketRejectsBeforeWrite();
        mutatedPlanRejectsBeforeWrite();
        completenessAndOffsetGates();
        std::cout << "pcrel-atomic-plan-selftest: PASS checks=" << Checks
                  << " candidates=5 recipe_categories=10 recipes=33"
                     " fault_indices=33 multi_failure=1 publish_api_may_throw=1\n";
        return 0;
    }
    catch(const std::exception &Error)
    {
        std::cerr << "pcrel-atomic-plan-selftest: FAIL checks=" << Checks
                  << " error=" << Error.what() << '\n';
        return 1;
    }
}
