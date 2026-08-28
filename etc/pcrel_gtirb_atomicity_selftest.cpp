#include "../src/passes/PcRelativeAtomicPlan.h"

#include <gtirb/gtirb.hpp>

#include <cstdint>
#include <functional>
#include <iostream>
#include <sstream>
#include <string>

int main()
{
    namespace Atomic = ddisasm::pcrel::atomic;
    gtirb::Context Context;
    gtirb::IR *Ir = gtirb::IR::Create(Context);
    gtirb::Module *Module = Ir->addModule(Context, "pcrel-atomic");
    gtirb::Section *Section = Module->addSection(Context, ".text");
    gtirb::ByteInterval *Interval = Section->addByteInterval(
        Context, gtirb::Addr(0x1000), 0x20);
    Interval->addBlock<gtirb::CodeBlock>(Context, 0, 0x10);
    gtirb::DataBlock *Data =
        Interval->addBlock<gtirb::DataBlock>(Context, 0x10, 0x10);
    gtirb::Symbol *Target =
        Module->addSymbol(Context, gtirb::Addr(0x1010), "target_data");
    Target->setReferent(Data);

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

    std::ostringstream AfterStream(std::ios::binary);
    Ir->save(AfterStream);
    const bool Passed = !Prepared.ready() && !Prepared.Failures.empty()
        && Prepared.Failures.back().Detail == LastRecipe
        && AfterStream.str() == Before;
    if(!Passed)
    {
        std::cerr << "pcrel-gtirb-atomicity-selftest: FAIL\n";
        return 1;
    }
    std::cout << "pcrel-gtirb-atomicity-selftest: PASS last_recipe="
              << LastRecipe << " serialized_bytes=" << Before.size()
              << " unchanged=1\n";
    return 0;
}
