#pragma once

#include <gtirb/gtirb.hpp>
#include "PeRuntimeScope.h"
#include <array>
#include <cstdint>
#include <map>
#include <optional>
#include <utility>
#include <vector>

namespace ddisasm
{
// Unreachable is the lattice bottom; a reachable unknown is NOT bottom.
// Register values denote ImageBase + signed addend, never arbitrary constants.
struct PeImageBaseState
{
    bool Reachable{false};
    std::array<std::optional<int64_t>, 16> Registers{};
    std::optional<int64_t> value(unsigned CapstoneRegister) const;
};

struct PeImageBaseFlowResult
{
    std::map<uint64_t, PeImageBaseState> Before;
    size_t Regions{0};
    size_t Instructions{0};
    size_t WorklistSteps{0};
    size_t IndirectTransfers{0};
    size_t UnknownEntries{0};
    size_t RejectedRegions{0};
};

// Evaluate selected, positive native CodeBlocks in runtime families containing
// queries. A single module scan also finds native external entries whose CFG
// edges may be missing. No reference, analyzer function ownership, labels, or
// SymExpr values participate in the proof. Existing CFG edges are
// overapproximated, not assumed complete. Re-run after changing the graph.
PeImageBaseFlowResult analyzePeImageBaseFlow(
    const gtirb::Module &Module,
    const std::vector<std::pair<uint64_t, uint64_t>> &RuntimeRanges,
    const std::vector<uint64_t> &Queries);

PeImageBaseFlowResult analyzePeImageBaseFlowScopes(
    const gtirb::Module &Module, const std::vector<PeRuntimeScope> &Scopes,
    const std::vector<uint64_t> &Queries);

struct PeInlineRvaConsumer
{
    uint64_t Load{0}, Add{0}, Jump{0}, Field{0}, LogicalBase{0};
    unsigned BaseRegister{0}, IndexRegister{0};
};

// Native MOV r32,[base+index*4+disp32]; ADD r64,base; JMP r64.
// This is only a consumer SHAPE. ImageBase flow and table bounds remain separate
// mandatory proofs. In particular a signed index does not prove a -1 entry.
std::vector<PeInlineRvaConsumer> findPeInlineRvaConsumers(const gtirb::Module &Module);
} // namespace ddisasm
