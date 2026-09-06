#pragma once

#include "PeImageBaseFlow.h"
#include <set>

namespace ddisasm
{
struct PeInlineRvaField
{
    uint64_t Source, Target;
    bool SourceInCode;
};

struct PeInlineRvaTablesResult
{
    std::vector<PeInlineRvaField> Fields;
    PeImageBaseFlowResult Flow;
    size_t Candidates{0}, ProvenBases{0}, Tables{0}, Entries{0};
    size_t RejectedBounds{0}, RejectedTargets{0}, RejectedGeometry{0};
    size_t RetypedBytes{0}, PreservedSuffixes{0};
    size_t RemovedFalseCodeExpressions{0};
};

// Native consumer + must-ImageBase + explicitly declared, bounded DWORD rows.
// Listing data declarations supply physical ownership, NOT target addresses.
// All target values come from the original bytes and must name existing code.
// No numeric row before a logical table base is automatically included.
PeInlineRvaTablesResult recoverPeInlineRvaTables(
    gtirb::Context &Context, gtirb::Module &Module,
    const std::vector<std::pair<uint64_t, uint64_t>> &RuntimeRanges,
    const std::set<uint64_t> &DeclaredOffsetDwords,
    const std::vector<std::pair<uint64_t, uint64_t>> &DeclaredByteRanges,
    const std::vector<PeRuntimeScope> *Scopes = nullptr);
} // namespace ddisasm
