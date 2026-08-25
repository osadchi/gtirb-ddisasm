//===- PeVolatileMetadata.h ------------------------------------*- C++ -*-===//
//
// Copyright (C) 2026 GrammaTech, Inc.
// SPDX-License-Identifier: AGPL-3.0-or-later
//
//===----------------------------------------------------------------------===//

#ifndef DDISASM_PASSES_PEVOLATILEMETADATA_H
#define DDISASM_PASSES_PEVOLATILEMETADATA_H

#include <gtirb/gtirb.hpp>

#include <cstddef>
#include <cstdint>
#include <map>
#include <string>
#include <vector>

namespace ddisasm
{

struct PeVolatileRvaField
{
    uint64_t Source{0};
    uint64_t Target{0};
};

/// Fail-closed decode of IMAGE_VOLATILE_METADATA referenced by the PE64 load
/// configuration. Fields contains the two table self-RVAs, every volatile
/// access RVA, and every volatile-range start RVA.
struct PeVolatileMetadata
{
    bool Accepted{false};
    uint64_t Address{0};
    uint64_t AccessTable{0};
    uint64_t RangeTable{0};
    size_t AccessEntries{0};
    size_t RangeEntries{0};
    std::vector<PeVolatileRvaField> Fields;
    std::string Diagnostic;
};

PeVolatileMetadata recoverPeVolatileMetadata(const gtirb::Module &Module);

struct PeVolatileIntegrationStats
{
    bool Applied{false};
    size_t SymbolicExpressions{0};
    size_t ExistingSymbolicExpressions{0};
    size_t TargetSymbols{0};
    std::string Diagnostic;
};

/// Materialize the decoded RVA fields without changing block geometry. The
/// two table starts receive exact local identities; all other targets reuse an
/// exact or nearest-preceding symbol in the same section.
PeVolatileIntegrationStats addPeVolatileMetadata(
    gtirb::Context &Context, gtirb::Module &Module,
    const PeVolatileMetadata &Metadata,
    std::map<gtirb::Offset, uint64_t> &SymbolicExpressionSizes);

} // namespace ddisasm

#endif // DDISASM_PASSES_PEVOLATILEMETADATA_H
