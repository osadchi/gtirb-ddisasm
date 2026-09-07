//===- PeEhMetadata.h ------------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2026 GrammaTech, Inc.
//
//  This code is licensed under the GNU Affero General Public License,
//  version 3.  See the LICENSE.txt file in the project root.
//
//===----------------------------------------------------------------------===//

#ifndef DDISASM_PASSES_PEEHMETADATA_H
#define DDISASM_PASSES_PEEHMETADATA_H

#include <gtirb/gtirb.hpp>
#include "PeRuntimeScope.h"

#include <cstddef>
#include <cstdint>
#include <set>
#include <string>
#include <vector>

namespace ddisasm
{

struct PeRuntimeScopes
{
    std::vector<PeRuntimeScope> Scopes;
    size_t RuntimeFunctions{0}, ChainedFunctions{0}, RejectedFunctions{0};
};

// Decode exception-directory rows and exact CHAININFO links independently of
// FH4 handler selection. Invalid chains cannot join otherwise unrelated code.
PeRuntimeScopes recoverPeRuntimeScopes(const gtirb::Module &Module);

/// The semantic role of an image-relative DWORD in MSVC's compressed x64
/// exception-handling metadata.
enum class PeEhFieldKind
{
    UnwindFuncInfo,
    FuncInfoUnwindMap,
    FuncInfoTryMap,
    FuncInfoIpMap,
    UnwindAction,
    TryHandlerMap,
    HandlerType,
    HandlerCode,
    HandlerContinuation,
    SeparatedStart,
    SeparatedIpMap
};

/// The kind of self-delimiting metadata object whose first byte is a useful
/// data-object boundary.
enum class PeEhObjectKind
{
    FuncInfo,
    UnwindMap,
    TryMap,
    HandlerMap,
    IpMap,
    SeparatedIpMap
};

struct PeEhRvaField
{
    /// Address of the four-byte encoded RVA (not the target address).
    uint64_t Source;
    /// Resolved in-image VA: ImageBase + the encoded RVA.
    uint64_t Target;
    PeEhFieldKind Kind;
    /// True for funclet/handler/continuation targets, false for metadata.
    bool CodeTarget;
};

struct PeEhObject
{
    uint64_t Address;
    PeEhObjectKind Kind;
};

/// Fail-closed result of semantic MSVC FH4 recovery.  Fields and Objects are
/// empty unless Accepted is true.  The vectors are sorted by source/address
/// and contain no duplicate addresses.
struct PeEhMetadata
{
    bool Accepted{false};
    uint64_t Handler{0};
    std::vector<PeEhRvaField> Fields;
    std::vector<PeEhObject> Objects;

    size_t RuntimeFunctions{0};
    size_t UniqueUnwindRecords{0};
    size_t CandidateHandlers{0};
    size_t FuncInfoGraphs{0};
    size_t RejectedGraphs{0};
    std::string Diagnostic;
};

/// The semantic role of an image-relative DWORD in the native x64
/// __C_specific_handler scope table which follows an UNWIND_INFO handler RVA.
enum class PeSehFieldKind
{
    Begin,
    End,
    Handler,
    JumpTarget
};

struct PeSehRvaField
{
    /// Address of the four-byte encoded RVA (not the target address).
    uint64_t Source;
    /// Resolved in-image VA: ImageBase + the encoded RVA.
    uint64_t Target;
    PeSehFieldKind Kind;
};

/// Fail-closed recovery of native x64 C scope tables.  Candidate handler
/// families are discovered only through the PE exception directory and
/// validated against exact runtime-function/CHAININFO scopes.  No analyzer
/// labels or project identity participate in the decision.
struct PeSehMetadata
{
    bool Accepted{false};
    size_t HandlerFamilies{0};
    uint64_t Handler{0};
    std::vector<PeSehRvaField> Fields;

    size_t RuntimeFunctions{0};
    size_t CandidateHandlers{0};
    size_t ScopeTables{0};
    size_t RejectedTables{0};
    std::string Diagnostic;
};

/// Recover MSVC x64 compressed EH4 metadata directly from PE bytes and the
/// exception directory.  No project names, fixed RVAs, or analyzer layout are
/// used.  In the absence of a named __CxxFrameHandler4 symbol, the decoder
/// accepts a handler family only when its fully validated graph population is
/// overwhelmingly larger than every competing handler family.
PeEhMetadata recoverPeEhMetadata(const gtirb::Module &Module);

/// Recover PE32+ __C_specific_handler scope-table RVA fields.  Sentinel
/// HandlerAddress values 0 and 1 and null JumpTarget values remain numeric.
PeSehMetadata recoverPeSehMetadata(const gtirb::Module &Module);

struct PeEhIntegrationStats
{
    size_t Boundaries{0};
    size_t Symbols{0};
};

/// Add the topology encoded by the PE: every decoded object start and every
/// internal FH4 RVA-field source.  The UNWIND_INFO
/// FuncInfo source remains inside its owning PEx64_UnwindInfo block and is
/// intentionally excluded.  Objects contribute boundaries but not synthetic
/// names.  A `$L_<sourceVA>` address symbol is added only for an internal RVA
/// field boundary newly introduced by this recovery and only when no symbol
/// already exists there.  Numeric FH4 payloads are intentionally not turned
/// into symbolic expressions.
PeEhIntegrationStats addPeEhBoundariesAndSourceSymbols(
    gtirb::Context &Context, gtirb::Module &Module,
    const PeEhMetadata &Metadata, std::set<gtirb::Addr> &DataBoundaries);

/// Exact local-label spelling used for a recovered RVA field source.
std::string peEhSourceLabel(uint64_t Source);

const char *peEhFieldKindName(PeEhFieldKind Kind);
const char *peEhObjectKindName(PeEhObjectKind Kind);

} // namespace ddisasm

#endif // DDISASM_PASSES_PEEHMETADATA_H
