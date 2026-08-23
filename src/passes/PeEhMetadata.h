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

#include <cstddef>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <vector>

namespace ddisasm
{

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

/// Recover MSVC x64 compressed EH4 metadata directly from PE bytes and the
/// exception directory.  No project names, fixed RVAs, or analyzer layout are
/// used.  In the absence of a named __CxxFrameHandler4 symbol, the decoder
/// accepts a handler family only when its fully validated graph population is
/// overwhelmingly larger than every competing handler family.
PeEhMetadata recoverPeEhMetadata(const gtirb::Module &Module);

struct PeEhIntegrationStats
{
    bool Applied{false};
    size_t BoundaryCandidates{0};
    size_t BoundariesAdded{0};
    size_t SourceSymbols{0};
    size_t TargetSymbols{0};
    size_t SymbolicExpressions{0};
    size_t ExistingSymbolicExpressions{0};
    std::string Diagnostic;
};

/// Materialize validated FH4 topology and RVA semantics.  Every decoded object
/// start and every non-code field target is a data boundary.  Internal field
/// sources remain inside their enclosing object block; symbolic expressions do
/// not require one block or label per member.  Code targets must already be
/// exact positive CodeBlock starts produced from the decoder's pre-analysis
/// target facts.  Each internal field is emitted as a four-byte
///
///     TargetAnchor + Addend - __ImageBase
///
/// expression with scale 1 and empty attributes.  Existing exact or preceding
/// symbols are reused as target anchors; a target label is created only when no
/// prior anchor exists.  The enclosing
/// UNWIND_INFO FuncInfo field is intentionally excluded because the PE unwind
/// metadata path already owns its block, symbol, and expression.  All sources,
/// existing expressions, size metadata, and label names are preflighted before
/// anything is changed, so a conflicting graph is rejected atomically.
PeEhIntegrationStats addPeEhMetadata(
    gtirb::Context &Context, gtirb::Module &Module, const PeEhMetadata &Metadata,
    std::set<gtirb::Addr> &DataBoundaries,
    std::map<gtirb::Offset, uint64_t> &SymbolicExpressionSizes);

/// Exact local-label spelling used for a recovered source or target address.
std::string peEhSourceLabel(uint64_t Address);

const char *peEhFieldKindName(PeEhFieldKind Kind);
const char *peEhObjectKindName(PeEhObjectKind Kind);

} // namespace ddisasm

#endif // DDISASM_PASSES_PEEHMETADATA_H
