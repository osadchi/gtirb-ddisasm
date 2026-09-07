#pragma once

#include <gtirb/gtirb.hpp>
#include <cstdint>
#include <map>

namespace ddisasm
{
class SymbolicExpressionIntervals;
struct PeDeferredRel32 { uint64_t Target; bool Call; };

// A data-owned, explicitly relocated machine-code encoding does not need to
// be repartitioned merely because a listing also describes its instructions.
// The proof checks the raw displacement AND both relocation dependencies.
// PendingSymbols is only for the construction phase before symbols have been
// connected to blocks: an unbound symbol must identify a unique block start.
// Deferred contains exact E8/E9 fields handled by the existing late rel32
// materializer. Their complete source owner and same-section target must
// survive until that materializer; this predicate never changes IR itself.
bool canPreservePeRel32DataEncoding(gtirb::Module &, SymbolicExpressionIntervals &,
                                  uint64_t Begin, uint64_t Size,
                                  bool PendingSymbols=false,
                                  const std::map<uint64_t,PeDeferredRel32> *Deferred=nullptr);
}
