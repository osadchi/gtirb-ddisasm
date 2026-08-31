//===- PeUnwindMetadata.h --------------------------------------*- C++ -*-===//

#ifndef DDISASM_PASSES_PEUNWINDMETADATA_H
#define DDISASM_PASSES_PEUNWINDMETADATA_H

#include <gtirb/gtirb.hpp>

#include <cstddef>
#include <string>

namespace ddisasm
{

struct PeUnwindRepairStats
{
    bool Applied{false};
    size_t RuntimeFunctions{0};
    size_t CandidateUses{0};
    size_t CandidateRecords{0};
    size_t PatchedRecords{0};
    size_t PatchedBytes{0};
    size_t SkippedMixedOwners{0};
    size_t SkippedShape{0};
    size_t SkippedEncoding{0};
    std::string Diagnostic;
};

/// Predict the one-byte ML64 canonicalization of a redundant leading REX
/// prefix on PUSH of a low register and keep the corresponding x64
/// UNWIND_INFO record consistent with the emitted prologue.  The complete
/// record and every owner are preflighted before any byte is changed.
PeUnwindRepairStats repairPeX64CanonicalUnwindMetadata(gtirb::Module &Module);

} // namespace ddisasm

#endif // DDISASM_PASSES_PEUNWINDMETADATA_H
