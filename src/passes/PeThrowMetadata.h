//===- PeThrowMetadata.h ---------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2026 GrammaTech, Inc.
//
//  This code is licensed under the GNU Affero General Public License,
//  version 3.  See the LICENSE.txt file in the project root.
//
//===----------------------------------------------------------------------===//

#ifndef DDISASM_PASSES_PETHROWMETADATA_H
#define DDISASM_PASSES_PETHROWMETADATA_H

#include <cstddef>
#include <cstdint>
#include <gtirb/gtirb.hpp>
#include <map>
#include <set>
#include <string>
#include <vector>

namespace ddisasm
{

    /// Classification of the exact reaching definition of RDX at a direct call.
    /// The producer must use register aliases (EDX/RDX) consistently: a zeroing
    /// XOR is a definition, not a transparent instruction.
    enum class PeThrowRdxDefinitionKind
    {
        Unknown,
        ImageAddressLea,
        ZeroingXor,
        Other
    };

    /// Evidence for one possible _CxxThrowException call.  This deliberately does
    /// not expose a "trusted seed" consisting only of a metadata address.  The
    /// recovery routine accepts the root only when all of the following are true:
    ///
    ///  * Call is a direct call to Callee;
    ///  * LastRdxDefinition is the exact reaching definition at Call;
    ///  * that definition is an image-address LEA whose value is ThrowInfo; and
    ///  * no call or RDX/EDX write occurs between the definition and Call.
    ///
    /// A later Souffle/decoder integration can fill this structure from a compact
    /// output relation without making this PE metadata decoder depend on Souffle
    /// or on a second instruction decoder.
    struct PeThrowCallSite
    {
        uint64_t Call{0};
        uint64_t Callee{0};
        uint64_t LastRdxDefinition{0};
        uint64_t ThrowInfo{0};
        PeThrowRdxDefinitionKind RdxDefinitionKind{PeThrowRdxDefinitionKind::Unknown};
        bool DirectCall{false};
        bool InterveningCall{false};
        bool InterveningRdxWrite{false};
    };

    enum class PeThrowFieldKind
    {
        ThrowUnwind,
        ThrowForwardCompat,
        ThrowCatchableTypeArray,
        CatchableTypeArrayEntry,
        CatchableTypeDescriptor,
        CatchableTypeCopy
    };

    enum class PeThrowObjectKind
    {
        ThrowInfo,
        CatchableTypeArray,
        CatchableType
    };

    struct PeThrowRvaField
    {
        /// Address of the encoded image-relative DWORD.
        uint64_t Source{0};
        /// ImageBase + encoded RVA, or zero for an optional null field.
        uint64_t Target{0};
        PeThrowFieldKind Kind{PeThrowFieldKind::ThrowUnwind};
        bool CodeTarget{false};
    };

    struct PeThrowObject
    {
        uint64_t Begin{0};
        uint64_t End{0};
        PeThrowObjectKind Kind{PeThrowObjectKind::ThrowInfo};
    };

    /// A validated MSVC TypeDescriptor reached from a CatchableType.  It is kept
    /// separate from Objects because the variable-length decorated name is useful
    /// validation evidence but is not part of the ThrowInfo topology split policy.
    struct PeThrowTypeDescriptor
    {
        uint64_t Address{0};
        uint64_t End{0};
        std::string Name;
    };

    /// Fail-closed result.  Fields, Objects, and TypeDescriptors are empty unless
    /// Accepted is true.  Each vector is address-sorted and duplicate-free.
    struct PeThrowMetadata
    {
        bool Accepted{false};
        uint64_t Callee{0};
        std::vector<PeThrowRvaField> Fields;
        std::vector<PeThrowObject> Objects;
        std::vector<PeThrowTypeDescriptor> TypeDescriptors;

        size_t CallSites{0};
        size_t QualifiedCallSites{0};
        size_t CandidateCallees{0};
        size_t CandidateRoots{0};
        size_t ThrowInfoGraphs{0};
        size_t RejectedGraphs{0};
        size_t RunnerUpGraphs{0};
        std::string Diagnostic;
    };

    /// Test the non-module-specific evidence bits of a call site.  Full recovery
    /// additionally validates instruction addresses and section classes.
    bool isQualifiedPeThrowCallSite(const PeThrowCallSite &CallSite);

    /// Recover standard MSVC PE32+ ThrowInfo, CatchableTypeArray, CatchableType,
    /// and TypeDescriptor graphs.  The routine uses no project names, fixed RVAs,
    /// analyzer layout, or expected graph counts.  Unless a callee has a semantic
    /// _CxxThrowException symbol, its zero-rejection graph population must be both
    /// nontrivial and overwhelmingly larger than every competing callee family.
    PeThrowMetadata recoverPeThrowMetadata(const gtirb::Module &Module,
                                           const std::vector<PeThrowCallSite> &CallSites);

    const char *peThrowFieldKindName(PeThrowFieldKind Kind);
    const char *peThrowObjectKindName(PeThrowObjectKind Kind);

} // namespace ddisasm

#endif // DDISASM_PASSES_PETHROWMETADATA_H
