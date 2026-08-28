//===- PeRttiMetadata.h ---------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2026 GrammaTech, Inc.
//
//  This code is licensed under the GNU Affero General Public License,
//  version 3.  See the LICENSE.txt file in the project root.
//
//===----------------------------------------------------------------------===//

#ifndef DDISASM_PASSES_PERTTIMETADATA_H
#define DDISASM_PASSES_PERTTIMETADATA_H

#include <gtirb/gtirb.hpp>

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace ddisasm
{

/// The semantic role of an image-relative DWORD in the PE32+ form of
/// Microsoft's native C++ RTTI ABI.
enum class PeRttiRvaFieldKind
{
    CompleteObjectTypeDescriptor,
    CompleteObjectClassHierarchy,
    CompleteObjectSelf,
    ClassHierarchyBaseClassArray,
    BaseClassArrayEntry,
    BaseClassTypeDescriptor,
    BaseClassClassHierarchy
};

/// The semantic role of an absolute pointer covered by a PE DIR64 base
/// relocation.  Function pointers inside the vftable are validation evidence,
/// not RTTI fields, and are deliberately excluded.
enum class PeRttiDir64FieldKind
{
    VftableCompleteObjectLocator,
    TypeDescriptorVftable
};

enum class PeRttiObjectKind
{
    CompleteObjectLocator,
    ClassHierarchyDescriptor,
    BaseClassArray,
    BaseClassDescriptor,
    TypeDescriptor
};

struct PeRttiRvaField
{
    /// Address of the encoded image-relative DWORD.
    uint64_t Source{0};
    /// ImageBase + the encoded RVA.
    uint64_t Target{0};
    PeRttiRvaFieldKind Kind{PeRttiRvaFieldKind::CompleteObjectTypeDescriptor};
};

struct PeRttiDir64Field
{
    /// Address of the encoded absolute pointer and its DIR64 relocation.
    uint64_t Source{0};
    /// Absolute in-image pointer value stored at Source.
    uint64_t Target{0};
    PeRttiDir64FieldKind Kind{PeRttiDir64FieldKind::VftableCompleteObjectLocator};
};

/// One complete ABI object.  TypeDescriptorName is nonempty only for a
/// TypeDescriptor; keeping the name in the object makes independently parsed
/// class graphs agree on the complete variable-length extent before merging.
struct PeRttiObject
{
    uint64_t Begin{0};
    uint64_t End{0};
    PeRttiObjectKind Kind{PeRttiObjectKind::CompleteObjectLocator};
    std::string TypeDescriptorName;
};

/// Fail-closed result of PE32+ MSVC RTTI recovery.  The semantic vectors are
/// empty unless Accepted is true.  They are sorted by source/begin and contain
/// no duplicates or partially overlapping objects/fields.
///
/// Boundaries intentionally do not contain internal RVA-field addresses.  They
/// contain each whole object's Begin and End, every accepted vftable[-1] DIR64
/// slot and corresponding slot+8 vftable start, and each independently
/// validated TypeDescriptor pVFTable target.  This lets callers build one
/// DataBlock per ABI object instead of fragmenting an object into one block per
/// member.
struct PeRttiMetadata
{
    bool Accepted{false};
    std::vector<PeRttiRvaField> RvaFields;
    std::vector<PeRttiDir64Field> Dir64Fields;
    std::vector<PeRttiObject> Objects;
    std::vector<uint64_t> Boundaries;

    size_t Dir64Relocations{0};
    size_t CandidateVftables{0};
    size_t CandidateLocators{0};
    size_t AcceptedVftables{0};
    size_t AcceptedLocators{0};
    size_t RejectedLocators{0};

    size_t CompleteObjectLocators{0};
    size_t ClassHierarchyDescriptors{0};
    size_t BaseClassArrays{0};
    size_t BaseClassDescriptors{0};
    size_t TypeDescriptors{0};
    std::string Diagnostic;
};

/// Recover the PE32+ form of Microsoft's native C++ RTTI graph directly from
/// initialized image bytes and DIR64 relocation provenance.
///
/// A root is admitted only when a non-executable DIR64 slot is immediately
/// followed by a relocation-backed executable vftable entry and points to a
/// revision-1 CompleteObjectLocator whose 24-byte layout has an exact pSelf.
/// The complete COL -> CHD -> BCA -> BCD -> TypeDescriptor closure is then
/// validated atomically.  No symbol names, project addresses, analyzer types,
/// or expected population counts are used.
PeRttiMetadata recoverPeRttiMetadata(const gtirb::Module &Module);

const char *peRttiRvaFieldKindName(PeRttiRvaFieldKind Kind);
const char *peRttiDir64FieldKindName(PeRttiDir64FieldKind Kind);
const char *peRttiObjectKindName(PeRttiObjectKind Kind);

} // namespace ddisasm

#endif // DDISASM_PASSES_PERTTIMETADATA_H
