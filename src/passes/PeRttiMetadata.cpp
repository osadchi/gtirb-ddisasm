//===- PeRttiMetadata.cpp -------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2026 GrammaTech, Inc.
//
//  This code is licensed under the GNU Affero General Public License,
//  version 3.  See the LICENSE.txt file in the project root.
//
//===----------------------------------------------------------------------===//

#include "PeRttiMetadata.h"

#include "../AuxDataSchema.h"

#include <algorithm>
#include <iterator>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <tuple>
#include <utility>

namespace ddisasm
{
namespace
{

constexpr uint32_t ValidClassHierarchyAttributes = 0x7;
constexpr uint32_t ValidBaseClassAttributes = 0x7f;
constexpr uint32_t BaseClassHasHierarchy = 0x40;

constexpr uint32_t MaxBaseClassesPerHierarchy = 100000;
constexpr size_t MaxHierarchyDepth = 1024;
constexpr size_t MaxObjectsPerGraph = 1000000;
constexpr size_t MaxFieldsPerGraph = 2000000;
constexpr size_t MaxCombinedObjects = 5000000;
constexpr size_t MaxCombinedFields = 10000000;
constexpr size_t MaxCombinedBoundaries = 20000000;
constexpr size_t MaxDir64Relocations = 10000000;
constexpr size_t MaxCandidateLocators = 1000000;
constexpr size_t MaxTypeDescriptorName = 4096;

class ByteReader
{
  public:
    explicit ByteReader(const gtirb::Module &Module)
    {
        for(const gtirb::Section &Section : Module.sections())
        {
            for(const gtirb::ByteInterval &Interval : Section.byte_intervals())
            {
                if(!Interval.getAddress() || Interval.getInitializedSize() == 0)
                {
                    continue;
                }
                const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
                const uint64_t Size = Interval.getInitializedSize();
                if(Begin > std::numeric_limits<uint64_t>::max() - Size)
                {
                    Valid = false;
                    Diagnostic = "initialized byte interval overflows its address";
                    return;
                }
                Intervals.push_back(
                    {Begin, Begin + Size, Interval.rawBytes<const uint8_t>(),
                     Section.isFlagSet(gtirb::SectionFlag::Executable)});
            }
        }
        std::sort(Intervals.begin(), Intervals.end(),
                  [](const View &Left, const View &Right) {
                      return std::tie(Left.Begin, Left.End)
                             < std::tie(Right.Begin, Right.End);
                  });
        uint64_t RunningEnd = 0;
        bool HaveInterval = false;
        for(const View &Interval : Intervals)
        {
            if(HaveInterval && Interval.Begin < RunningEnd)
            {
                Valid = false;
                Diagnostic = "overlapping initialized byte intervals are ambiguous";
                return;
            }
            RunningEnd = Interval.End;
            HaveInterval = true;
        }
    }

    bool valid() const
    {
        return Valid;
    }

    const std::string &diagnostic() const
    {
        return Diagnostic;
    }

    std::optional<uint64_t> read(uint64_t Address, uint64_t Size) const
    {
        const View *Interval = find(Address, Size);
        if(!Interval || Size == 0 || Size > sizeof(uint64_t))
        {
            return std::nullopt;
        }
        const uint8_t *Bytes = Interval->Bytes + (Address - Interval->Begin);
        uint64_t Value = 0;
        for(uint64_t Index = 0; Index < Size; ++Index)
        {
            Value |= static_cast<uint64_t>(Bytes[Index]) << (8 * Index);
        }
        return Value;
    }

    bool mapped(uint64_t Address, uint64_t Size = 1) const
    {
        return find(Address, Size) != nullptr;
    }

    std::optional<bool> executable(uint64_t Address, uint64_t Size = 1) const
    {
        if(const View *Interval = find(Address, Size))
        {
            return Interval->Executable;
        }
        return std::nullopt;
    }

    /// Read one printable NUL-terminated string without crossing an initialized
    /// interval.  Limit includes the terminating NUL.
    std::optional<std::pair<std::string, uint64_t>>
    printableCString(uint64_t Address, size_t Limit) const
    {
        const View *Interval = find(Address, 1);
        if(!Interval || Interval->Executable || Limit == 0)
        {
            return std::nullopt;
        }
        const uint64_t Available = Interval->End - Address;
        const uint64_t Count = std::min<uint64_t>(Available, Limit);
        const uint8_t *Bytes = Interval->Bytes + (Address - Interval->Begin);
        std::string Value;
        for(uint64_t Index = 0; Index < Count; ++Index)
        {
            const uint8_t Byte = Bytes[Index];
            if(Byte == 0)
            {
                return std::make_pair(Value, Address + Index + 1);
            }
            if(Byte < 0x20 || Byte >= 0x7f)
            {
                return std::nullopt;
            }
            Value.push_back(static_cast<char>(Byte));
        }
        return std::nullopt;
    }

  private:
    struct View
    {
        uint64_t Begin;
        uint64_t End;
        const uint8_t *Bytes;
        bool Executable;
    };

    const View *find(uint64_t Address, uint64_t Size) const
    {
        if(!Valid || Size == 0
           || Address > std::numeric_limits<uint64_t>::max() - Size)
        {
            return nullptr;
        }
        auto It = std::upper_bound(
            Intervals.begin(), Intervals.end(), Address,
            [](uint64_t Value, const View &Interval) {
                return Value < Interval.Begin;
            });
        if(It == Intervals.begin())
        {
            return nullptr;
        }
        --It;
        return It->Begin <= Address && Address + Size <= It->End ? &*It : nullptr;
    }

    std::vector<View> Intervals;
    bool Valid{true};
    std::string Diagnostic;
};

/// Address-interval index for all PE DIR64 relocations, including relocations
/// that are not ultimately classified as RTTI fields.  Treating a relocation
/// as the complete eight-byte loader write prevents a DWORD RVA or an ABI
/// object from silently sharing the other half of an absolute pointer.
class Dir64RelocationIndex
{
  public:
    explicit Dir64RelocationIndex(const std::set<uint64_t> &Starts)
        : Starts(Starts)
    {
        std::optional<uint64_t> Previous;
        for(uint64_t Start : Starts)
        {
            if(Start > std::numeric_limits<uint64_t>::max() - 8)
            {
                Valid = false;
                Diagnostic = "DIR64 relocation extent overflows its address";
                return;
            }
            if(Previous && *Previous + 8 > Start)
            {
                Valid = false;
                Diagnostic = "overlapping DIR64 relocation extents are ambiguous";
                return;
            }
            Previous = Start;
        }
    }

    bool valid() const
    {
        return Valid;
    }

    const std::string &diagnostic() const
    {
        return Diagnostic;
    }

    bool contains(uint64_t Source) const
    {
        return Starts.count(Source) != 0;
    }

    bool overlaps(uint64_t Begin, uint64_t End) const
    {
        return unexpectedOverlap(Begin, End, std::nullopt, std::nullopt);
    }

    /// The interval contains one exact DIR64 field and no other overlapping
    /// relocation span.
    bool exactSlot(uint64_t Source) const
    {
        return Source <= std::numeric_limits<uint64_t>::max() - 8
               && contains(Source)
               && !unexpectedOverlap(Source, Source + 8, Source, std::nullopt);
    }

    /// A TypeDescriptor permits exactly its pVFTable relocation at Begin.
    bool exactTypeDescriptorHeader(uint64_t Begin, uint64_t End) const
    {
        return Begin < End && contains(Begin)
               && !unexpectedOverlap(Begin, End, Begin, std::nullopt);
    }

    /// A vftable seed consists of the locator pointer and the first function
    /// pointer, with no third relocation overlapping their sixteen bytes.
    bool exactSeedPair(uint64_t Anchor) const
    {
        return Anchor <= std::numeric_limits<uint64_t>::max() - 16
               && contains(Anchor) && contains(Anchor + 8)
               && !unexpectedOverlap(Anchor, Anchor + 16, Anchor, Anchor + 8);
    }

  private:
    bool unexpectedOverlap(uint64_t Begin, uint64_t End,
                           std::optional<uint64_t> Allowed1,
                           std::optional<uint64_t> Allowed2) const
    {
        if(Begin >= End)
        {
            return true;
        }
        auto It = Starts.lower_bound(Begin);
        if(It != Starts.begin())
        {
            const uint64_t Previous = *std::prev(It);
            const bool Allowed = (Allowed1 && Previous == *Allowed1)
                                 || (Allowed2 && Previous == *Allowed2);
            if(Previous + 8 > Begin && !Allowed)
            {
                return true;
            }
        }
        for(; It != Starts.end() && *It < End; ++It)
        {
            const bool Allowed = (Allowed1 && *It == *Allowed1)
                                 || (Allowed2 && *It == *Allowed2);
            if(!Allowed)
            {
                return true;
            }
        }
        return false;
    }

    const std::set<uint64_t> &Starts;
    bool Valid{true};
    std::string Diagnostic;
};

struct Graph
{
    std::map<uint64_t, PeRttiRvaField> RvaFields;
    std::map<uint64_t, PeRttiDir64Field> Dir64Fields;
    std::map<uint64_t, uint64_t> FieldWidths;
    std::map<uint64_t, PeRttiObject> Objects;
};

bool sameRvaField(const PeRttiRvaField &Left, const PeRttiRvaField &Right)
{
    return Left.Source == Right.Source && Left.Target == Right.Target
           && Left.Kind == Right.Kind;
}

bool sameDir64Field(const PeRttiDir64Field &Left,
                    const PeRttiDir64Field &Right)
{
    return Left.Source == Right.Source && Left.Target == Right.Target
           && Left.Kind == Right.Kind;
}

bool sameObject(const PeRttiObject &Left, const PeRttiObject &Right)
{
    return Left.Begin == Right.Begin && Left.End == Right.End
           && Left.Kind == Right.Kind
           && Left.TypeDescriptorName == Right.TypeDescriptorName;
}

template <class Item>
bool overlapsObjectRange(const std::map<uint64_t, Item> &Items, uint64_t Begin,
                         uint64_t End)
{
    auto Next = Items.lower_bound(Begin);
    if(Next != Items.end() && Next->first < End)
    {
        return true;
    }
    if(Next != Items.begin())
    {
        const auto Previous = std::prev(Next);
        if(Previous->second.End > Begin)
        {
            return true;
        }
    }
    return false;
}

bool fieldSpanAvailable(const Graph &Result, uint64_t Source, uint64_t Size)
{
    if(Size == 0 || Source > std::numeric_limits<uint64_t>::max() - Size)
    {
        return false;
    }
    const uint64_t End = Source + Size;
    auto Next = Result.FieldWidths.lower_bound(Source);
    if(Next != Result.FieldWidths.end() && Next->first < End)
    {
        return false;
    }
    if(Next != Result.FieldWidths.begin())
    {
        const auto Previous = std::prev(Next);
        if(Previous->first > std::numeric_limits<uint64_t>::max() - Previous->second
           || Previous->first + Previous->second > Source)
        {
            return false;
        }
    }
    return true;
}

bool insertRvaField(Graph &Result, const PeRttiRvaField &Field,
                    std::string &Error)
{
    if(auto Existing = Result.RvaFields.find(Field.Source);
       Existing != Result.RvaFields.end())
    {
        if(sameRvaField(Existing->second, Field))
        {
            return true;
        }
        Error = "RVA field has conflicting semantics";
        return false;
    }
    if(Result.Dir64Fields.count(Field.Source) != 0
       || !fieldSpanAvailable(Result, Field.Source, 4))
    {
        Error = "RVA field overlaps another semantic field";
        return false;
    }
    Result.RvaFields.emplace(Field.Source, Field);
    Result.FieldWidths.emplace(Field.Source, 4);
    if(Result.FieldWidths.size() > MaxFieldsPerGraph)
    {
        Error = "RTTI graph exceeds its field budget";
        return false;
    }
    return true;
}

bool insertDir64Field(Graph &Result, const PeRttiDir64Field &Field,
                      std::string &Error)
{
    if(auto Existing = Result.Dir64Fields.find(Field.Source);
       Existing != Result.Dir64Fields.end())
    {
        if(sameDir64Field(Existing->second, Field))
        {
            return true;
        }
        Error = "DIR64 field has conflicting semantics";
        return false;
    }
    if(Result.RvaFields.count(Field.Source) != 0
       || !fieldSpanAvailable(Result, Field.Source, 8))
    {
        Error = "DIR64 field overlaps another semantic field";
        return false;
    }
    Result.Dir64Fields.emplace(Field.Source, Field);
    Result.FieldWidths.emplace(Field.Source, 8);
    if(Result.FieldWidths.size() > MaxFieldsPerGraph)
    {
        Error = "RTTI graph exceeds its field budget";
        return false;
    }
    return true;
}

bool insertObject(Graph &Result, const PeRttiObject &Object, std::string &Error)
{
    if(auto Existing = Result.Objects.find(Object.Begin);
       Existing != Result.Objects.end())
    {
        if(sameObject(Existing->second, Object))
        {
            return true;
        }
        Error = "RTTI object has conflicting layouts";
        return false;
    }
    if(overlapsObjectRange(Result.Objects, Object.Begin, Object.End))
    {
        Error = "RTTI objects partially overlap";
        return false;
    }
    Result.Objects.emplace(Object.Begin, Object);
    if(Result.Objects.size() > MaxObjectsPerGraph)
    {
        Error = "RTTI graph exceeds its object budget";
        return false;
    }
    return true;
}

bool objectOverlaps(const Graph &Result, uint64_t Begin, uint64_t End)
{
    return overlapsObjectRange(Result.Objects, Begin, End);
}

bool seedSpansAvoidObjects(const Graph &Result, std::string &Error)
{
    for(const auto &[Source, Field] : Result.Dir64Fields)
    {
        if(Field.Kind != PeRttiDir64FieldKind::VftableCompleteObjectLocator)
        {
            continue;
        }
        // Include the first vftable entry: it was required as seed evidence and
        // cannot simultaneously be bytes of an RTTI ABI object.
        if(Source > std::numeric_limits<uint64_t>::max() - 16
           || objectOverlaps(Result, Source, Source + 16))
        {
            Error = "vftable seed overlaps an RTTI object";
            return false;
        }
    }
    return true;
}

struct BaseClassLayout
{
    uint32_t TypeDescriptor{0};
    uint32_t NumContainedBases{0};
    uint32_t Mdisp{0};
    uint32_t Pdisp{0};
    uint32_t Vdisp{0};
    uint32_t Attributes{0};
    uint32_t ClassHierarchy{0};
};

enum class ParseState
{
    Parsing,
    Parsed
};

class GraphParser
{
  public:
    GraphParser(const ByteReader &Reader,
                const Dir64RelocationIndex &Dir64Relocations,
                uint64_t ImageBase)
        : Reader(Reader), Dir64Relocations(Dir64Relocations),
          ImageBase(ImageBase)
    {
    }

    std::optional<Graph> parse(uint64_t CompleteObjectLocator)
    {
        Error.clear();
        Hierarchies.clear();
        BaseClassDescriptors.clear();
        Graph Candidate;
        uint32_t Rva;
        if(!vaToRva(CompleteObjectLocator, Rva))
        {
            Error = "CompleteObjectLocator is not a PE32+ image RVA";
            return std::nullopt;
        }
        if(!parseCompleteObjectLocator(Rva, Candidate))
        {
            return std::nullopt;
        }
        return Candidate;
    }

    std::optional<Graph> parseTypeDescriptorRoot(uint64_t Address)
    {
        Error.clear();
        Hierarchies.clear();
        BaseClassDescriptors.clear();
        Graph Candidate;
        uint32_t Rva;
        if(!vaToRva(Address, Rva))
        {
            Error = "TypeDescriptor is not a PE32+ image RVA";
            return std::nullopt;
        }
        if(!parseTypeDescriptor(Rva, Candidate))
        {
            return std::nullopt;
        }
        return Candidate;
    }

    const std::string &error() const
    {
        return Error;
    }

  private:
    bool vaToRva(uint64_t Address, uint32_t &Rva) const
    {
        if(Address < ImageBase
           || Address - ImageBase > std::numeric_limits<uint32_t>::max())
        {
            return false;
        }
        Rva = static_cast<uint32_t>(Address - ImageBase);
        return true;
    }

    bool rvaToVa(uint64_t Rva, uint64_t &Address) const
    {
        if(Rva > std::numeric_limits<uint32_t>::max()
           || ImageBase > std::numeric_limits<uint64_t>::max() - Rva)
        {
            return false;
        }
        Address = ImageBase + Rva;
        return true;
    }

    bool readRva(uint64_t Rva, uint64_t Size, uint64_t &Value) const
    {
        if(Size == 0 || Rva > std::numeric_limits<uint32_t>::max()
           || Size - 1 > std::numeric_limits<uint32_t>::max() - Rva)
        {
            return false;
        }
        uint64_t Address;
        if(!rvaToVa(Rva, Address))
        {
            return false;
        }
        if(const auto Item = Reader.read(Address, Size))
        {
            Value = *Item;
            return true;
        }
        return false;
    }

    bool addObject(uint64_t Rva, uint64_t Size, uint64_t Alignment,
                   PeRttiObjectKind Kind, const std::string &Name,
                   Graph &Result)
    {
        if(Rva == 0 || Size == 0 || Alignment == 0 || Rva % Alignment != 0
           || Rva > std::numeric_limits<uint32_t>::max()
           || Size > uint64_t{std::numeric_limits<uint32_t>::max()} + 1 - Rva)
        {
            return fail("invalid or unaligned RTTI object extent");
        }
        uint64_t Begin;
        if(!rvaToVa(Rva, Begin)
           || Begin > std::numeric_limits<uint64_t>::max() - Size)
        {
            return fail("RTTI object address overflows");
        }
        const uint64_t End = Begin + Size;
        const auto Executable = Reader.executable(Begin, Size);
        if(!Executable || *Executable)
        {
            return fail("RTTI object is not wholly initialized non-code");
        }
        if(Kind == PeRttiObjectKind::TypeDescriptor)
        {
            if(!Dir64Relocations.exactTypeDescriptorHeader(Begin, End))
            {
                return fail("TypeDescriptor has unexpected DIR64 relocation overlap");
            }
        }
        else if(Dir64Relocations.overlaps(Begin, End))
        {
            return fail("fixed-layout RTTI object overlaps a DIR64 relocation");
        }
        std::string InsertError;
        if(!insertObject(Result, PeRttiObject{Begin, End, Kind, Name}, InsertError))
        {
            return fail(InsertError);
        }
        return true;
    }

    bool rvaField(uint64_t SourceRva, PeRttiRvaFieldKind Kind,
                  Graph &Result, uint32_t &TargetRva)
    {
        if((SourceRva & 3) != 0)
        {
            return fail("unaligned RTTI RVA field");
        }
        uint64_t Raw;
        if(!readRva(SourceRva, 4, Raw))
        {
            return fail("truncated RTTI RVA field");
        }
        TargetRva = static_cast<uint32_t>(Raw);
        if(TargetRva == 0)
        {
            return fail("required RTTI RVA field is null");
        }
        uint64_t Source;
        uint64_t Target;
        if(!rvaToVa(SourceRva, Source) || !rvaToVa(TargetRva, Target))
        {
            return fail("RTTI RVA field address overflows");
        }
        if(Dir64Relocations.overlaps(Source, Source + 4))
        {
            return fail("RTTI RVA field overlaps a DIR64 relocation span");
        }
        const auto SourceClass = Reader.executable(Source, 4);
        const auto TargetClass = Reader.executable(Target);
        if(!SourceClass || *SourceClass || !TargetClass || *TargetClass)
        {
            return fail("RTTI RVA field is not wholly initialized non-code");
        }
        std::string InsertError;
        if(!insertRvaField(Result, PeRttiRvaField{Source, Target, Kind},
                           InsertError))
        {
            return fail(InsertError);
        }
        return true;
    }

    bool dir64Field(uint64_t Source, PeRttiDir64FieldKind Kind, Graph &Result,
                    uint64_t &Target)
    {
        if((Source & 7) != 0)
        {
            return fail("RTTI absolute field is not eight-byte aligned");
        }
        if(!Dir64Relocations.exactSlot(Source))
        {
            return fail("RTTI absolute field lacks exact DIR64 provenance");
        }
        const auto SourceClass = Reader.executable(Source, 8);
        const auto Raw = Reader.read(Source, 8);
        if(!SourceClass || *SourceClass || !Raw || *Raw == 0
           || !Reader.mapped(*Raw))
        {
            return fail("RTTI DIR64 field has an invalid mapped class or target");
        }
        Target = *Raw;
        std::string InsertError;
        if(!insertDir64Field(Result, PeRttiDir64Field{Source, Target, Kind},
                             InsertError))
        {
            return fail(InsertError);
        }
        return true;
    }

    bool validateVftableStart(uint64_t Address)
    {
        if((Address & 7) != 0)
        {
            return fail("TypeDescriptor pVFTable target is not eight-byte aligned");
        }
        const auto SlotClass = Reader.executable(Address, 8);
        if(!SlotClass || *SlotClass || !Dir64Relocations.exactSlot(Address))
        {
            return fail("TypeDescriptor pVFTable is not exact relocation-backed non-code data");
        }
        const auto FirstFunction = Reader.read(Address, 8);
        if(!FirstFunction || *FirstFunction == 0)
        {
            return fail("TypeDescriptor pVFTable has no first function pointer");
        }
        const auto FunctionClass = Reader.executable(*FirstFunction);
        if(!FunctionClass || !*FunctionClass)
        {
            return fail("TypeDescriptor pVFTable first slot does not target executable code");
        }
        return true;
    }

    bool parseCompleteObjectLocator(uint32_t Rva, Graph &Result)
    {
        if((Rva & 3) != 0)
        {
            return fail("CompleteObjectLocator is not DWORD-aligned");
        }
        if(!addObject(Rva, 24, 4,
                      PeRttiObjectKind::CompleteObjectLocator, {}, Result))
        {
            return false;
        }
        uint64_t Signature;
        uint64_t Ignored;
        if(!readRva(Rva, 4, Signature) || !readRva(uint64_t{Rva} + 4, 4, Ignored)
           || !readRva(uint64_t{Rva} + 8, 4, Ignored))
        {
            return fail("truncated CompleteObjectLocator header");
        }
        if(Signature != 1)
        {
            return fail("CompleteObjectLocator is not PE32+ revision 1");
        }

        uint32_t TypeDescriptorRva;
        uint32_t ClassHierarchyRva;
        uint32_t SelfRva;
        if(!rvaField(uint64_t{Rva} + 12,
                     PeRttiRvaFieldKind::CompleteObjectTypeDescriptor, Result,
                     TypeDescriptorRva)
           || !rvaField(uint64_t{Rva} + 16,
                        PeRttiRvaFieldKind::CompleteObjectClassHierarchy, Result,
                        ClassHierarchyRva)
           || !rvaField(uint64_t{Rva} + 20,
                        PeRttiRvaFieldKind::CompleteObjectSelf, Result, SelfRva))
        {
            return false;
        }
        if(SelfRva != Rva)
        {
            return fail("CompleteObjectLocator pSelf does not point to itself");
        }
        if((TypeDescriptorRva & 7) != 0)
        {
            return fail("COL TypeDescriptor target is not pointer-aligned");
        }
        if((ClassHierarchyRva & 3) != 0)
        {
            return fail("COL ClassHierarchyDescriptor target is not DWORD-aligned");
        }
        if(!parseTypeDescriptor(TypeDescriptorRva, Result)
           || !parseClassHierarchy(ClassHierarchyRva, TypeDescriptorRva, 0,
                                    Result, std::nullopt))
        {
            return false;
        }
        return true;
    }

    bool parseClassHierarchy(uint32_t Rva,
                             std::optional<uint32_t> ExpectedTypeDescriptor,
                             size_t Depth, Graph &Result,
                             std::optional<uint32_t> BackEdgeDescriptor)
    {
        if(Depth > MaxHierarchyDepth)
        {
            return fail("RTTI class-hierarchy recursion exceeds its budget");
        }
        if((Rva & 3) != 0)
        {
            return fail("ClassHierarchyDescriptor is not DWORD-aligned");
        }
        if(!addObject(Rva, 16, 4,
                      PeRttiObjectKind::ClassHierarchyDescriptor, {}, Result))
        {
            return false;
        }

        uint64_t Signature;
        uint64_t AttributesRaw;
        uint64_t CountRaw;
        if(!readRva(Rva, 4, Signature)
           || !readRva(uint64_t{Rva} + 4, 4, AttributesRaw)
           || !readRva(uint64_t{Rva} + 8, 4, CountRaw))
        {
            return fail("truncated ClassHierarchyDescriptor");
        }
        const uint32_t Attributes = static_cast<uint32_t>(AttributesRaw);
        const uint32_t Count = static_cast<uint32_t>(CountRaw);
        if(Signature != 0
           || (Attributes & ~ValidClassHierarchyAttributes) != 0)
        {
            return fail("ClassHierarchyDescriptor has an invalid signature or attributes");
        }
        if(Count == 0 || Count > MaxBaseClassesPerHierarchy)
        {
            return fail("ClassHierarchyDescriptor has an invalid base-class count");
        }

        uint32_t BaseClassArrayRva;
        if(!rvaField(uint64_t{Rva} + 12,
                     PeRttiRvaFieldKind::ClassHierarchyBaseClassArray, Result,
                     BaseClassArrayRva))
        {
            return false;
        }
        if((BaseClassArrayRva & 3) != 0)
        {
            return fail("BaseClassArray target is not DWORD-aligned");
        }

        if(const auto State = Hierarchies.find(Rva); State != Hierarchies.end())
        {
            if(State->second == ParseState::Parsing)
            {
                uint64_t SelfDescriptor;
                if(!BackEdgeDescriptor
                   || !readRva(BaseClassArrayRva, 4, SelfDescriptor)
                   || SelfDescriptor != *BackEdgeDescriptor)
                {
                    return fail("non-self back-edge into an active class hierarchy");
                }
                return validateSelfDescriptor(BaseClassArrayRva, Count, Rva,
                                              ExpectedTypeDescriptor);
            }
            return validateSelfDescriptor(BaseClassArrayRva, Count, Rva,
                                          ExpectedTypeDescriptor);
        }

        Hierarchies.emplace(Rva, ParseState::Parsing);
        if(!parseBaseClassArray(BaseClassArrayRva, Count, Rva,
                               ExpectedTypeDescriptor, Depth, Result))
        {
            return false;
        }
        Hierarchies[Rva] = ParseState::Parsed;
        return true;
    }

    bool parseBaseClassArray(uint32_t Rva, uint32_t Count,
                             uint32_t ClassHierarchyRva,
                             std::optional<uint32_t> ExpectedTypeDescriptor,
                             size_t Depth, Graph &Result)
    {
        const uint64_t Size = uint64_t{Count} * 4;
        if((Rva & 3) != 0)
        {
            return fail("BaseClassArray is not DWORD-aligned");
        }
        if(!addObject(Rva, Size, 4, PeRttiObjectKind::BaseClassArray, {}, Result))
        {
            return false;
        }
        // numContainedBases excludes the descriptor itself.  The inclusive
        // preorder subtree [Index, Index + numContainedBases] must be nested in
        // the nearest still-active parent interval.  Tracking exclusive ends
        // catches both a child escaping its parent and overlapping siblings.
        std::vector<uint32_t> ActiveEnds;
        for(uint32_t Index = 0; Index < Count; ++Index)
        {
            while(!ActiveEnds.empty() && ActiveEnds.back() == Index)
            {
                ActiveEnds.pop_back();
            }
            if(!ActiveEnds.empty() && ActiveEnds.back() < Index)
            {
                return fail("BaseClassArray preorder interval failed to close");
            }
            if(Index != 0 && ActiveEnds.empty())
            {
                return fail("BaseClassArray contains a second preorder root");
            }

            uint32_t DescriptorRva;
            if(!rvaField(uint64_t{Rva} + uint64_t{Index} * 4,
                         PeRttiRvaFieldKind::BaseClassArrayEntry, Result,
                         DescriptorRva))
            {
                return false;
            }
            if((DescriptorRva & 3) != 0)
            {
                return fail("BaseClassDescriptor target is not DWORD-aligned");
            }
            std::optional<uint32_t> DirectSelfHierarchy;
            if(Index == 0)
            {
                DirectSelfHierarchy = ClassHierarchyRva;
            }
            if(!parseBaseClassDescriptor(DescriptorRva, Depth, Result,
                                         DirectSelfHierarchy))
            {
                return false;
            }

            BaseClassLayout Layout;
            if(!readBaseClassLayout(DescriptorRva, Layout))
            {
                return false;
            }
            const uint64_t SubtreeEnd =
                uint64_t{Index} + uint64_t{Layout.NumContainedBases} + 1;
            if(SubtreeEnd > Count
               || (!ActiveEnds.empty() && SubtreeEnd > ActiveEnds.back()))
            {
                return fail("BaseClassDescriptor subtree exceeds its hierarchy");
            }
            if(Index == 0
               && !validateSelfLayout(Layout, Count, ClassHierarchyRva,
                                      ExpectedTypeDescriptor))
            {
                return false;
            }
            ActiveEnds.push_back(static_cast<uint32_t>(SubtreeEnd));
        }
        while(!ActiveEnds.empty() && ActiveEnds.back() == Count)
        {
            ActiveEnds.pop_back();
        }
        if(!ActiveEnds.empty())
        {
            return fail("BaseClassArray preorder intervals did not close");
        }
        return true;
    }

    bool readBaseClassLayout(uint32_t Rva, BaseClassLayout &Layout)
    {
        uint64_t Values[6];
        for(size_t Index = 0; Index < 6; ++Index)
        {
            if(!readRva(uint64_t{Rva} + Index * 4, 4, Values[Index]))
            {
                return fail("truncated BaseClassDescriptor");
            }
        }
        Layout.TypeDescriptor = static_cast<uint32_t>(Values[0]);
        Layout.NumContainedBases = static_cast<uint32_t>(Values[1]);
        Layout.Mdisp = static_cast<uint32_t>(Values[2]);
        Layout.Pdisp = static_cast<uint32_t>(Values[3]);
        Layout.Vdisp = static_cast<uint32_t>(Values[4]);
        Layout.Attributes = static_cast<uint32_t>(Values[5]);
        if((Layout.Attributes & ~ValidBaseClassAttributes) != 0)
        {
            return fail("BaseClassDescriptor has reserved attribute bits");
        }
        Layout.ClassHierarchy = 0;
        if(Layout.Attributes & BaseClassHasHierarchy)
        {
            uint64_t ClassHierarchyRaw;
            if(!readRva(uint64_t{Rva} + 24, 4, ClassHierarchyRaw))
            {
                return fail("truncated BaseClassDescriptor pCHD");
            }
            Layout.ClassHierarchy = static_cast<uint32_t>(ClassHierarchyRaw);
            if(Layout.ClassHierarchy == 0)
            {
                return fail("BaseClassDescriptor has a null flagged pCHD");
            }
        }
        return true;
    }

    bool parseBaseClassDescriptor(
        uint32_t Rva, size_t Depth, Graph &Result,
        std::optional<uint32_t> DirectSelfHierarchy)
    {
        BaseClassLayout Layout;
        if((Rva & 3) != 0)
        {
            return fail("BaseClassDescriptor is not DWORD-aligned");
        }
        if(!readBaseClassLayout(Rva, Layout))
        {
            return false;
        }
        const bool HasHierarchy =
            (Layout.Attributes & BaseClassHasHierarchy) != 0;
        if(!addObject(Rva, HasHierarchy ? 28 : 24, 4,
                      PeRttiObjectKind::BaseClassDescriptor, {}, Result))
        {
            return false;
        }

        uint32_t TypeDescriptorRva;
        if(!rvaField(Rva, PeRttiRvaFieldKind::BaseClassTypeDescriptor,
                     Result, TypeDescriptorRva))
        {
            return false;
        }
        if(TypeDescriptorRva != Layout.TypeDescriptor)
        {
            return fail("BCD TypeDescriptor field changed during parsing");
        }
        if((TypeDescriptorRva & 7) != 0)
        {
            return fail("BCD TypeDescriptor target is not pointer-aligned");
        }
        if(!parseTypeDescriptor(TypeDescriptorRva, Result))
        {
            return false;
        }

        if(HasHierarchy)
        {
            uint32_t ClassHierarchyRva;
            if(!rvaField(uint64_t{Rva} + 24,
                         PeRttiRvaFieldKind::BaseClassClassHierarchy, Result,
                         ClassHierarchyRva))
            {
                return false;
            }
            if(ClassHierarchyRva != Layout.ClassHierarchy)
            {
                return fail("BCD pCHD field changed during parsing");
            }
            if((ClassHierarchyRva & 3) != 0)
            {
                return fail("BCD ClassHierarchyDescriptor target is not DWORD-aligned");
            }
        }

        const auto [State, FirstVisit] =
            BaseClassDescriptors.emplace(Rva, ParseState::Parsing);
        (void)State;
        std::optional<uint32_t> BackEdgeDescriptor;
        if(DirectSelfHierarchy && HasHierarchy
           && Layout.ClassHierarchy == *DirectSelfHierarchy)
        {
            BackEdgeDescriptor = Rva;
        }
        if(HasHierarchy
           && !parseClassHierarchy(Layout.ClassHierarchy,
                                   Layout.TypeDescriptor, Depth + 1, Result,
                                   BackEdgeDescriptor))
        {
            return false;
        }
        if(FirstVisit)
        {
            BaseClassDescriptors[Rva] = ParseState::Parsed;
        }
        return true;
    }

    bool validateSelfDescriptor(
        uint32_t BaseClassArrayRva, uint32_t Count, uint32_t ClassHierarchyRva,
        std::optional<uint32_t> ExpectedTypeDescriptor)
    {
        uint64_t DescriptorRaw;
        if(!readRva(BaseClassArrayRva, 4, DescriptorRaw)
           || DescriptorRaw == 0
           || DescriptorRaw > std::numeric_limits<uint32_t>::max()
           || (DescriptorRaw & 3) != 0)
        {
            return fail("invalid self BaseClassDescriptor entry");
        }
        BaseClassLayout Layout;
        if(!readBaseClassLayout(static_cast<uint32_t>(DescriptorRaw), Layout))
        {
            return false;
        }
        return validateSelfLayout(Layout, Count, ClassHierarchyRva,
                                  ExpectedTypeDescriptor);
    }

    bool validateSelfLayout(
        const BaseClassLayout &Layout, uint32_t Count,
        uint32_t ClassHierarchyRva,
        std::optional<uint32_t> ExpectedTypeDescriptor)
    {
        if((Layout.Attributes & ~BaseClassHasHierarchy) != 0
           || Layout.NumContainedBases != Count - 1 || Layout.Mdisp != 0
           || Layout.Pdisp != std::numeric_limits<uint32_t>::max()
           || Layout.Vdisp != 0)
        {
            return fail("first BaseClassDescriptor is not the hierarchy self descriptor");
        }
        if(ExpectedTypeDescriptor
           && Layout.TypeDescriptor != *ExpectedTypeDescriptor)
        {
            return fail("COL TypeDescriptor disagrees with the hierarchy self descriptor");
        }
        if((Layout.Attributes & BaseClassHasHierarchy)
           && Layout.ClassHierarchy != ClassHierarchyRva)
        {
            return fail("self BaseClassDescriptor pCHD does not name its hierarchy");
        }
        return true;
    }

    bool parseTypeDescriptor(uint32_t Rva, Graph &Result)
    {
        uint64_t Address;
        if((Rva & 7) != 0)
        {
            return fail("TypeDescriptor is not pointer-aligned");
        }
        if(!rvaToVa(Rva, Address)
           || Address > std::numeric_limits<uint64_t>::max() - 16)
        {
            return fail("TypeDescriptor header address overflows");
        }
        const auto HeaderClass = Reader.executable(Address, 16);
        const auto Spare = Reader.read(Address + 8, 8);
        if(!HeaderClass || *HeaderClass || !Spare || *Spare != 0)
        {
            return fail("TypeDescriptor has an invalid header or spare pointer");
        }
        const auto Name =
            Reader.printableCString(Address + 16, MaxTypeDescriptorName);
        if(!Name || Name->first.empty() || Name->first.front() != '.')
        {
            return fail("TypeDescriptor has no bounded printable dotted name");
        }
        if(!addObject(Rva, Name->second - Address, 8,
                      PeRttiObjectKind::TypeDescriptor, Name->first, Result))
        {
            return false;
        }
        uint64_t Vftable;
        return dir64Field(Address,
                          PeRttiDir64FieldKind::TypeDescriptorVftable, Result,
                          Vftable)
               && validateVftableStart(Vftable);
    }

    bool fail(const char *Message)
    {
        if(Error.empty())
        {
            Error = Message;
        }
        return false;
    }

    bool fail(const std::string &Message)
    {
        if(Error.empty())
        {
            Error = Message;
        }
        return false;
    }

    const ByteReader &Reader;
    const Dir64RelocationIndex &Dir64Relocations;
    uint64_t ImageBase;
    std::map<uint32_t, ParseState> Hierarchies;
    std::map<uint32_t, ParseState> BaseClassDescriptors;
    std::string Error;
};

bool isVftableSeed(const ByteReader &Reader,
                   const Dir64RelocationIndex &Dir64Relocations,
                   uint64_t ImageBase, uint64_t Source,
                   uint64_t &CompleteObjectLocator)
{
    if((Source & 7) != 0
       || Source > std::numeric_limits<uint64_t>::max() - 16
       || !Dir64Relocations.exactSeedPair(Source))
    {
        return false;
    }
    const auto SourceClass = Reader.executable(Source, 16);
    const auto Locator = Reader.read(Source, 8);
    const auto FirstFunction = Reader.read(Source + 8, 8);
    if(!SourceClass || *SourceClass || !Locator || !FirstFunction
       || *Locator < ImageBase
       || *Locator - ImageBase > std::numeric_limits<uint32_t>::max())
    {
        return false;
    }
    const auto FirstFunctionClass = Reader.executable(*FirstFunction);
    const auto LocatorClass = Reader.executable(*Locator, 24);
    if(!FirstFunctionClass || !*FirstFunctionClass || !LocatorClass
       || *LocatorClass || ((*Locator - ImageBase) & 3) != 0)
    {
        return false;
    }
    const auto Signature = Reader.read(*Locator, 4);
    const auto Self = Reader.read(*Locator + 20, 4);
    if(!Signature || *Signature != 1 || !Self
       || *Self != *Locator - ImageBase)
    {
        return false;
    }
    CompleteObjectLocator = *Locator;
    return true;
}

bool graphCanMerge(const Graph &Destination, const Graph &Source,
                   std::string &Error)
{
    size_t NewFields = 0;
    size_t NewObjects = 0;
    for(const auto &[Address, Field] : Source.RvaFields)
    {
        if(const auto Existing = Destination.RvaFields.find(Address);
           Existing != Destination.RvaFields.end())
        {
            if(!sameRvaField(Existing->second, Field))
            {
                Error = "conflicting RVA fields across RTTI class graphs";
                return false;
            }
            continue;
        }
        if(Destination.Dir64Fields.count(Address) != 0
           || !fieldSpanAvailable(Destination, Address, 4))
        {
            Error = "overlapping fields across RTTI class graphs";
            return false;
        }
        ++NewFields;
    }
    for(const auto &[Address, Field] : Source.Dir64Fields)
    {
        if(const auto Existing = Destination.Dir64Fields.find(Address);
           Existing != Destination.Dir64Fields.end())
        {
            if(!sameDir64Field(Existing->second, Field))
            {
                Error = "conflicting DIR64 fields across RTTI class graphs";
                return false;
            }
            continue;
        }
        if(Destination.RvaFields.count(Address) != 0
           || !fieldSpanAvailable(Destination, Address, 8))
        {
            Error = "overlapping fields across RTTI class graphs";
            return false;
        }
        ++NewFields;
    }
    for(const auto &[Address, Object] : Source.Objects)
    {
        if(const auto Existing = Destination.Objects.find(Address);
           Existing != Destination.Objects.end())
        {
            if(!sameObject(Existing->second, Object))
            {
                Error = "conflicting objects across RTTI class graphs";
                return false;
            }
            continue;
        }
        if(overlapsObjectRange(Destination.Objects, Object.Begin, Object.End))
        {
            Error = "partially overlapping objects across RTTI class graphs";
            return false;
        }
        ++NewObjects;
    }

    for(const auto &[Address, Field] : Source.Dir64Fields)
    {
        (void)Address;
        if(Field.Kind == PeRttiDir64FieldKind::VftableCompleteObjectLocator
           && (Field.Source > std::numeric_limits<uint64_t>::max() - 16
               || objectOverlaps(Destination, Field.Source,
                                 Field.Source + 16)))
        {
            Error = "RTTI vftable seed overlaps an object from another graph";
            return false;
        }
    }
    for(const auto &[Address, Field] : Destination.Dir64Fields)
    {
        (void)Address;
        if(Field.Kind == PeRttiDir64FieldKind::VftableCompleteObjectLocator
           && (Field.Source > std::numeric_limits<uint64_t>::max() - 16
               || objectOverlaps(Source, Field.Source, Field.Source + 16)))
        {
            Error = "RTTI object overlaps a vftable seed from another graph";
            return false;
        }
    }
    if(Destination.FieldWidths.size() > MaxCombinedFields
       || NewFields > MaxCombinedFields - Destination.FieldWidths.size())
    {
        Error = "combined RTTI field population exceeds its budget";
        return false;
    }
    if(Destination.Objects.size() > MaxCombinedObjects
       || NewObjects > MaxCombinedObjects - Destination.Objects.size())
    {
        Error = "combined RTTI object population exceeds its budget";
        return false;
    }
    return true;
}

void mergeGraph(Graph &Destination, Graph &&Source)
{
    for(auto &[Address, Field] : Source.RvaFields)
    {
        if(Destination.RvaFields.count(Address) == 0)
        {
            Destination.RvaFields.emplace(Address, std::move(Field));
            Destination.FieldWidths.emplace(Address, 4);
        }
    }
    for(auto &[Address, Field] : Source.Dir64Fields)
    {
        if(Destination.Dir64Fields.count(Address) == 0)
        {
            Destination.Dir64Fields.emplace(Address, std::move(Field));
            Destination.FieldWidths.emplace(Address, 8);
        }
    }
    for(auto &[Address, Object] : Source.Objects)
    {
        if(Destination.Objects.count(Address) == 0)
        {
            Destination.Objects.emplace(Address, std::move(Object));
        }
    }
}

} // namespace

PeRttiMetadata recoverPeRttiMetadata(const gtirb::Module &Module)
{
    PeRttiMetadata Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        Result.Diagnostic = "RTTI recovery applies only to PE32+ x64 modules";
        return Result;
    }

    const auto *Relocations =
        Module.getAuxData<gtirb::schema::Relocations>();
    if(!Relocations)
    {
        Result.Diagnostic = "RTTI recovery requires PE base-relocation data";
        return Result;
    }
    std::set<uint64_t> Dir64Slots;
    for(const auto &[Address, Type, Name, Addend, SymbolIndex, Section,
                     RelocationType] : *Relocations)
    {
        (void)Name;
        (void)Addend;
        (void)SymbolIndex;
        (void)Section;
        (void)RelocationType;
        if(Type == "DIR64")
        {
            Dir64Slots.insert(Address);
        }
    }
    Result.Dir64Relocations = Dir64Slots.size();
    if(Dir64Slots.empty())
    {
        Result.Diagnostic = "PE image contains no DIR64 relocations";
        return Result;
    }
    if(Dir64Slots.size() > MaxDir64Relocations)
    {
        Result.Diagnostic = "PE DIR64 relocation population exceeds its budget";
        return Result;
    }
    Dir64RelocationIndex Dir64Relocations(Dir64Slots);
    if(!Dir64Relocations.valid())
    {
        Result.Diagnostic = Dir64Relocations.diagnostic();
        return Result;
    }

    ByteReader Reader(Module);
    if(!Reader.valid())
    {
        Result.Diagnostic = Reader.diagnostic();
        return Result;
    }
    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());

    std::map<uint64_t, std::vector<uint64_t>> AnchorsByLocator;
    for(uint64_t Source : Dir64Slots)
    {
        uint64_t Locator;
        if(isVftableSeed(Reader, Dir64Relocations, ImageBase, Source, Locator))
        {
            AnchorsByLocator[Locator].push_back(Source);
            ++Result.CandidateVftables;
        }
    }
    Result.CandidateLocators = AnchorsByLocator.size();
    if(AnchorsByLocator.empty())
    {
        Result.Diagnostic = "no relocation-proven PE32+ RTTI vftable roots found";
        return Result;
    }
    if(AnchorsByLocator.size() > MaxCandidateLocators)
    {
        Result.Diagnostic = "RTTI CompleteObjectLocator population exceeds its budget";
        return Result;
    }

    Graph Combined;
    std::string FirstRejection;
    for(const auto &[Locator, Anchors] : AnchorsByLocator)
    {
        GraphParser Parser(Reader, Dir64Relocations, ImageBase);
        auto Candidate = Parser.parse(Locator);
        if(!Candidate)
        {
            ++Result.RejectedLocators;
            if(FirstRejection.empty())
            {
                FirstRejection = Parser.error();
            }
            continue;
        }

        bool SeedFieldsValid = true;
        std::string CandidateError;
        for(uint64_t Anchor : Anchors)
        {
            if(!insertDir64Field(
                   *Candidate,
                   PeRttiDir64Field{
                       Anchor, Locator,
                       PeRttiDir64FieldKind::VftableCompleteObjectLocator},
                   CandidateError))
            {
                SeedFieldsValid = false;
                break;
            }
        }
        if(SeedFieldsValid)
        {
            SeedFieldsValid = seedSpansAvoidObjects(*Candidate, CandidateError);
        }
        if(!SeedFieldsValid)
        {
            ++Result.RejectedLocators;
            if(FirstRejection.empty())
            {
                FirstRejection = CandidateError;
            }
            continue;
        }
        if(!graphCanMerge(Combined, *Candidate, CandidateError))
        {
            Result.Diagnostic =
                "conflicting accepted RTTI class graphs: " + CandidateError;
            return Result;
        }

        mergeGraph(Combined, std::move(*Candidate));
        ++Result.AcceptedLocators;
        Result.AcceptedVftables += Anchors.size();
    }

    // A valid TypeDescriptor need not be reachable from a CompleteObjectLocator:
    // object files can retain descriptors for exception types or otherwise
    // unreferenced classes after their vftables and COLs are discarded.  Admit
    // those independent objects only through the same complete validation used
    // by a class graph: an exact DIR64 pVFTable field, zero spare pointer,
    // bounded dotted name, relocation-backed non-code type_info vftable, and an
    // executable first vftable entry.  Iterating relocation starts keeps this
    // discovery provenance-based rather than scanning arbitrary byte patterns.
    for(uint64_t Source : Dir64Slots)
    {
        GraphParser Parser(Reader, Dir64Relocations, ImageBase);
        auto Candidate = Parser.parseTypeDescriptorRoot(Source);
        if(!Candidate)
        {
            continue;
        }
        std::string CandidateError;
        if(!graphCanMerge(Combined, *Candidate, CandidateError))
        {
            Result.Diagnostic =
                "conflicting independent RTTI TypeDescriptor: "
                + CandidateError;
            return Result;
        }
        mergeGraph(Combined, std::move(*Candidate));
    }

    if(Result.AcceptedLocators == 0)
    {
        std::ostringstream Message;
        Message << "no complete PE32+ RTTI class graphs accepted";
        if(!FirstRejection.empty())
        {
            Message << ": first_error=" << FirstRejection;
        }
        Result.Diagnostic = Message.str();
        return Result;
    }

    if(Combined.Objects.size() > MaxCombinedBoundaries / 2
       || Combined.Dir64Fields.size()
              > (MaxCombinedBoundaries - Combined.Objects.size() * 2) / 2)
    {
        Result.Diagnostic =
            "combined RTTI boundary candidate population exceeds its budget";
        return Result;
    }
    std::set<uint64_t> Boundaries;
    for(const auto &[Address, Field] : Combined.Dir64Fields)
    {
        (void)Address;
        if(Field.Kind == PeRttiDir64FieldKind::VftableCompleteObjectLocator)
        {
            Boundaries.insert(Field.Source);
            Boundaries.insert(Field.Source + 8);
        }
        else if(Field.Kind == PeRttiDir64FieldKind::TypeDescriptorVftable)
        {
            Boundaries.insert(Field.Target);
        }
    }
    for(const auto &[Address, Object] : Combined.Objects)
    {
        (void)Address;
        Boundaries.insert(Object.Begin);
        Boundaries.insert(Object.End);
    }
    if(Boundaries.size() > MaxCombinedBoundaries)
    {
        Result.Diagnostic = "combined RTTI boundary population exceeds its budget";
        return Result;
    }

    Result.RvaFields.reserve(Combined.RvaFields.size());
    for(const auto &[Address, Field] : Combined.RvaFields)
    {
        (void)Address;
        Result.RvaFields.push_back(Field);
    }
    Result.Dir64Fields.reserve(Combined.Dir64Fields.size());
    for(const auto &[Address, Field] : Combined.Dir64Fields)
    {
        (void)Address;
        Result.Dir64Fields.push_back(Field);
    }
    Result.Objects.reserve(Combined.Objects.size());
    for(const auto &[Address, Object] : Combined.Objects)
    {
        (void)Address;
        Result.Objects.push_back(Object);
        switch(Object.Kind)
        {
        case PeRttiObjectKind::CompleteObjectLocator:
            ++Result.CompleteObjectLocators;
            break;
        case PeRttiObjectKind::ClassHierarchyDescriptor:
            ++Result.ClassHierarchyDescriptors;
            break;
        case PeRttiObjectKind::BaseClassArray:
            ++Result.BaseClassArrays;
            break;
        case PeRttiObjectKind::BaseClassDescriptor:
            ++Result.BaseClassDescriptors;
            break;
        case PeRttiObjectKind::TypeDescriptor:
            ++Result.TypeDescriptors;
            break;
        }
    }
    Result.Boundaries.assign(Boundaries.begin(), Boundaries.end());
    Result.Accepted = true;

    std::ostringstream Message;
    Message << "accepted PE32+ RTTI: vftables=" << Result.AcceptedVftables
            << " locators=" << Result.CompleteObjectLocators
            << " chd=" << Result.ClassHierarchyDescriptors
            << " bca=" << Result.BaseClassArrays
            << " bcd=" << Result.BaseClassDescriptors
            << " type_descriptors=" << Result.TypeDescriptors
            << " rva_fields=" << Result.RvaFields.size()
            << " dir64_fields=" << Result.Dir64Fields.size()
            << " rejected_locators=" << Result.RejectedLocators;
    if(!FirstRejection.empty())
    {
        Message << " first_rejection=" << FirstRejection;
    }
    Result.Diagnostic = Message.str();
    return Result;
}

const char *peRttiRvaFieldKindName(PeRttiRvaFieldKind Kind)
{
    switch(Kind)
    {
    case PeRttiRvaFieldKind::CompleteObjectTypeDescriptor:
        return "complete_object_type_descriptor";
    case PeRttiRvaFieldKind::CompleteObjectClassHierarchy:
        return "complete_object_class_hierarchy";
    case PeRttiRvaFieldKind::CompleteObjectSelf:
        return "complete_object_self";
    case PeRttiRvaFieldKind::ClassHierarchyBaseClassArray:
        return "class_hierarchy_base_class_array";
    case PeRttiRvaFieldKind::BaseClassArrayEntry:
        return "base_class_array_entry";
    case PeRttiRvaFieldKind::BaseClassTypeDescriptor:
        return "base_class_type_descriptor";
    case PeRttiRvaFieldKind::BaseClassClassHierarchy:
        return "base_class_class_hierarchy";
    }
    return "unknown";
}

const char *peRttiDir64FieldKindName(PeRttiDir64FieldKind Kind)
{
    switch(Kind)
    {
    case PeRttiDir64FieldKind::VftableCompleteObjectLocator:
        return "vftable_complete_object_locator";
    case PeRttiDir64FieldKind::TypeDescriptorVftable:
        return "type_descriptor_vftable";
    }
    return "unknown";
}

const char *peRttiObjectKindName(PeRttiObjectKind Kind)
{
    switch(Kind)
    {
    case PeRttiObjectKind::CompleteObjectLocator:
        return "complete_object_locator";
    case PeRttiObjectKind::ClassHierarchyDescriptor:
        return "class_hierarchy_descriptor";
    case PeRttiObjectKind::BaseClassArray:
        return "base_class_array";
    case PeRttiObjectKind::BaseClassDescriptor:
        return "base_class_descriptor";
    case PeRttiObjectKind::TypeDescriptor:
        return "type_descriptor";
    }
    return "unknown";
}

} // namespace ddisasm
