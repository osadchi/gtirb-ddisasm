//===- PeThrowMetadata.cpp -------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2026 GrammaTech, Inc.
//
//  This code is licensed under the GNU Affero General Public License,
//  version 3.  See the LICENSE.txt file in the project root.
//
//===----------------------------------------------------------------------===//

#include "PeThrowMetadata.h"

#include <algorithm>
#include <cctype>
#include <iomanip>
#include <iterator>
#include <limits>
#include <optional>
#include <sstream>
#include <tuple>
#include <utility>

#include "../AuxDataSchema.h"

namespace ddisasm
{
    namespace
    {

        constexpr uint32_t ValidThrowAttributes = 0x1f;
        constexpr uint32_t ValidCatchableProperties = 0x1f;
        constexpr uint32_t MaxCatchableTypes = 64;
        constexpr uint64_t MaxCallSites = 1000000;
        constexpr uint64_t MaxCandidateCallees = 4096;
        constexpr uint64_t MaxCandidateRoots = 100000;
        constexpr size_t MaxTypeDescriptorName = 256;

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
                        Intervals.push_back({Begin, Begin + Size,
                                             Interval.rawBytes<const uint8_t>(),
                                             Section.isFlagSet(gtirb::SectionFlag::Executable)});
                    }
                }
                std::sort(
                    Intervals.begin(), Intervals.end(), [](const View &Left, const View &Right)
                    { return std::tie(Left.Begin, Left.End) < std::tie(Right.Begin, Right.End); });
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
                    Value |= static_cast<uint64_t>(Bytes[Index]) << (Index * 8);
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

            /// Read a printable, NUL-terminated string without crossing one initialized
            /// interval.  Limit includes the terminating NUL.
            std::optional<std::pair<std::string, uint64_t>> printableCString(uint64_t Address,
                                                                             size_t Limit) const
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
                if(!Valid || Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
                {
                    return nullptr;
                }
                auto It = std::upper_bound(Intervals.begin(), Intervals.end(), Address,
                                           [](uint64_t Value, const View &Interval)
                                           { return Value < Interval.Begin; });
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

        struct Graph
        {
            std::map<uint64_t, PeThrowRvaField> Fields;
            std::map<uint64_t, PeThrowObject> Objects;
            std::map<uint64_t, PeThrowTypeDescriptor> TypeDescriptors;
        };

        bool sameField(const PeThrowRvaField &Left, const PeThrowRvaField &Right)
        {
            return Left.Source == Right.Source && Left.Target == Right.Target
                   && Left.Kind == Right.Kind && Left.CodeTarget == Right.CodeTarget;
        }

        bool sameObject(const PeThrowObject &Left, const PeThrowObject &Right)
        {
            return Left.Begin == Right.Begin && Left.End == Right.End && Left.Kind == Right.Kind;
        }

        bool sameTypeDescriptor(const PeThrowTypeDescriptor &Left,
                                const PeThrowTypeDescriptor &Right)
        {
            return Left.Address == Right.Address && Left.End == Right.End
                   && Left.Name == Right.Name;
        }

        template <class Item>
        bool overlapsRange(const std::map<uint64_t, Item> &Items, uint64_t Begin, uint64_t End)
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

        class GraphParser
        {
        public:
            GraphParser(const ByteReader &Reader, uint64_t ImageBase)
                : Reader(Reader), ImageBase(ImageBase)
            {
            }

            std::optional<Graph> parse(uint64_t ThrowInfoAddress)
            {
                Error.clear();
                Graph Candidate;
                if(ThrowInfoAddress < ImageBase
                   || ThrowInfoAddress - ImageBase > std::numeric_limits<uint32_t>::max())
                {
                    fail("ThrowInfo address is not a PE32+ image RVA");
                    return std::nullopt;
                }
                const uint32_t ThrowInfoRva = static_cast<uint32_t>(ThrowInfoAddress - ImageBase);
                if(!parseThrowInfo(ThrowInfoRva, Candidate))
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
                if(auto Item = Reader.read(Address, Size))
                {
                    Value = *Item;
                    return true;
                }
                return false;
            }

            bool addObject(uint64_t Rva, uint64_t Size, PeThrowObjectKind Kind, Graph &Result)
            {
                if(Rva == 0 || (Rva & 3) != 0 || Size == 0
                   || Rva > std::numeric_limits<uint32_t>::max()
                   || Size > uint64_t{std::numeric_limits<uint32_t>::max()} + 1 - Rva)
                {
                    return fail("invalid or unaligned metadata object extent");
                }
                uint64_t Begin;
                if(!rvaToVa(Rva, Begin)
                   || ImageBase > std::numeric_limits<uint64_t>::max() - (Rva + Size))
                {
                    return fail("metadata object address overflows");
                }
                const uint64_t End = ImageBase + Rva + Size;
                const auto Executable = Reader.executable(Begin, Size);
                if(!Executable || *Executable)
                {
                    return fail("metadata object is not wholly initialized non-code");
                }
                const PeThrowObject Item{Begin, End, Kind};
                if(auto Existing = Result.Objects.find(Begin); Existing != Result.Objects.end())
                {
                    return sameObject(Existing->second, Item)
                               ? true
                               : fail("metadata object has conflicting layouts");
                }
                if(overlapsRange(Result.Objects, Begin, End)
                   || overlapsRange(Result.TypeDescriptors, Begin, End))
                {
                    return fail("metadata objects partially overlap");
                }
                Result.Objects.emplace(Begin, Item);
                return true;
            }

            bool addTypeDescriptor(uint64_t Begin, uint64_t End, const std::string &Name,
                                   Graph &Result)
            {
                if(Begin == 0 || Begin >= End || (Begin & 7) != 0)
                {
                    return fail("invalid or unaligned TypeDescriptor extent");
                }
                const PeThrowTypeDescriptor Item{Begin, End, Name};
                if(auto Existing = Result.TypeDescriptors.find(Begin);
                   Existing != Result.TypeDescriptors.end())
                {
                    return sameTypeDescriptor(Existing->second, Item)
                               ? true
                               : fail("TypeDescriptor has conflicting layouts");
                }
                if(overlapsRange(Result.TypeDescriptors, Begin, End)
                   || overlapsRange(Result.Objects, Begin, End))
                {
                    return fail("TypeDescriptor objects partially overlap metadata");
                }
                Result.TypeDescriptors.emplace(Begin, Item);
                return true;
            }

            bool field(uint64_t SourceRva, PeThrowFieldKind Kind, bool CodeTarget, bool Required,
                       Graph &Result, uint32_t &TargetRva)
            {
                if((SourceRva & 3) != 0)
                {
                    return fail("unaligned ThrowInfo RVA field");
                }
                uint64_t Raw;
                if(!readRva(SourceRva, 4, Raw))
                {
                    return fail("truncated ThrowInfo RVA field");
                }
                TargetRva = static_cast<uint32_t>(Raw);
                uint64_t Source;
                if(!rvaToVa(SourceRva, Source))
                {
                    return fail("ThrowInfo RVA field source overflows");
                }
                const auto SourceClass = Reader.executable(Source, 4);
                if(!SourceClass || *SourceClass)
                {
                    return fail("ThrowInfo RVA source is not initialized non-code");
                }

                uint64_t Target = 0;
                if(TargetRva == 0)
                {
                    if(Required)
                    {
                        return fail("required ThrowInfo RVA field is null");
                    }
                }
                else
                {
                    if(!CodeTarget && (TargetRva & 3) != 0)
                    {
                        return fail("metadata RVA target is not DWORD-aligned");
                    }
                    if(!rvaToVa(TargetRva, Target))
                    {
                        return fail("ThrowInfo RVA target overflows");
                    }
                    const auto TargetClass = Reader.executable(Target);
                    if(!TargetClass || *TargetClass != CodeTarget)
                    {
                        return fail(CodeTarget ? "optional code RVA target is not executable"
                                               : "metadata RVA target is not initialized non-code");
                    }
                }

                const PeThrowRvaField Item{Source, Target, Kind, CodeTarget};
                auto [It, Inserted] = Result.Fields.emplace(Source, Item);
                if(!Inserted && !sameField(It->second, Item))
                {
                    return fail("ThrowInfo RVA field has conflicting semantics");
                }
                return true;
            }

            bool parseThrowInfo(uint32_t Rva, Graph &Result)
            {
                if(!addObject(Rva, 16, PeThrowObjectKind::ThrowInfo, Result))
                {
                    return false;
                }
                uint64_t Attributes;
                if(!readRva(Rva, 4, Attributes))
                {
                    return fail("truncated ThrowInfo attributes");
                }
                if((static_cast<uint32_t>(Attributes) & ~ValidThrowAttributes) != 0)
                {
                    return fail("ThrowInfo has reserved attribute bits");
                }

                uint32_t Ignored;
                if(!field(uint64_t{Rva} + 4, PeThrowFieldKind::ThrowUnwind, true, false, Result,
                          Ignored)
                   || !field(uint64_t{Rva} + 8, PeThrowFieldKind::ThrowForwardCompat, true, false,
                             Result, Ignored))
                {
                    return false;
                }
                uint32_t CatchableArrayRva;
                if(!field(uint64_t{Rva} + 12, PeThrowFieldKind::ThrowCatchableTypeArray, false,
                          true, Result, CatchableArrayRva))
                {
                    return false;
                }
                return parseCatchableTypeArray(CatchableArrayRva, Result);
            }

            bool parseCatchableTypeArray(uint32_t Rva, Graph &Result)
            {
                uint64_t RawCount;
                if(!readRva(Rva, 4, RawCount))
                {
                    return fail("truncated CatchableTypeArray count");
                }
                const uint32_t Count = static_cast<uint32_t>(RawCount);
                if(Count == 0 || Count > MaxCatchableTypes)
                {
                    return fail("invalid signed/unsigned CatchableTypeArray count");
                }
                const uint64_t Size = 4 + uint64_t{Count} * 4;
                if(!addObject(Rva, Size, PeThrowObjectKind::CatchableTypeArray, Result))
                {
                    return false;
                }
                for(uint32_t Index = 0; Index < Count; ++Index)
                {
                    uint32_t CatchableTypeRva;
                    if(!field(uint64_t{Rva} + 4 + uint64_t{Index} * 4,
                              PeThrowFieldKind::CatchableTypeArrayEntry, false, true, Result,
                              CatchableTypeRva)
                       || !parseCatchableType(CatchableTypeRva, Result))
                    {
                        return false;
                    }
                }
                return true;
            }

            bool parseCatchableType(uint32_t Rva, Graph &Result)
            {
                if(!addObject(Rva, 28, PeThrowObjectKind::CatchableType, Result))
                {
                    return false;
                }
                uint64_t Properties;
                if(!readRva(Rva, 4, Properties))
                {
                    return fail("truncated CatchableType properties");
                }
                if((static_cast<uint32_t>(Properties) & ~ValidCatchableProperties) != 0)
                {
                    return fail("CatchableType has reserved property bits");
                }
                uint32_t TypeDescriptorRva;
                if(!field(uint64_t{Rva} + 4, PeThrowFieldKind::CatchableTypeDescriptor, false, true,
                          Result, TypeDescriptorRva)
                   || !parseTypeDescriptor(TypeDescriptorRva, Result))
                {
                    return false;
                }
                uint32_t Ignored;
                return field(uint64_t{Rva} + 24, PeThrowFieldKind::CatchableTypeCopy, true, false,
                             Result, Ignored);
            }

            bool parseTypeDescriptor(uint32_t Rva, Graph &Result)
            {
                uint64_t Address;
                if((Rva & 7) != 0 || !rvaToVa(Rva, Address))
                {
                    return fail("TypeDescriptor is not pointer-aligned");
                }
                const auto HeaderClass = Reader.executable(Address, 16);
                const auto Vfptr = Reader.read(Address, 8);
                const auto Spare = Reader.read(Address + 8, 8);
                if(!HeaderClass || *HeaderClass || !Vfptr || !Spare)
                {
                    return fail("TypeDescriptor header is not initialized non-code");
                }
                if(*Vfptr == 0 || !Reader.mapped(*Vfptr))
                {
                    return fail("TypeDescriptor vfptr is null or unmapped");
                }
                if(*Spare != 0)
                {
                    return fail("TypeDescriptor spare pointer is nonzero");
                }
                if(Address > std::numeric_limits<uint64_t>::max() - 16)
                {
                    return fail("TypeDescriptor name address overflows");
                }
                const auto Name = Reader.printableCString(Address + 16, MaxTypeDescriptorName);
                if(!Name || Name->first.empty() || Name->first.front() != '.')
                {
                    return fail("TypeDescriptor has no bounded printable dotted name");
                }
                return addTypeDescriptor(Address, Name->second, Name->first, Result);
            }

            bool fail(const char *Message)
            {
                if(Error.empty())
                {
                    Error = Message;
                }
                return false;
            }

            const ByteReader &Reader;
            uint64_t ImageBase;
            std::string Error;
        };

        bool insertObject(Graph &Destination, const PeThrowObject &Object, std::string &Error)
        {
            if(auto Existing = Destination.Objects.find(Object.Begin);
               Existing != Destination.Objects.end())
            {
                if(sameObject(Existing->second, Object))
                {
                    return true;
                }
                Error = "conflicting objects across ThrowInfo graphs";
                return false;
            }
            if(overlapsRange(Destination.Objects, Object.Begin, Object.End)
               || overlapsRange(Destination.TypeDescriptors, Object.Begin, Object.End))
            {
                Error = "partially overlapping objects across ThrowInfo graphs";
                return false;
            }
            Destination.Objects.emplace(Object.Begin, Object);
            return true;
        }

        bool insertTypeDescriptor(Graph &Destination, const PeThrowTypeDescriptor &Descriptor,
                                  std::string &Error)
        {
            if(auto Existing = Destination.TypeDescriptors.find(Descriptor.Address);
               Existing != Destination.TypeDescriptors.end())
            {
                if(sameTypeDescriptor(Existing->second, Descriptor))
                {
                    return true;
                }
                Error = "conflicting TypeDescriptors across ThrowInfo graphs";
                return false;
            }
            if(overlapsRange(Destination.TypeDescriptors, Descriptor.Address, Descriptor.End)
               || overlapsRange(Destination.Objects, Descriptor.Address, Descriptor.End))
            {
                Error = "partially overlapping TypeDescriptors across graphs";
                return false;
            }
            Destination.TypeDescriptors.emplace(Descriptor.Address, Descriptor);
            return true;
        }

        bool mergeGraph(Graph &Destination, const Graph &Source, std::string &Error)
        {
            for(const auto &[Address, Field] : Source.Fields)
            {
                (void)Address;
                auto [It, Inserted] = Destination.Fields.emplace(Field.Source, Field);
                if(!Inserted && !sameField(It->second, Field))
                {
                    Error = "conflicting RVA fields across ThrowInfo graphs";
                    return false;
                }
            }
            for(const auto &[Address, Object] : Source.Objects)
            {
                (void)Address;
                if(!insertObject(Destination, Object, Error))
                {
                    return false;
                }
            }
            for(const auto &[Address, Descriptor] : Source.TypeDescriptors)
            {
                (void)Address;
                if(!insertTypeDescriptor(Destination, Descriptor, Error))
                {
                    return false;
                }
            }
            return true;
        }

        bool sameCallSite(const PeThrowCallSite &Left, const PeThrowCallSite &Right)
        {
            return Left.Call == Right.Call && Left.Callee == Right.Callee
                   && Left.LastRdxDefinition == Right.LastRdxDefinition
                   && Left.ThrowInfo == Right.ThrowInfo
                   && Left.RdxDefinitionKind == Right.RdxDefinitionKind
                   && Left.DirectCall == Right.DirectCall
                   && Left.InterveningCall == Right.InterveningCall
                   && Left.InterveningRdxWrite == Right.InterveningRdxWrite;
        }

        bool symbolNamesThrowHelper(const gtirb::Module &Module, uint64_t Address)
        {
            for(const gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(Address)))
            {
                std::string Name = Symbol.getName();
                std::transform(Name.begin(), Name.end(), Name.begin(), [](unsigned char Character)
                               { return static_cast<char>(std::tolower(Character)); });
                if(Name.find("cxxthrowexception") != std::string::npos)
                {
                    return true;
                }
            }
            return false;
        }

        struct Candidate
        {
            uint64_t Callee{0};
            bool Named{false};
            std::map<uint64_t, Graph> Graphs;
            size_t Rejected{0};
            std::string FirstError;
        };

        struct IntervalLocation
        {
            gtirb::ByteInterval *Interval{nullptr};
            uint64_t Offset{0};
        };

        std::optional<IntervalLocation> findInitializedNonCodeInterval(gtirb::Module &Module,
                                                                       uint64_t Address,
                                                                       uint64_t Size,
                                                                       std::string &Error)
        {
            if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
            {
                Error = "symbolic-expression source extent overflows";
                return std::nullopt;
            }
            std::optional<IntervalLocation> Result;
            for(gtirb::Section &Section : Module.sections())
            {
                for(gtirb::ByteInterval &Interval : Section.byte_intervals())
                {
                    if(!Interval.getAddress())
                    {
                        continue;
                    }
                    const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
                    const uint64_t InitializedSize = Interval.getInitializedSize();
                    if(Begin > std::numeric_limits<uint64_t>::max() - InitializedSize
                       || Address < Begin || Address + Size > Begin + InitializedSize)
                    {
                        continue;
                    }
                    if(Section.isFlagSet(gtirb::SectionFlag::Executable))
                    {
                        Error = "symbolic-expression source lies in executable bytes";
                        return std::nullopt;
                    }
                    if(Result)
                    {
                        Error = "symbolic-expression source lies in overlapping intervals";
                        return std::nullopt;
                    }
                    Result = IntervalLocation{&Interval, Address - Begin};
                }
            }
            if(!Result)
            {
                Error = "symbolic-expression source is not wholly initialized";
            }
            return Result;
        }

        gtirb::Symbol *findImageBaseProxy(gtirb::Module &Module)
        {
            gtirb::Symbol *Result = nullptr;
            for(gtirb::Symbol &Symbol : Module.findSymbols("__ImageBase"))
            {
                if(!Symbol.getReferent<gtirb::ProxyBlock>())
                {
                    continue;
                }
                if(Result)
                {
                    return nullptr;
                }
                Result = &Symbol;
            }
            return Result;
        }

        std::vector<gtirb::Symbol *> exactSymbols(gtirb::Module &Module, uint64_t Address)
        {
            std::vector<gtirb::Symbol *> Result;
            for(gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(Address)))
            {
                const auto SymbolAddress = Symbol.getAddress();
                if(SymbolAddress && static_cast<uint64_t>(*SymbolAddress) == Address)
                {
                    Result.push_back(&Symbol);
                }
            }
            std::sort(Result.begin(), Result.end(),
                      [Address](const gtirb::Symbol *Left, const gtirb::Symbol *Right)
                      {
                          const std::string Preferred = peThrowLocalLabel(Address);
                          const bool LeftPreferred = Left->getName() == Preferred;
                          const bool RightPreferred = Right->getName() == Preferred;
                          if(LeftPreferred != RightPreferred)
                          {
                              return LeftPreferred;
                          }
                          return Left->getName() < Right->getName();
                      });
            return Result;
        }

        bool labelNameAvailable(gtirb::Module &Module, uint64_t Address)
        {
            const std::string Name = peThrowLocalLabel(Address);
            for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
            {
                const auto ExistingAddress = Symbol.getAddress();
                if(!ExistingAddress || static_cast<uint64_t>(*ExistingAddress) != Address)
                {
                    return false;
                }
            }
            return true;
        }

        bool isExpectedExpression(const gtirb::SymbolicExpression &Expression, uint64_t Target,
                                  const gtirb::Symbol *ImageBaseSymbol)
        {
            const auto *Value = std::get_if<gtirb::SymAddrAddr>(&Expression);
            if(!Value || Value->Scale != 1 || !Value->Attributes.empty()
               || !Value->Sym1 || !Value->Sym2 || Value->Sym2 != ImageBaseSymbol)
            {
                return false;
            }
            const auto TargetAddress = Value->Sym1->getAddress();
            if(!TargetAddress)
            {
                return false;
            }
            const int64_t Resolved =
                static_cast<int64_t>(static_cast<uint64_t>(*TargetAddress)) + Value->Offset;
            return Resolved >= 0 && static_cast<uint64_t>(Resolved) == Target;
        }

        struct ExpressionAnchor
        {
            gtirb::Symbol *Symbol{nullptr};
            int64_t Offset{0};
        };

        struct ExpressionPlan
        {
            const PeThrowRvaField *Field{nullptr};
            gtirb::ByteInterval *Interval{nullptr};
            uint64_t Offset{0};
            gtirb::Offset Key;
            bool Existing{false};
        };

    } // namespace

    bool isQualifiedPeThrowCallSite(const PeThrowCallSite &CallSite)
    {
        return CallSite.DirectCall
               && CallSite.RdxDefinitionKind == PeThrowRdxDefinitionKind::ImageAddressLea
               && !CallSite.InterveningCall && !CallSite.InterveningRdxWrite;
    }

    PeThrowMetadata recoverPeThrowMetadata(const gtirb::Module &Module,
                                           const std::vector<PeThrowCallSite> &CallSites)
    {
        PeThrowMetadata Result;
        Result.CallSites = CallSites.size();
        if(Module.getFileFormat() != gtirb::FileFormat::PE || Module.getISA() != gtirb::ISA::X64)
        {
            Result.Diagnostic = "ThrowInfo recovery applies only to PE32+ x64 modules";
            return Result;
        }
        if(CallSites.size() > MaxCallSites)
        {
            Result.Diagnostic = "ThrowInfo call-site evidence exceeds its budget";
            return Result;
        }

        const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
        ByteReader Reader(Module);
        if(!Reader.valid())
        {
            Result.Diagnostic = Reader.diagnostic();
            return Result;
        }

        std::map<uint64_t, PeThrowCallSite> UniqueCalls;
        for(const PeThrowCallSite &CallSite : CallSites)
        {
            auto [It, Inserted] = UniqueCalls.emplace(CallSite.Call, CallSite);
            if(!Inserted && !sameCallSite(It->second, CallSite))
            {
                Result.Diagnostic = "conflicting ThrowInfo evidence for one call instruction";
                return Result;
            }
            if(isQualifiedPeThrowCallSite(CallSite))
            {
                ++Result.QualifiedCallSites;
            }
        }

        std::map<uint64_t, std::set<uint64_t>> RootsByCallee;
        for(const auto &[CallAddress, CallSite] : UniqueCalls)
        {
            (void)CallAddress;
            if(!isQualifiedPeThrowCallSite(CallSite))
            {
                continue;
            }
            const auto CallClass = Reader.executable(CallSite.Call);
            const auto CalleeClass = Reader.executable(CallSite.Callee);
            const auto DefinitionClass = Reader.executable(CallSite.LastRdxDefinition);
            const auto RootClass = Reader.executable(CallSite.ThrowInfo);
            if(CallSite.Call == 0 || CallSite.Callee == 0 || CallSite.LastRdxDefinition == 0
               || CallSite.ThrowInfo == 0 || CallSite.LastRdxDefinition >= CallSite.Call
               || (CallSite.ThrowInfo & 3) != 0 || !CallClass || !*CallClass || !CalleeClass
               || !*CalleeClass || !DefinitionClass || !*DefinitionClass || !RootClass
               || *RootClass)
            {
                Result.Diagnostic = "qualified ThrowInfo call evidence has invalid mapped classes";
                return Result;
            }
            RootsByCallee[CallSite.Callee].insert(CallSite.ThrowInfo);
        }
        Result.CandidateCallees = RootsByCallee.size();
        if(RootsByCallee.empty())
        {
            Result.Diagnostic = "no exact last-definition ThrowInfo call roots";
            return Result;
        }
        if(RootsByCallee.size() > MaxCandidateCallees)
        {
            Result.Diagnostic = "ThrowInfo callee-family count exceeds its budget";
            return Result;
        }
        for(const auto &[Callee, Roots] : RootsByCallee)
        {
            (void)Callee;
            Result.CandidateRoots += Roots.size();
            if(Result.CandidateRoots > MaxCandidateRoots)
            {
                Result.Diagnostic = "ThrowInfo candidate-root count exceeds its budget";
                return Result;
            }
        }

        GraphParser Parser(Reader, ImageBase);
        std::vector<Candidate> Candidates;
        Candidates.reserve(RootsByCallee.size());
        for(const auto &[Callee, Roots] : RootsByCallee)
        {
            Candidate Item;
            Item.Callee = Callee;
            Item.Named = symbolNamesThrowHelper(Module, Callee);
            for(uint64_t Root : Roots)
            {
                if(auto Parsed = Parser.parse(Root))
                {
                    Item.Graphs.emplace(Root, std::move(*Parsed));
                }
                else
                {
                    ++Item.Rejected;
                    if(Item.FirstError.empty())
                    {
                        Item.FirstError = Parser.error();
                    }
                }
            }
            Candidates.push_back(std::move(Item));
        }
        std::sort(Candidates.begin(), Candidates.end(),
                  [](const Candidate &Left, const Candidate &Right)
                  {
                      if(Left.Graphs.size() != Right.Graphs.size())
                      {
                          return Left.Graphs.size() > Right.Graphs.size();
                      }
                      if(Left.Rejected != Right.Rejected)
                      {
                          return Left.Rejected < Right.Rejected;
                      }
                      return Left.Callee < Right.Callee;
                  });

        std::vector<const Candidate *> NamedCandidates;
        for(const Candidate &CandidateItem : Candidates)
        {
            if(CandidateItem.Named)
            {
                NamedCandidates.push_back(&CandidateItem);
            }
        }
        if(NamedCandidates.size() > 1)
        {
            Result.Diagnostic = "multiple direct callees are named _CxxThrowException";
            return Result;
        }

        const Candidate *Best = nullptr;
        if(!NamedCandidates.empty())
        {
            Best = NamedCandidates.front();
        }
        else if(!Candidates.empty())
        {
            Best = &Candidates.front();
        }
        if(!Best || Best->Graphs.empty())
        {
            Result.Diagnostic = "no valid ThrowInfo graphs found";
            return Result;
        }
        size_t RunnerUp = 0;
        for(const Candidate &CandidateItem : Candidates)
        {
            if(&CandidateItem != Best)
            {
                RunnerUp = std::max(RunnerUp, CandidateItem.Graphs.size());
            }
        }
        Result.Callee = Best->Callee;
        Result.ThrowInfoGraphs = Best->Graphs.size();
        Result.RejectedGraphs = Best->Rejected;
        Result.RunnerUpGraphs = RunnerUp;
        const bool Dominant =
            Best->Graphs.size() >= 4 && (RunnerUp == 0 || Best->Graphs.size() / 8 >= RunnerUp);
        if(Best->Rejected != 0 || (!Best->Named && !Dominant))
        {
            std::ostringstream Message;
            Message << "ambiguous ThrowInfo callee family: best=" << Best->Graphs.size()
                    << " rejected=" << Best->Rejected << " runner_up=" << RunnerUp;
            if(!Best->FirstError.empty())
            {
                Message << " first_error=" << Best->FirstError;
            }
            Result.Diagnostic = Message.str();
            return Result;
        }

        Graph Combined;
        std::string MergeError;
        for(const auto &[Root, GraphItem] : Best->Graphs)
        {
            (void)Root;
            if(!mergeGraph(Combined, GraphItem, MergeError))
            {
                Result.Diagnostic = MergeError;
                return Result;
            }
        }

        Result.Accepted = true;
        Result.Fields.reserve(Combined.Fields.size());
        for(const auto &[Address, Field] : Combined.Fields)
        {
            (void)Address;
            Result.Fields.push_back(Field);
        }
        Result.Objects.reserve(Combined.Objects.size());
        for(const auto &[Address, Object] : Combined.Objects)
        {
            (void)Address;
            Result.Objects.push_back(Object);
        }
        Result.TypeDescriptors.reserve(Combined.TypeDescriptors.size());
        for(const auto &[Address, Descriptor] : Combined.TypeDescriptors)
        {
            (void)Address;
            Result.TypeDescriptors.push_back(Descriptor);
        }
        std::ostringstream Message;
        Message << "accepted ThrowInfo callee at 0x" << std::hex << Result.Callee << std::dec
                << ": graphs=" << Result.ThrowInfoGraphs << " fields=" << Result.Fields.size()
                << " objects=" << Result.Objects.size()
                << " type_descriptors=" << Result.TypeDescriptors.size();
        Result.Diagnostic = Message.str();
        return Result;
    }

    std::string peThrowLocalLabel(uint64_t Address)
    {
        std::ostringstream Name;
        Name << "$L_" << std::hex << std::nouppercase << Address;
        return Name.str();
    }

    PeThrowIntegrationStats addPeThrowMetadata(
        gtirb::Context &Context, gtirb::Module &Module, const PeThrowMetadata &Metadata,
        std::set<gtirb::Addr> &DataBoundaries,
        std::map<gtirb::Offset, uint64_t> &SymbolicExpressionSizes)
    {
        PeThrowIntegrationStats Stats;
        if(!Metadata.Accepted)
        {
            Stats.Diagnostic = "ThrowInfo metadata was not accepted";
            return Stats;
        }
        if(Module.getFileFormat() != gtirb::FileFormat::PE || Module.getISA() != gtirb::ISA::X64)
        {
            Stats.Diagnostic = "ThrowInfo integration requires PE32+ x64";
            return Stats;
        }

        gtirb::Symbol *ImageBaseSymbol = findImageBaseProxy(Module);
        if(!ImageBaseSymbol)
        {
            Stats.Diagnostic = "ThrowInfo integration requires one __ImageBase proxy symbol";
            return Stats;
        }

        // ThrowInfo recovery is deliberately expression-only. The parser's
        // object extents validate the graph, but publishing every object/field
        // as a DataBlock boundary or source symbol changes interval scheduling
        // and creates large, unnecessary geometry deltas.
        (void)DataBoundaries;
        std::set<uint64_t> Targets;
        for(const PeThrowRvaField &Field : Metadata.Fields)
        {
            if(Field.Target != 0)
                Targets.insert(Field.Target);
        }
        Stats.BoundaryCandidates = 0;

        const auto *ExistingSizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        std::vector<ExpressionPlan> Plans;
        Plans.reserve(Metadata.Fields.size());
        for(const PeThrowRvaField &Field : Metadata.Fields)
        {
            if(Field.Target == 0)
            {
                continue;
            }
            std::string Error;
            const auto Location = findInitializedNonCodeInterval(Module, Field.Source, 4, Error);
            if(!Location)
            {
                Stats.Diagnostic = Error;
                return Stats;
            }
            const gtirb::Offset Key(Location->Interval->getUUID(), Location->Offset);
            bool Existing = false;
            size_t ExpressionCount = 0;
            for(auto Expression :
                Location->Interval->findSymbolicExpressionsAtOffset(Location->Offset))
            {
                ++ExpressionCount;
                if(!isExpectedExpression(Expression.getSymbolicExpression(), Field.Target,
                                         ImageBaseSymbol))
                {
                    Stats.Diagnostic = "ThrowInfo source has a conflicting symbolic expression";
                    return Stats;
                }
                Existing = true;
            }
            if(ExpressionCount > 1)
            {
                Stats.Diagnostic = "ThrowInfo source has multiple symbolic expressions";
                return Stats;
            }
            if(ExistingSizes)
            {
                if(auto Size = ExistingSizes->find(Key);
                   Size != ExistingSizes->end() && Size->second != 4)
                {
                    Stats.Diagnostic = "existing ThrowInfo symbolic expression is not four bytes";
                    return Stats;
                }
            }
            if(auto Size = SymbolicExpressionSizes.find(Key);
               Size != SymbolicExpressionSizes.end() && Size->second != 4)
            {
                Stats.Diagnostic = "planned ThrowInfo symbolic expression size conflicts";
                return Stats;
            }
            Plans.push_back(
                ExpressionPlan{&Field, Location->Interval, Location->Offset, Key, Existing});
        }

        struct AddressedSymbol
        {
            uint64_t Address{0};
            gtirb::Symbol *Symbol{nullptr};
        };
        const auto SymbolRank = [](const std::string &Name) {
            if(Name.rfind(".L_", 0) == 0)
                return 0;
            if(Name.rfind("FUN_", 0) == 0)
                return 1;
            if(Name.rfind("PD_", 0) == 0)
                return 2;
            if(Name.rfind("$L_", 0) == 0)
                return 3;
            return 4;
        };
        std::map<gtirb::UUID, std::vector<AddressedSymbol>> SymbolsBySection;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            if(Symbol.getAtEnd() || !Symbol.getAddress())
                continue;
            gtirb::Section *Owner = nullptr;
            bool Ambiguous = false;
            for(gtirb::Section &Section : Module.findSectionsOn(*Symbol.getAddress()))
            {
                if(Owner && Owner != &Section)
                    Ambiguous = true;
                else
                    Owner = &Section;
            }
            if(Owner && !Ambiguous)
            {
                SymbolsBySection[Owner->getUUID()].push_back(
                    {static_cast<uint64_t>(*Symbol.getAddress()), &Symbol});
            }
        }
        for(auto &[Section, Symbols] : SymbolsBySection)
        {
            std::sort(Symbols.begin(), Symbols.end(), [&](const AddressedSymbol &Left,
                                                          const AddressedSymbol &Right) {
                if(Left.Address != Right.Address)
                    return Left.Address < Right.Address;
                const int LeftRank = SymbolRank(Left.Symbol->getName());
                const int RightRank = SymbolRank(Right.Symbol->getName());
                if(LeftRank != RightRank)
                    return LeftRank < RightRank;
                return Left.Symbol->getName() < Right.Symbol->getName();
            });
        }

        const auto PrecedingAnchor = [&](uint64_t Target)
            -> std::optional<ExpressionAnchor> {
            gtirb::Section *Owner = nullptr;
            bool Ambiguous = false;
            for(gtirb::Section &Section : Module.findSectionsOn(gtirb::Addr(Target)))
            {
                if(Owner && Owner != &Section)
                    Ambiguous = true;
                else
                    Owner = &Section;
            }
            if(!Owner || Ambiguous)
                return std::nullopt;
            auto Found = SymbolsBySection.find(Owner->getUUID());
            if(Found == SymbolsBySection.end())
                return std::nullopt;
            auto It = std::lower_bound(
                Found->second.begin(), Found->second.end(), Target,
                [](const AddressedSymbol &Candidate, uint64_t Address) {
                    return Candidate.Address < Address;
                });
            if(It == Found->second.begin())
                return std::nullopt;
            const uint64_t Address = std::prev(It)->Address;
            auto First = std::lower_bound(
                Found->second.begin(), It, Address,
                [](const AddressedSymbol &Candidate, uint64_t Value) {
                    return Candidate.Address < Value;
                });
            return ExpressionAnchor{First->Symbol,
                                    static_cast<int64_t>(Target - Address)};
        };

        std::map<uint64_t, ExpressionAnchor> TargetAnchors;
        std::set<uint64_t> LabelsToAdd;
        for(uint64_t Target : Targets)
        {
            const auto Symbols = exactSymbols(Module, Target);
            if(!Symbols.empty())
                TargetAnchors.emplace(Target, ExpressionAnchor{Symbols.front(), 0});
            else if(auto Anchor = PrecedingAnchor(Target))
                TargetAnchors.emplace(Target, *Anchor);
            else
                LabelsToAdd.insert(Target);
        }
        for(uint64_t Address : LabelsToAdd)
        {
            if(!labelNameAvailable(Module, Address))
            {
                Stats.Diagnostic = "ThrowInfo local-label name is already used elsewhere";
                return Stats;
            }
        }

        // No validation below this point: all graphs, sources, existing
        // expressions, target sections, and fallback names have passed
        // preflight atomically.
        for(uint64_t Target : Targets)
        {
            if(TargetAnchors.find(Target) == TargetAnchors.end())
            {
                gtirb::Symbol *Symbol =
                    Module.addSymbol(Context, gtirb::Addr(Target), peThrowLocalLabel(Target));
                TargetAnchors.emplace(Target, ExpressionAnchor{Symbol, 0});
                ++Stats.TargetSymbols;
            }
        }
        for(const ExpressionPlan &Plan : Plans)
        {
            SymbolicExpressionSizes[Plan.Key] = 4;
            if(Plan.Existing)
            {
                ++Stats.ExistingSymbolicExpressions;
                continue;
            }
            const ExpressionAnchor &Anchor = TargetAnchors.at(Plan.Field->Target);
            Plan.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
                Plan.Offset, int64_t{1}, Anchor.Offset, Anchor.Symbol, ImageBaseSymbol,
                gtirb::SymAttributeSet{});
            ++Stats.SymbolicExpressions;
        }

        Stats.Applied = true;
        std::ostringstream Message;
        Message << "integrated ThrowInfo topology: boundary_candidates=" << Stats.BoundaryCandidates
                << " boundaries_added=" << Stats.BoundariesAdded
                << " source_symbols=" << Stats.SourceSymbols
                << " target_symbols=" << Stats.TargetSymbols
                << " expressions=" << Stats.SymbolicExpressions;
        Stats.Diagnostic = Message.str();
        return Stats;
    }

    const char *peThrowFieldKindName(PeThrowFieldKind Kind)
    {
        switch(Kind)
        {
            case PeThrowFieldKind::ThrowUnwind:
                return "throw_unwind";
            case PeThrowFieldKind::ThrowForwardCompat:
                return "throw_forward";
            case PeThrowFieldKind::ThrowCatchableTypeArray:
                return "throw_cta";
            case PeThrowFieldKind::CatchableTypeArrayEntry:
                return "cta_entry";
            case PeThrowFieldKind::CatchableTypeDescriptor:
                return "catch_type_desc";
            case PeThrowFieldKind::CatchableTypeCopy:
                return "catch_copy";
        }
        return "unknown";
    }

    const char *peThrowObjectKindName(PeThrowObjectKind Kind)
    {
        switch(Kind)
        {
            case PeThrowObjectKind::ThrowInfo:
                return "throw_info";
            case PeThrowObjectKind::CatchableTypeArray:
                return "catchable_type_array";
            case PeThrowObjectKind::CatchableType:
                return "catchable_type";
        }
        return "unknown";
    }

} // namespace ddisasm
