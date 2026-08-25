//===- PeVolatileMetadata.cpp ----------------------------------*- C++ -*-===//
//
// Copyright (C) 2026 GrammaTech, Inc.
// SPDX-License-Identifier: AGPL-3.0-or-later
//
//===----------------------------------------------------------------------===//

#include "PeVolatileMetadata.h"

#include "../AuxDataSchema.h"

#include <algorithm>
#include <limits>
#include <optional>
#include <set>
#include <sstream>
#include <tuple>

namespace ddisasm
{
namespace
{
constexpr uint64_t LoadConfigVolatileMetadataOffset = 0x100;
constexpr uint64_t VolatileHeaderSize = 0x18;
constexpr uint16_t VolatileMetadataVersion = 0x8003;
constexpr uint64_t MaxAccessEntries = 1ULL << 20;
constexpr uint64_t MaxRangeEntries = 1ULL << 18;

struct ByteSpan
{
    uint64_t Begin{0};
    uint64_t End{0};
    const uint8_t *Bytes{nullptr};
};

class ByteReader
{
public:
    explicit ByteReader(const gtirb::Module &Module)
    {
        for(const gtirb::ByteInterval &Interval : Module.byte_intervals())
        {
            if(!Interval.getAddress() || Interval.getInitializedSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
            const uint64_t Size = Interval.getInitializedSize();
            if(Begin > std::numeric_limits<uint64_t>::max() - Size)
                continue;
            Spans.push_back({Begin, Begin + Size, Interval.rawBytes<const uint8_t>()});
        }
        std::sort(Spans.begin(), Spans.end(), [](const ByteSpan &Left, const ByteSpan &Right) {
            return std::tie(Left.Begin, Left.End) < std::tie(Right.Begin, Right.End);
        });
    }

    std::optional<uint64_t> read(uint64_t Address, uint64_t Width) const
    {
        if(Width == 0 || Width > 8
           || Address > std::numeric_limits<uint64_t>::max() - Width)
            return std::nullopt;
        const auto It = std::upper_bound(
            Spans.begin(), Spans.end(), Address,
            [](uint64_t Value, const ByteSpan &Span) { return Value < Span.Begin; });
        if(It == Spans.begin())
            return std::nullopt;
        const ByteSpan &Span = *std::prev(It);
        if(Address < Span.Begin || Address + Width > Span.End)
            return std::nullopt;
        uint64_t Value = 0;
        for(uint64_t Index = 0; Index < Width; ++Index)
            Value |= uint64_t{Span.Bytes[Address - Span.Begin + Index]} << (8 * Index);
        return Value;
    }

private:
    std::vector<ByteSpan> Spans;
};

gtirb::Section *uniqueSectionOn(gtirb::Module &Module, uint64_t Address)
{
    gtirb::Section *Result = nullptr;
    for(gtirb::Section &Section : Module.findSectionsOn(gtirb::Addr(Address)))
    {
        if(Result && Result != &Section)
            return nullptr;
        Result = &Section;
    }
    return Result;
}

const gtirb::Section *uniqueSectionOn(const gtirb::Module &Module, uint64_t Address)
{
    const gtirb::Section *Result = nullptr;
    for(const gtirb::Section &Section : Module.findSectionsOn(gtirb::Addr(Address)))
    {
        if(Result && Result != &Section)
            return nullptr;
        Result = &Section;
    }
    return Result;
}

bool initializedNonExecutable(const gtirb::Module &Module, uint64_t Address, uint64_t Size)
{
    if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
        return false;
    const gtirb::Section *Section = uniqueSectionOn(Module, Address);
    if(!Section || Section->isFlagSet(gtirb::SectionFlag::Executable)
       || !Section->isFlagSet(gtirb::SectionFlag::Initialized))
        return false;
    return uniqueSectionOn(Module, Address + Size - 1) == Section;
}

bool executableExtent(const gtirb::Module &Module, uint64_t Address, uint64_t Size)
{
    if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
        return false;
    const gtirb::Section *Section = uniqueSectionOn(Module, Address);
    return Section && Section->isFlagSet(gtirb::SectionFlag::Executable)
           && uniqueSectionOn(Module, Address + Size - 1) == Section;
}

gtirb::Symbol *imageBaseProxy(gtirb::Module &Module)
{
    gtirb::Symbol *Result = nullptr;
    for(gtirb::Symbol &Symbol : Module.findSymbols("__ImageBase"))
    {
        if(!Symbol.getReferent<gtirb::ProxyBlock>())
            continue;
        if(Result)
            return nullptr;
        Result = &Symbol;
    }
    return Result;
}

std::string localName(uint64_t Address)
{
    std::ostringstream Name;
    Name << "$L_" << std::hex << std::nouppercase << Address;
    return Name.str();
}

bool labelNameAvailable(gtirb::Module &Module, uint64_t Address)
{
    const std::string Name = localName(Address);
    for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
    {
        const auto Existing = Symbol.getAddress();
        if(!Existing || static_cast<uint64_t>(*Existing) != Address)
            return false;
    }
    return true;
}

struct ExpressionAnchor
{
    gtirb::Symbol *Symbol{nullptr};
    int64_t Offset{0};
};

bool expectedExpression(const gtirb::SymbolicExpression &Expression, uint64_t Target,
                        const gtirb::Symbol *ImageBase)
{
    const auto *Value = std::get_if<gtirb::SymAddrAddr>(&Expression);
    if(!Value || Value->Scale != 1 || !Value->Attributes.empty() || !Value->Sym1
       || Value->Sym2 != ImageBase)
        return false;
    const auto Address = Value->Sym1->getAddress();
    if(!Address)
        return false;
    const int64_t Resolved = static_cast<int64_t>(static_cast<uint64_t>(*Address))
                           + Value->Offset;
    return Resolved >= 0 && static_cast<uint64_t>(Resolved) == Target;
}

} // namespace

PeVolatileMetadata recoverPeVolatileMetadata(const gtirb::Module &Module)
{
    PeVolatileMetadata Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        Result.Diagnostic = "volatile metadata recovery requires PE32+ x64";
        return Result;
    }
    const auto *Directories = Module.getAuxData<gtirb::schema::PeDataDirectories>();
    if(!Directories)
    {
        Result.Diagnostic = "PE data directories are absent";
        return Result;
    }
    std::optional<std::pair<uint64_t, uint64_t>> LoadConfig;
    for(const auto &[Type, Address, Size] : *Directories)
    {
        if(Type != "LOAD_CONFIG_TABLE")
            continue;
        if(LoadConfig)
        {
            Result.Diagnostic = "multiple PE load-config directories";
            return Result;
        }
        LoadConfig = std::make_pair(Address, Size);
    }
    if(!LoadConfig || LoadConfig->second < LoadConfigVolatileMetadataOffset + 8)
    {
        Result.Diagnostic = "PE load config has no volatile-metadata pointer";
        return Result;
    }

    const ByteReader Reader(Module);
    const auto MetadataAddress =
        Reader.read(LoadConfig->first + LoadConfigVolatileMetadataOffset, 8);
    if(!MetadataAddress || *MetadataAddress == 0)
    {
        Result.Diagnostic = "PE load config volatile-metadata pointer is null or truncated";
        return Result;
    }
    if(!initializedNonExecutable(Module, *MetadataAddress, VolatileHeaderSize))
    {
        Result.Diagnostic = "volatile metadata header is not initialized non-code data";
        return Result;
    }

    const auto HeaderSize = Reader.read(*MetadataAddress, 4);
    const auto MinVersion = Reader.read(*MetadataAddress + 4, 2);
    const auto MaxVersion = Reader.read(*MetadataAddress + 6, 2);
    const auto AccessRva = Reader.read(*MetadataAddress + 8, 4);
    const auto AccessSize = Reader.read(*MetadataAddress + 12, 4);
    const auto RangeRva = Reader.read(*MetadataAddress + 16, 4);
    const auto RangeSize = Reader.read(*MetadataAddress + 20, 4);
    if(!HeaderSize || !MinVersion || !MaxVersion || !AccessRva || !AccessSize
       || !RangeRva || !RangeSize || *HeaderSize != VolatileHeaderSize
       || *MinVersion != VolatileMetadataVersion || *MaxVersion != VolatileMetadataVersion
       || *AccessSize == 0 || *AccessSize % 4 != 0 || *RangeSize % 8 != 0
       || *AccessSize / 4 > MaxAccessEntries || *RangeSize / 8 > MaxRangeEntries)
    {
        Result.Diagnostic = "invalid IMAGE_VOLATILE_METADATA header";
        return Result;
    }

    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
    if(*AccessRva > std::numeric_limits<uint64_t>::max() - ImageBase
       || *RangeRva > std::numeric_limits<uint64_t>::max() - ImageBase)
    {
        Result.Diagnostic = "volatile metadata table address overflow";
        return Result;
    }
    const uint64_t AccessTable = ImageBase + *AccessRva;
    const uint64_t RangeTable = ImageBase + *RangeRva;
    if(AccessTable != *MetadataAddress + VolatileHeaderSize
       || AccessTable > std::numeric_limits<uint64_t>::max() - *AccessSize
       || RangeTable != AccessTable + *AccessSize
       || !initializedNonExecutable(Module, AccessTable, *AccessSize)
       || (*RangeSize != 0
           && !initializedNonExecutable(Module, RangeTable, *RangeSize)))
    {
        Result.Diagnostic = "volatile metadata tables are not canonical contiguous data";
        return Result;
    }

    std::vector<PeVolatileRvaField> Fields;
    Fields.reserve(2 + *AccessSize / 4 + *RangeSize / 8);
    Fields.push_back({*MetadataAddress + 8, AccessTable});
    Fields.push_back({*MetadataAddress + 16, RangeTable});
    std::set<uint64_t> UniqueAccessTargets;
    for(uint64_t Offset = 0; Offset < *AccessSize; Offset += 4)
    {
        const auto Rva = Reader.read(AccessTable + Offset, 4);
        if(!Rva || *Rva > std::numeric_limits<uint64_t>::max() - ImageBase)
        {
            Result.Diagnostic = "truncated volatile access RVA table";
            return Result;
        }
        const uint64_t Target = ImageBase + *Rva;
        if(!executableExtent(Module, Target, 1) || !UniqueAccessTargets.insert(Target).second)
        {
            Result.Diagnostic = "volatile access target is non-code or duplicated";
            return Result;
        }
        Fields.push_back({AccessTable + Offset, Target});
    }
    for(uint64_t Offset = 0; Offset < *RangeSize; Offset += 8)
    {
        const auto Rva = Reader.read(RangeTable + Offset, 4);
        const auto Length = Reader.read(RangeTable + Offset + 4, 4);
        if(!Rva || !Length || *Length == 0
           || *Rva > std::numeric_limits<uint64_t>::max() - ImageBase
           || !executableExtent(Module, ImageBase + *Rva, *Length))
        {
            Result.Diagnostic = "invalid volatile range-info record";
            return Result;
        }
        Fields.push_back({RangeTable + Offset, ImageBase + *Rva});
    }

    std::sort(Fields.begin(), Fields.end(), [](const auto &Left, const auto &Right) {
        return Left.Source < Right.Source;
    });
    if(std::adjacent_find(Fields.begin(), Fields.end(), [](const auto &Left, const auto &Right) {
           return Left.Source == Right.Source;
       }) != Fields.end())
    {
        Result.Diagnostic = "duplicate volatile RVA field source";
        return Result;
    }
    Result.Accepted = true;
    Result.Address = *MetadataAddress;
    Result.AccessTable = AccessTable;
    Result.RangeTable = RangeTable;
    Result.AccessEntries = *AccessSize / 4;
    Result.RangeEntries = *RangeSize / 8;
    Result.Fields = std::move(Fields);
    std::ostringstream Message;
    Message << "accepted PE volatile metadata at 0x" << std::hex << Result.Address
            << std::dec << ": access_entries=" << Result.AccessEntries
            << " range_entries=" << Result.RangeEntries
            << " fields=" << Result.Fields.size();
    Result.Diagnostic = Message.str();
    return Result;
}

PeVolatileIntegrationStats addPeVolatileMetadata(
    gtirb::Context &Context, gtirb::Module &Module,
    const PeVolatileMetadata &Metadata,
    std::map<gtirb::Offset, uint64_t> &SymbolicExpressionSizes)
{
    PeVolatileIntegrationStats Stats;
    if(!Metadata.Accepted)
    {
        Stats.Diagnostic = "volatile metadata was not accepted";
        return Stats;
    }
    gtirb::Symbol *ImageBase = imageBaseProxy(Module);
    if(!ImageBase)
    {
        Stats.Diagnostic = "volatile metadata requires one __ImageBase proxy";
        return Stats;
    }

    struct Plan
    {
        const PeVolatileRvaField *Field{nullptr};
        gtirb::ByteInterval *Interval{nullptr};
        uint64_t Offset{0};
        gtirb::Offset Key;
        bool Existing{false};
    };
    std::vector<Plan> Plans;
    Plans.reserve(Metadata.Fields.size());
    const auto *ExistingSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    for(const PeVolatileRvaField &Field : Metadata.Fields)
    {
        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(Field.Source));
        if(Intervals.empty())
        {
            Stats.Diagnostic = "volatile RVA source has no byte interval";
            return Stats;
        }
        gtirb::ByteInterval &Interval = *Intervals.begin();
        if(!Interval.getAddress() || Field.Source < static_cast<uint64_t>(*Interval.getAddress()))
        {
            Stats.Diagnostic = "volatile RVA source interval is not addressable";
            return Stats;
        }
        const uint64_t Offset = Field.Source - static_cast<uint64_t>(*Interval.getAddress());
        if(Offset + 4 > Interval.getInitializedSize())
        {
            Stats.Diagnostic = "volatile RVA source is truncated";
            return Stats;
        }
        const gtirb::Offset Key(Interval.getUUID(), Offset);
        size_t Count = 0;
        bool Existing = false;
        for(auto Expression : Interval.findSymbolicExpressionsAtOffset(Offset))
        {
            ++Count;
            Existing = expectedExpression(Expression.getSymbolicExpression(), Field.Target,
                                          ImageBase);
        }
        if(Count > 1 || (Count == 1 && !Existing))
        {
            Stats.Diagnostic = "volatile RVA source has a conflicting expression";
            return Stats;
        }
        if(ExistingSizes)
        {
            auto Size = ExistingSizes->find(Key);
            if(Size != ExistingSizes->end() && Size->second != 4)
            {
                Stats.Diagnostic = "existing volatile RVA expression is not four bytes";
                return Stats;
            }
        }
        Plans.push_back({&Field, &Interval, Offset, Key, Existing});
    }

    struct AddressedSymbol
    {
        uint64_t Address{0};
        gtirb::Symbol *Symbol{nullptr};
    };
    std::map<gtirb::UUID, std::vector<AddressedSymbol>> SymbolsBySection;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        if(Symbol.getAtEnd() || !Symbol.getAddress())
            continue;
        gtirb::Section *Section =
            uniqueSectionOn(Module, static_cast<uint64_t>(*Symbol.getAddress()));
        if(Section)
            SymbolsBySection[Section->getUUID()].push_back(
                {static_cast<uint64_t>(*Symbol.getAddress()), &Symbol});
    }
    const auto Rank = [](const std::string &Name) {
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
    for(auto &[Section, Symbols] : SymbolsBySection)
    {
        std::sort(Symbols.begin(), Symbols.end(), [&](const auto &Left, const auto &Right) {
            return std::make_tuple(Left.Address, Rank(Left.Symbol->getName()),
                                   Left.Symbol->getName())
                   < std::make_tuple(Right.Address, Rank(Right.Symbol->getName()),
                                     Right.Symbol->getName());
        });
    }
    const auto Resolve = [&](uint64_t Target, bool RequireExact)
        -> std::optional<ExpressionAnchor> {
        gtirb::Symbol *Exact = nullptr;
        for(gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(Target)))
        {
            if(Symbol.getAtEnd() || !Symbol.getAddress()
               || static_cast<uint64_t>(*Symbol.getAddress()) != Target)
                continue;
            if(!Exact || std::make_pair(Rank(Symbol.getName()), Symbol.getName())
                            < std::make_pair(Rank(Exact->getName()), Exact->getName()))
                Exact = &Symbol;
        }
        if(Exact)
            return ExpressionAnchor{Exact, 0};
        if(RequireExact)
            return std::nullopt;
        gtirb::Section *Section = uniqueSectionOn(Module, Target);
        if(!Section)
            return std::nullopt;
        auto Found = SymbolsBySection.find(Section->getUUID());
        if(Found == SymbolsBySection.end())
            return std::nullopt;
        auto It = std::lower_bound(
            Found->second.begin(), Found->second.end(), Target,
            [](const AddressedSymbol &Symbol, uint64_t Address) {
                return Symbol.Address < Address;
            });
        if(It == Found->second.begin())
            return std::nullopt;
        const uint64_t Address = std::prev(It)->Address;
        auto First = std::lower_bound(
            Found->second.begin(), It, Address,
            [](const AddressedSymbol &Symbol, uint64_t Value) {
                return Symbol.Address < Value;
            });
        return ExpressionAnchor{First->Symbol, static_cast<int64_t>(Target - Address)};
    };

    std::map<uint64_t, ExpressionAnchor> Anchors;
    std::set<uint64_t> LabelsToAdd;
    for(const PeVolatileRvaField &Field : Metadata.Fields)
    {
        const bool TableStart =
            Field.Target == Metadata.AccessTable || Field.Target == Metadata.RangeTable;
        if(Anchors.find(Field.Target) != Anchors.end())
            continue;
        if(auto Anchor = Resolve(Field.Target, TableStart))
            Anchors.emplace(Field.Target, *Anchor);
        else if(TableStart)
            LabelsToAdd.insert(Field.Target);
        else
        {
            Stats.Diagnostic = "volatile RVA target has no stable anchor";
            return Stats;
        }
    }
    for(uint64_t Address : LabelsToAdd)
    {
        if(!labelNameAvailable(Module, Address))
        {
            Stats.Diagnostic = "volatile table label name conflicts";
            return Stats;
        }
    }

    for(uint64_t Address : LabelsToAdd)
    {
        gtirb::Symbol *Symbol = Module.addSymbol(Context, gtirb::Addr(Address),
                                                  localName(Address));
        Anchors.emplace(Address, ExpressionAnchor{Symbol, 0});
        ++Stats.TargetSymbols;
    }
    for(const Plan &Item : Plans)
    {
        SymbolicExpressionSizes[Item.Key] = 4;
        if(Item.Existing)
        {
            ++Stats.ExistingSymbolicExpressions;
            continue;
        }
        const ExpressionAnchor &Anchor = Anchors.at(Item.Field->Target);
        Item.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
            Item.Offset, 1, Anchor.Offset, Anchor.Symbol, ImageBase,
            gtirb::SymAttributeSet{});
        ++Stats.SymbolicExpressions;
    }
    Stats.Applied = true;
    std::ostringstream Message;
    Message << "integrated PE volatile metadata: expressions="
            << Stats.SymbolicExpressions << " existing="
            << Stats.ExistingSymbolicExpressions << " target_symbols="
            << Stats.TargetSymbols;
    Stats.Diagnostic = Message.str();
    return Stats;
}

} // namespace ddisasm
