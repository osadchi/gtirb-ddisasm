//===- PeEhMetadata.cpp ----------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2026 GrammaTech, Inc.
//
//  This code is licensed under the GNU Affero General Public License,
//  version 3.  See the LICENSE.txt file in the project root.
//
//===----------------------------------------------------------------------===//

#include "PeEhMetadata.h"

#include "../AuxDataSchema.h"

#include <algorithm>
#include <array>
#include <cctype>
#include <iomanip>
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

constexpr std::array<uint8_t, 16> CompressedLength = {
    1, 2, 1, 3, 1, 2, 1, 4, 1, 2, 1, 3, 1, 2, 1, 5};

constexpr uint8_t UnwindFlagEHandler = 1;
constexpr uint8_t UnwindFlagUHandler = 2;
constexpr uint8_t UnwindFlagChainInfo = 4;
constexpr size_t MaxUnwindChain = 8;
constexpr uint64_t MaxUnwindEntries = 10000;
constexpr uint64_t MaxTryEntries = 1000;
constexpr uint64_t MaxHandlerEntries = 1000;
constexpr uint64_t MaxSeparatedEntries = 1000;
constexpr size_t MaxFieldsPerGraph = 100000;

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
                    continue;
                }
                Intervals.push_back({Begin, Begin + Size,
                                     Interval.rawBytes<const uint8_t>(),
                                     Section.isFlagSet(gtirb::SectionFlag::Executable)});
            }
        }
        std::sort(Intervals.begin(), Intervals.end(),
                  [](const View &Left, const View &Right) {
                      return std::tie(Left.Begin, Left.End)
                             < std::tie(Right.Begin, Right.End);
                  });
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
        for(uint64_t I = 0; I < Size; ++I)
        {
            Value |= static_cast<uint64_t>(Bytes[I]) << (I * 8);
        }
        return Value;
    }

    bool mapped(uint64_t Address, uint64_t Size = 1) const
    {
        return find(Address, Size) != nullptr;
    }

    std::optional<bool> executable(uint64_t Address) const
    {
        if(const View *Interval = find(Address, 1))
        {
            return Interval->Executable;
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
        if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
        {
            return nullptr;
        }
        auto It = std::upper_bound(
            Intervals.begin(), Intervals.end(), Address,
            [](uint64_t Value, const View &Interval) { return Value < Interval.Begin; });
        if(It == Intervals.begin())
        {
            return nullptr;
        }
        --It;
        return It->Begin <= Address && Address + Size <= It->End ? &*It : nullptr;
    }

    std::vector<View> Intervals;
};

struct RuntimeFunction
{
    uint32_t Begin;
    uint32_t End;
    uint32_t Unwind;
};

struct HandlerSeed
{
    uint64_t Source;
    uint32_t FuncInfo;
};

struct Graph
{
    std::map<uint64_t, PeEhRvaField> Fields;
    std::map<uint64_t, PeEhObject> Objects;
};

class GraphParser
{
  public:
    GraphParser(const ByteReader &Reader, uint64_t ImageBase)
        : Reader(Reader), ImageBase(ImageBase)
    {
    }

    std::optional<Graph> parse(uint32_t FuncInfoRva)
    {
        Graph Candidate;
        Error.clear();
        if(FuncInfoRva == 0 || !parseFuncInfo(FuncInfoRva, Candidate))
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
    bool rvaToVa(uint32_t Rva, uint64_t &Address) const
    {
        if(ImageBase > std::numeric_limits<uint64_t>::max() - Rva)
        {
            return false;
        }
        Address = ImageBase + Rva;
        return true;
    }

    bool addObject(uint32_t Rva, PeEhObjectKind Kind, Graph &Result)
    {
        uint64_t Address;
        if(!rvaToVa(Rva, Address) || !Reader.mapped(Address))
        {
            return fail("metadata object is not mapped");
        }
        const auto Executable = Reader.executable(Address);
        if(!Executable || *Executable)
        {
            return fail("metadata object is executable");
        }
        auto [It, Inserted] = Result.Objects.emplace(Address, PeEhObject{Address, Kind});
        if(!Inserted && It->second.Kind != Kind)
        {
            return fail("metadata object has conflicting kinds");
        }
        return true;
    }

    bool read(uint32_t Rva, uint64_t Size, uint64_t &Value) const
    {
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

    bool compressed(uint32_t &Cursor, uint32_t &Value)
    {
        uint64_t First;
        if(!read(Cursor, 1, First))
        {
            return fail("truncated compressed integer");
        }
        const uint8_t Length = CompressedLength[First & 0xf];
        if(Cursor > std::numeric_limits<uint32_t>::max() - Length)
        {
            return fail("compressed integer cursor overflow");
        }
        if(Length == 5)
        {
            uint64_t Raw;
            if(!read(Cursor + 1, 4, Raw))
            {
                return fail("truncated five-byte compressed integer");
            }
            Value = static_cast<uint32_t>(Raw);
            Cursor += 5;
            return true;
        }
        uint32_t Decoded = static_cast<uint32_t>(First) >> Length;
        for(uint8_t Index = 1; Index < Length; ++Index)
        {
            uint64_t Byte;
            if(!read(Cursor + Index, 1, Byte))
            {
                return fail("truncated compressed integer payload");
            }
            Decoded |= static_cast<uint32_t>(Byte) << (8 * Index - Length);
        }
        Cursor += Length;
        Value = Decoded;
        return true;
    }

    bool field(uint32_t SourceRva, PeEhFieldKind Kind, bool CodeTarget,
               Graph &Result, uint32_t &TargetRva)
    {
        uint64_t Raw;
        if(!read(SourceRva, 4, Raw))
        {
            return fail("truncated RVA field");
        }
        TargetRva = static_cast<uint32_t>(Raw);
        if(TargetRva == 0)
        {
            return true;
        }
        uint64_t Source;
        uint64_t Target;
        if(!rvaToVa(SourceRva, Source) || !rvaToVa(TargetRva, Target))
        {
            return fail("RVA field address overflow");
        }
        const auto Executable = Reader.executable(Target);
        if(!Executable || *Executable != CodeTarget)
        {
            return fail(CodeTarget ? "code RVA target is not executable"
                                   : "metadata RVA target is not non-executable");
        }
        const PeEhRvaField Item{Source, Target, Kind, CodeTarget};
        auto [It, Inserted] = Result.Fields.emplace(Source, Item);
        if(!Inserted
           && (It->second.Target != Target || It->second.CodeTarget != CodeTarget))
        {
            return fail("RVA field has conflicting targets or roles");
        }
        if(Result.Fields.size() > MaxFieldsPerGraph)
        {
            return fail("FH4 graph exceeds field budget");
        }
        return true;
    }

    bool parseFuncInfo(uint32_t Rva, Graph &Result)
    {
        if(!addObject(Rva, PeEhObjectKind::FuncInfo, Result))
        {
            return false;
        }
        uint32_t Cursor = Rva;
        uint64_t HeaderRaw;
        if(!read(Cursor, 1, HeaderRaw))
        {
            return fail("truncated FuncInfo4 header");
        }
        const uint8_t Header = static_cast<uint8_t>(HeaderRaw);
        ++Cursor;
        if(Header & 0x80)
        {
            return fail("reserved FuncInfo4 header bit is set");
        }
        uint32_t Ignored;
        if((Header & 4) && !compressed(Cursor, Ignored))
        {
            return false;
        }

        uint32_t UnwindRva = 0;
        uint32_t TryRva = 0;
        uint32_t IpRva = 0;
        if(Header & 8)
        {
            if(!field(Cursor, PeEhFieldKind::FuncInfoUnwindMap, false,
                      Result, UnwindRva))
            {
                return false;
            }
            Cursor += 4;
        }
        if(Header & 16)
        {
            if(!field(Cursor, PeEhFieldKind::FuncInfoTryMap, false, Result, TryRva))
            {
                return false;
            }
            Cursor += 4;
        }
        if(!field(Cursor, PeEhFieldKind::FuncInfoIpMap, false, Result, IpRva))
        {
            return false;
        }
        Cursor += 4;
        if((Header & 1) && !compressed(Cursor, Ignored))
        {
            return false;
        }

        if(UnwindRva != 0 && !parseUnwindMap(UnwindRva, Result))
        {
            return false;
        }
        if(TryRva != 0 && !parseTryMap(TryRva, Result))
        {
            return false;
        }
        if(IpRva != 0)
        {
            if(Header & 2)
            {
                if(!parseSeparatedIpMap(IpRva, Result))
                {
                    return false;
                }
            }
            else if(!addObject(IpRva, PeEhObjectKind::IpMap, Result))
            {
                return false;
            }
        }
        return true;
    }

    bool parseUnwindMap(uint32_t Rva, Graph &Result)
    {
        if(!addObject(Rva, PeEhObjectKind::UnwindMap, Result))
        {
            return false;
        }
        uint32_t Cursor = Rva;
        uint32_t Count = 0;
        if(!compressed(Cursor, Count))
        {
            return false;
        }
        if(Count > MaxUnwindEntries)
        {
            return fail("invalid FH4 unwind-map count");
        }
        for(uint32_t Index = 0; Index < Count; ++Index)
        {
            uint32_t Packed;
            if(!compressed(Cursor, Packed))
            {
                return false;
            }
            const uint32_t Type = Packed & 3;
            if(Type == 1 || Type == 2)
            {
                uint32_t Target;
                if(!field(Cursor, PeEhFieldKind::UnwindAction, true, Result, Target))
                {
                    return false;
                }
                Cursor += 4;
                uint32_t ObjectOffset;
                if(!compressed(Cursor, ObjectOffset))
                {
                    return false;
                }
            }
            else if(Type == 3)
            {
                uint32_t Target;
                if(!field(Cursor, PeEhFieldKind::UnwindAction, true, Result, Target))
                {
                    return false;
                }
                Cursor += 4;
            }
        }
        return true;
    }

    bool parseTryMap(uint32_t Rva, Graph &Result)
    {
        if(!addObject(Rva, PeEhObjectKind::TryMap, Result))
        {
            return false;
        }
        uint32_t Cursor = Rva;
        uint32_t Count = 0;
        if(!compressed(Cursor, Count))
        {
            return false;
        }
        if(Count > MaxTryEntries)
        {
            return fail("invalid FH4 try-map count");
        }
        for(uint32_t Index = 0; Index < Count; ++Index)
        {
            uint32_t Ignored;
            if(!compressed(Cursor, Ignored) || !compressed(Cursor, Ignored)
               || !compressed(Cursor, Ignored))
            {
                return false;
            }
            uint32_t HandlerRva;
            if(!field(Cursor, PeEhFieldKind::TryHandlerMap, false, Result, HandlerRva))
            {
                return false;
            }
            Cursor += 4;
            if(HandlerRva != 0 && !parseHandlerMap(HandlerRva, Result))
            {
                return false;
            }
        }
        return true;
    }

    bool parseHandlerMap(uint32_t Rva, Graph &Result)
    {
        if(!addObject(Rva, PeEhObjectKind::HandlerMap, Result))
        {
            return false;
        }
        uint32_t Cursor = Rva;
        uint32_t Count = 0;
        if(!compressed(Cursor, Count))
        {
            return false;
        }
        if(Count > MaxHandlerEntries)
        {
            return fail("invalid FH4 handler-map count");
        }
        for(uint32_t Index = 0; Index < Count; ++Index)
        {
            uint64_t HeaderRaw;
            if(!read(Cursor, 1, HeaderRaw))
            {
                return fail("truncated FH4 handler header");
            }
            const uint8_t Header = static_cast<uint8_t>(HeaderRaw);
            ++Cursor;
            uint32_t Ignored;
            if((Header & 1) && !compressed(Cursor, Ignored))
            {
                return false;
            }
            if(Header & 2)
            {
                uint32_t Target;
                if(!field(Cursor, PeEhFieldKind::HandlerType, false, Result, Target))
                {
                    return false;
                }
                Cursor += 4;
            }
            if((Header & 4) && !compressed(Cursor, Ignored))
            {
                return false;
            }
            uint32_t HandlerCode;
            if(!field(Cursor, PeEhFieldKind::HandlerCode, true, Result, HandlerCode))
            {
                return false;
            }
            Cursor += 4;
            const uint8_t Continuations = (Header >> 4) & 3;
            if(Continuations == 3)
            {
                return fail("reserved FH4 continuation count");
            }
            for(uint8_t Continuation = 0; Continuation < Continuations; ++Continuation)
            {
                if(Header & 8)
                {
                    uint32_t Target;
                    if(!field(Cursor, PeEhFieldKind::HandlerContinuation, true,
                              Result, Target))
                    {
                        return false;
                    }
                    Cursor += 4;
                }
                else if(!compressed(Cursor, Ignored))
                {
                    return false;
                }
            }
        }
        return true;
    }

    bool parseSeparatedIpMap(uint32_t Rva, Graph &Result)
    {
        if(!addObject(Rva, PeEhObjectKind::SeparatedIpMap, Result))
        {
            return false;
        }
        uint32_t Cursor = Rva;
        uint32_t Count = 0;
        if(!compressed(Cursor, Count))
        {
            return false;
        }
        if(Count > MaxSeparatedEntries)
        {
            return fail("invalid FH4 separated-IP count");
        }
        for(uint32_t Index = 0; Index < Count; ++Index)
        {
            uint32_t Start;
            uint32_t IpMap;
            if(!field(Cursor, PeEhFieldKind::SeparatedStart, true, Result, Start))
            {
                return false;
            }
            Cursor += 4;
            if(!field(Cursor, PeEhFieldKind::SeparatedIpMap, false, Result, IpMap))
            {
                return false;
            }
            Cursor += 4;
            if(IpMap != 0 && !addObject(IpMap, PeEhObjectKind::IpMap, Result))
            {
                return false;
            }
        }
        return true;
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

struct Candidate
{
    uint32_t HandlerRva{0};
    std::map<uint32_t, Graph> Graphs;
    size_t Rejected{0};
    std::string FirstError;
};

bool symbolNamesHandler4(const gtirb::Module &Module, uint64_t Address)
{
    for(const gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(Address)))
    {
        std::string Name = Symbol.getName();
        std::transform(Name.begin(), Name.end(), Name.begin(),
                       [](unsigned char C) { return static_cast<char>(std::tolower(C)); });
        if(Name.find("cxxframehandler4") != std::string::npos)
        {
            return true;
        }
    }
    return false;
}

bool mergeGraph(Graph &Destination, const Graph &Source)
{
    for(const auto &[Address, Field] : Source.Fields)
    {
        auto [It, Inserted] = Destination.Fields.emplace(Address, Field);
        if(!Inserted
           && (It->second.Target != Field.Target
               || It->second.CodeTarget != Field.CodeTarget))
        {
            return false;
        }
    }
    for(const auto &[Address, Object] : Source.Objects)
    {
        auto [It, Inserted] = Destination.Objects.emplace(Address, Object);
        if(!Inserted && It->second.Kind != Object.Kind)
        {
            return false;
        }
    }
    return true;
}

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
              [Address](const gtirb::Symbol *Left, const gtirb::Symbol *Right) {
                  const std::string Preferred = peEhSourceLabel(Address);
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
    const std::string Name = peEhSourceLabel(Address);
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
    const int64_t Resolved = static_cast<int64_t>(static_cast<uint64_t>(*TargetAddress))
                           + Value->Offset;
    return Resolved >= 0 && static_cast<uint64_t>(Resolved) == Target;
}

struct ExpressionAnchor
{
    gtirb::Symbol *Symbol{nullptr};
    int64_t Offset{0};
};

struct ExpressionPlan
{
    const PeEhRvaField *Field{nullptr};
    gtirb::ByteInterval *Interval{nullptr};
    uint64_t Offset{0};
    gtirb::Offset Key;
    bool Existing{false};
};

} // namespace

PeEhMetadata recoverPeEhMetadata(const gtirb::Module &Module)
{
    PeEhMetadata Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        Result.Diagnostic = "FH4 recovery applies only to PE32+ x64 modules";
        return Result;
    }
    const auto *Directories = Module.getAuxData<gtirb::schema::PeDataDirectories>();
    if(!Directories)
    {
        Result.Diagnostic = "PE data-directory auxiliary data is absent";
        return Result;
    }

    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
    ByteReader Reader(Module);
    std::vector<RuntimeFunction> RuntimeFunctions;
    for(const auto &[Type, Address, Size] : *Directories)
    {
        if(Type != "EXCEPTION_TABLE")
        {
            continue;
        }
        if(Size < 12 || Size % 12 != 0 || !Reader.mapped(Address, Size))
        {
            Result.Diagnostic = "PE exception directory is truncated or mis-sized";
            return Result;
        }
        RuntimeFunctions.reserve(RuntimeFunctions.size() + Size / 12);
        for(uint64_t Offset = 0; Offset < Size; Offset += 12)
        {
            const auto Begin = Reader.read(Address + Offset, 4);
            const auto End = Reader.read(Address + Offset + 4, 4);
            const auto Unwind = Reader.read(Address + Offset + 8, 4);
            if(!Begin || !End || !Unwind || *Begin == 0 || *Begin >= *End || *Unwind == 0
               || *Begin > std::numeric_limits<uint32_t>::max()
               || *End > std::numeric_limits<uint32_t>::max()
               || *Unwind > std::numeric_limits<uint32_t>::max())
            {
                Result.Diagnostic = "PE exception directory contains an invalid row";
                return Result;
            }
            RuntimeFunctions.push_back(
                {static_cast<uint32_t>(*Begin), static_cast<uint32_t>(*End),
                 static_cast<uint32_t>(*Unwind)});
        }
    }
    Result.RuntimeFunctions = RuntimeFunctions.size();
    if(RuntimeFunctions.empty())
    {
        Result.Diagnostic = "PE exception directory is empty";
        return Result;
    }

    std::set<uint32_t> SeenUnwind;
    std::map<uint32_t, std::vector<HandlerSeed>> Seeds;
    for(RuntimeFunction Runtime : RuntimeFunctions)
    {
        for(size_t Depth = 0; Depth < MaxUnwindChain; ++Depth)
        {
            const uint32_t UnwindRva = Runtime.Unwind & ~uint32_t{3};
            if(!SeenUnwind.insert(UnwindRva).second)
            {
                break;
            }
            if(ImageBase > std::numeric_limits<uint64_t>::max() - UnwindRva)
            {
                Result.Diagnostic = "unwind-info address overflow";
                return Result;
            }
            const uint64_t UnwindAddress = ImageBase + UnwindRva;
            const auto VersionFlags = Reader.read(UnwindAddress, 1);
            const auto CodeCount = Reader.read(UnwindAddress + 2, 1);
            if(!VersionFlags || !CodeCount)
            {
                Result.Diagnostic = "truncated x64 UNWIND_INFO";
                return Result;
            }
            const uint8_t Version = static_cast<uint8_t>(*VersionFlags) & 7;
            const uint8_t Flags = static_cast<uint8_t>(*VersionFlags) >> 3;
            if((Version != 1 && Version != 2) || Flags > 7
               || ((Flags & UnwindFlagChainInfo)
                   && (Flags & (UnwindFlagEHandler | UnwindFlagUHandler))))
            {
                Result.Diagnostic = "invalid x64 UNWIND_INFO version/flags";
                return Result;
            }
            const uint64_t CodesSize = 2 * ((*CodeCount + 1) & ~uint64_t{1});
            const uint64_t Tail = UnwindAddress + 4 + CodesSize;
            if(Flags & (UnwindFlagEHandler | UnwindFlagUHandler))
            {
                const auto Handler = Reader.read(Tail, 4);
                const auto FuncInfo = Reader.read(Tail + 4, 4);
                if(!Handler || !FuncInfo || *Handler > std::numeric_limits<uint32_t>::max()
                   || *FuncInfo > std::numeric_limits<uint32_t>::max())
                {
                    Result.Diagnostic = "truncated x64 handler unwind tail";
                    return Result;
                }
                Seeds[static_cast<uint32_t>(*Handler)].push_back(
                    {Tail + 4, static_cast<uint32_t>(*FuncInfo)});
                break;
            }
            if(Flags & UnwindFlagChainInfo)
            {
                const auto Begin = Reader.read(Tail, 4);
                const auto End = Reader.read(Tail + 4, 4);
                const auto Unwind = Reader.read(Tail + 8, 4);
                if(!Begin || !End || !Unwind || *Begin == 0 || *Begin >= *End
                   || *Unwind == 0 || *Begin > std::numeric_limits<uint32_t>::max()
                   || *End > std::numeric_limits<uint32_t>::max()
                   || *Unwind > std::numeric_limits<uint32_t>::max())
                {
                    Result.Diagnostic = "invalid chained x64 RUNTIME_FUNCTION";
                    return Result;
                }
                Runtime = {static_cast<uint32_t>(*Begin), static_cast<uint32_t>(*End),
                           static_cast<uint32_t>(*Unwind)};
                continue;
            }
            break;
        }
    }
    Result.UniqueUnwindRecords = SeenUnwind.size();
    Result.CandidateHandlers = Seeds.size();

    GraphParser Parser(Reader, ImageBase);
    std::vector<Candidate> Candidates;
    for(const auto &[Handler, HandlerSeeds] : Seeds)
    {
        Candidate Item;
        Item.HandlerRva = Handler;
        std::set<uint32_t> Roots;
        for(const HandlerSeed &Seed : HandlerSeeds)
        {
            if(Seed.FuncInfo != 0)
            {
                Roots.insert(Seed.FuncInfo);
            }
        }
        for(uint32_t Root : Roots)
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
              [](const Candidate &Left, const Candidate &Right) {
                  return std::make_tuple(Left.Graphs.size(), Right.Rejected)
                         > std::make_tuple(Right.Graphs.size(), Left.Rejected);
              });
    if(Candidates.empty() || Candidates.front().Graphs.empty())
    {
        Result.Diagnostic = "no valid FH4 graphs found";
        return Result;
    }

    const Candidate &Best = Candidates.front();
    const uint64_t HandlerAddress = ImageBase + Best.HandlerRva;
    const bool Named = symbolNamesHandler4(Module, HandlerAddress);
    const size_t RunnerUp = Candidates.size() > 1 ? Candidates[1].Graphs.size() : 0;
    // Without a semantic symbol, require both population and dominance.  This
    // deliberately declines tiny/ambiguous binaries instead of guessing that
    // a C scope table or GS cookie happens to be compressed C++ EH metadata.
    if(Best.Rejected != 0
       || (!Named
           && (Best.Graphs.size() < 4
               || (RunnerUp != 0 && Best.Graphs.size() < RunnerUp * 8))))
    {
        std::ostringstream Message;
        Message << "ambiguous FH4 handler family: best=" << Best.Graphs.size()
                << " rejected=" << Best.Rejected << " runner_up=" << RunnerUp;
        if(!Best.FirstError.empty())
        {
            Message << " first_error=" << Best.FirstError;
        }
        Result.Diagnostic = Message.str();
        return Result;
    }

    Graph Combined;
    for(const auto &[Root, GraphItem] : Best.Graphs)
    {
        (void)Root;
        if(!mergeGraph(Combined, GraphItem))
        {
            Result.Diagnostic = "conflicting fields across accepted FH4 graphs";
            return Result;
        }
    }
    // The language-specific data DWORD is itself an RVA field.  Publish every
    // physical source, including several unwind records that share one graph.
    for(const HandlerSeed &Seed : Seeds.at(Best.HandlerRva))
    {
        if(Seed.FuncInfo == 0 || Best.Graphs.count(Seed.FuncInfo) == 0)
        {
            continue;
        }
        const uint64_t Target = ImageBase + Seed.FuncInfo;
        const PeEhRvaField Field{Seed.Source, Target,
                                  PeEhFieldKind::UnwindFuncInfo, false};
        auto [It, Inserted] = Combined.Fields.emplace(Seed.Source, Field);
        if(!Inserted && It->second.Target != Target)
        {
            Result.Diagnostic = "conflicting unwind FuncInfo fields";
            return Result;
        }
    }

    Result.Accepted = true;
    Result.Handler = HandlerAddress;
    Result.FuncInfoGraphs = Best.Graphs.size();
    Result.RejectedGraphs = Best.Rejected;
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
    std::ostringstream Message;
    Message << "accepted FH4 handler at 0x" << std::hex << Result.Handler << std::dec
            << ": graphs=" << Result.FuncInfoGraphs
            << " fields=" << Result.Fields.size()
            << " objects=" << Result.Objects.size();
    Result.Diagnostic = Message.str();
    return Result;
}

std::string peEhSourceLabel(uint64_t Source)
{
    std::ostringstream Name;
    Name << "$L_" << std::hex << std::nouppercase << Source;
    return Name.str();
}

PeEhIntegrationStats addPeEhMetadata(
    gtirb::Context &Context, gtirb::Module &Module, const PeEhMetadata &Metadata,
    std::set<gtirb::Addr> &DataBoundaries,
    std::map<gtirb::Offset, uint64_t> &SymbolicExpressionSizes)
{
    PeEhIntegrationStats Stats;
    if(!Metadata.Accepted)
    {
        Stats.Diagnostic = "FH4 metadata was not accepted";
        return Stats;
    }
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        Stats.Diagnostic = "FH4 integration requires PE32+ x64";
        return Stats;
    }

    gtirb::Symbol *ImageBaseSymbol = findImageBaseProxy(Module);
    if(!ImageBaseSymbol)
    {
        Stats.Diagnostic = "FH4 integration requires one __ImageBase proxy symbol";
        return Stats;
    }

    std::set<uint64_t> BoundaryCandidates;
    for(const PeEhObject &Object : Metadata.Objects)
    {
        BoundaryCandidates.insert(Object.Address);
    }
    std::set<uint64_t> Sources;
    std::set<uint64_t> Targets;
    std::set<uint64_t> CodeTargets;
    for(const PeEhRvaField &Field : Metadata.Fields)
    {
        if(Field.Kind != PeEhFieldKind::UnwindFuncInfo)
        {
            BoundaryCandidates.insert(Field.Source);
            Sources.insert(Field.Source);
            Targets.insert(Field.Target);
            if(Field.CodeTarget)
                CodeTargets.insert(Field.Target);

            if(!Field.CodeTarget)
            {
                std::string Error;
                if(!findInitializedNonCodeInterval(Module, Field.Target, 1, Error))
                {
                    Stats.Diagnostic = "FH4 metadata target is not initialized non-code data: "
                                       + Error;
                    return Stats;
                }
                BoundaryCandidates.insert(Field.Target);
                continue;
            }

            size_t ExactPositiveBlocks = 0;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksAt(gtirb::Addr(Field.Target)))
            {
                if(!Block.getAddress()
                   || static_cast<uint64_t>(*Block.getAddress()) != Field.Target)
                {
                    continue;
                }
                if(Block.getSize() != 0)
                {
                    ++ExactPositiveBlocks;
                }
            }
            if(ExactPositiveBlocks != 1)
            {
                Stats.Diagnostic =
                    "FH4 code target was not materialized as one exact CodeBlock";
                return Stats;
            }
        }
    }
    Stats.BoundaryCandidates = BoundaryCandidates.size();

    std::optional<uint64_t> PreviousSource;
    for(uint64_t Source : Sources)
    {
        if(PreviousSource && Source - *PreviousSource < 4)
        {
            Stats.Diagnostic = "FH4 four-byte RVA fields overlap";
            return Stats;
        }
        PreviousSource = Source;
    }

    const auto *ExistingSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    std::vector<ExpressionPlan> Plans;
    Plans.reserve(Sources.size());
    for(const PeEhRvaField &Field : Metadata.Fields)
    {
        if(Field.Kind == PeEhFieldKind::UnwindFuncInfo)
        {
            continue;
        }
        std::string Error;
        const auto Location =
            findInitializedNonCodeInterval(Module, Field.Source, 4, Error);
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
                Stats.Diagnostic = "FH4 source has a conflicting symbolic expression";
                return Stats;
            }
            Existing = true;
        }
        if(ExpressionCount > 1)
        {
            Stats.Diagnostic = "FH4 source has multiple symbolic expressions";
            return Stats;
        }
        if(ExistingSizes)
        {
            if(auto Size = ExistingSizes->find(Key);
               Size != ExistingSizes->end() && Size->second != 4)
            {
                Stats.Diagnostic = "existing FH4 symbolic expression is not four bytes";
                return Stats;
            }
        }
        if(auto Size = SymbolicExpressionSizes.find(Key);
           Size != SymbolicExpressionSizes.end() && Size->second != 4)
        {
            Stats.Diagnostic = "planned FH4 symbolic expression size conflicts";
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
    auto SymbolRank = [](const std::string &Name) {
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
        // PD_ identities describe PE runtime-function topology.  They are
        // valid referents, but not stable anchors for unrelated FH4 RVAs:
        // prefer the ordinary local/function identity that preceded them.
        if(Symbol.getName().rfind("PD_", 0) == 0)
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

    auto PrecedingAnchor = [&](uint64_t Target) -> std::optional<ExpressionAnchor> {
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
        return ExpressionAnchor{First->Symbol, static_cast<int64_t>(Target - Address)};
    };

    std::set<uint64_t> LabelsToAdd;
    std::map<uint64_t, ExpressionAnchor> TargetAnchors;
    for(uint64_t Source : Sources)
    {
        if(exactSymbols(Module, Source).empty())
        {
            LabelsToAdd.insert(Source);
        }
    }
    for(uint64_t Target : Targets)
    {
        const auto Symbols = exactSymbols(Module, Target);
        auto ExactPd = std::find_if(Symbols.begin(), Symbols.end(), [](const auto *Symbol) {
            return Symbol->getName().rfind("PD_", 0) == 0;
        });
        auto Exact = std::find_if(Symbols.begin(), Symbols.end(), [](const auto *Symbol) {
            return Symbol->getName().rfind("PD_", 0) != 0;
        });
        if(CodeTargets.count(Target) != 0 && ExactPd != Symbols.end())
        {
            // A PD_ at the exact code target is a real runtime identity.  PD_
            // remains excluded from predecessor searches, where it would
            // shadow the stable local/function anchor for unrelated targets.
            TargetAnchors.emplace(Target, ExpressionAnchor{*ExactPd, 0});
        }
        else if(Exact == Symbols.end())
        {
            if(auto Anchor = PrecedingAnchor(Target))
                TargetAnchors.emplace(Target, *Anchor);
            else
                LabelsToAdd.insert(Target);
        }
        else
        {
            TargetAnchors.emplace(Target, ExpressionAnchor{*Exact, 0});
        }
    }
    for(uint64_t Address : LabelsToAdd)
    {
        if(!labelNameAvailable(Module, Address))
        {
            Stats.Diagnostic = "FH4 local-label name is already used elsewhere";
            return Stats;
        }
    }

    // No validation below this point: the complete graph has passed preflight.
    for(uint64_t Boundary : BoundaryCandidates)
    {
        if(DataBoundaries.insert(gtirb::Addr(Boundary)).second)
        {
            ++Stats.BoundariesAdded;
        }
    }
    for(uint64_t Source : Sources)
    {
        if(exactSymbols(Module, Source).empty())
        {
            gtirb::Symbol *Symbol =
                Module.addSymbol(Context, gtirb::Addr(Source), peEhSourceLabel(Source));
            ++Stats.SourceSymbols;
            if(Targets.count(Source) != 0)
            {
                TargetAnchors.emplace(Source, ExpressionAnchor{Symbol, 0});
            }
        }
    }
    for(uint64_t Target : Targets)
    {
        if(TargetAnchors.find(Target) == TargetAnchors.end())
        {
            gtirb::Symbol *Symbol =
                Module.addSymbol(Context, gtirb::Addr(Target), peEhSourceLabel(Target));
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
    Message << "integrated FH4 topology: boundary_candidates="
            << Stats.BoundaryCandidates << " boundaries_added=" << Stats.BoundariesAdded
            << " source_symbols=" << Stats.SourceSymbols
            << " target_symbols=" << Stats.TargetSymbols
            << " expressions=" << Stats.SymbolicExpressions;
    Stats.Diagnostic = Message.str();
    return Stats;
}

const char *peEhFieldKindName(PeEhFieldKind Kind)
{
    switch(Kind)
    {
    case PeEhFieldKind::UnwindFuncInfo:
        return "unwind_funcinfo";
    case PeEhFieldKind::FuncInfoUnwindMap:
        return "funcinfo_unwind";
    case PeEhFieldKind::FuncInfoTryMap:
        return "funcinfo_try";
    case PeEhFieldKind::FuncInfoIpMap:
        return "funcinfo_ip";
    case PeEhFieldKind::UnwindAction:
        return "unwind_action";
    case PeEhFieldKind::TryHandlerMap:
        return "try_handlers";
    case PeEhFieldKind::HandlerType:
        return "handler_type";
    case PeEhFieldKind::HandlerCode:
        return "handler_code";
    case PeEhFieldKind::HandlerContinuation:
        return "handler_continuation";
    case PeEhFieldKind::SeparatedStart:
        return "separated_start";
    case PeEhFieldKind::SeparatedIpMap:
        return "separated_ip_map";
    }
    return "unknown";
}

const char *peEhObjectKindName(PeEhObjectKind Kind)
{
    switch(Kind)
    {
    case PeEhObjectKind::FuncInfo:
        return "func_info";
    case PeEhObjectKind::UnwindMap:
        return "unwind_map";
    case PeEhObjectKind::TryMap:
        return "try_map";
    case PeEhObjectKind::HandlerMap:
        return "handler_map";
    case PeEhObjectKind::IpMap:
        return "ip_map";
    case PeEhObjectKind::SeparatedIpMap:
        return "separated_ip_map";
    }
    return "unknown";
}

} // namespace ddisasm
