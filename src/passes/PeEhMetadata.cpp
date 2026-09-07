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

bool symbolNamesSpecificHandler(const gtirb::Module &Module, uint64_t Address)
{
    for(const gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(Address)))
    {
        std::string Name = Symbol.getName();
        std::transform(Name.begin(), Name.end(), Name.begin(),
                       [](unsigned char C) { return static_cast<char>(std::tolower(C)); });
        if(Name.find("c_specific_handler") != std::string::npos)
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

} // namespace

PeRuntimeScopes recoverPeRuntimeScopes(const gtirb::Module &Module)
{
    PeRuntimeScopes Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE || Module.getISA() != gtirb::ISA::X64)
        return Result;
    const auto *Directories = Module.getAuxData<gtirb::schema::PeDataDirectories>();
    if(!Directories) return Result;
    const uint64_t Image = static_cast<uint64_t>(Module.getPreferredAddr());
    if(Image > UINT64_MAX - UINT32_MAX) return Result;
    ByteReader Reader(Module);
    using Key = std::tuple<uint32_t,uint32_t,uint32_t>;
    struct Record { Key Row; size_t Parent; bool Valid{false}; };
    std::map<Key,size_t> Ids;
    std::vector<Record> Records;
    auto intern = [&](Key Row) {
        auto [I,New] = Ids.emplace(Row,Records.size());
        if(New) Records.push_back({Row,I->second,false});
        return I->second;
    };
    auto readRow = [&](uint64_t At) -> std::optional<Key> {
        if(!Reader.mapped(At,12)) return {};
        auto B = Reader.read(At,4), E = Reader.read(At+4,4), U = Reader.read(At+8,4);
        if(!B || !E || !U || !*B || *B >= *E || !*U || (*U & 3)
           || !Reader.mapped(Image+*B,*E-*B) || Reader.executable(Image+*B) != true)
            return {};
        return Key{static_cast<uint32_t>(*B),static_cast<uint32_t>(*E),static_cast<uint32_t>(*U)};
    };
    for(const auto &[Type,Address,Size] : *Directories) if(Type == "EXCEPTION_TABLE")
    {
        if(!Size || Size%12 || !Reader.mapped(Address,Size)) return {};
        for(uint64_t O=0; O<Size; O+=12)
        {
            ++Result.RuntimeFunctions;
            if(auto R=readRow(Address+O)) intern(*R);
            else ++Result.RejectedFunctions;
        }
    }
    const size_t Original = Records.size();
    // Each embedded parent is interned once. A cycle is finite here and is
    // rejected below; no depth-limited optimistic fallback or quadratic walk.
    for(size_t I=0; I<Records.size(); ++I)
    {
        const auto [B,E,U] = Records[I].Row;
        const uint64_t At=Image+U;
        auto VF=Reader.read(At,1), Count=Reader.read(At+2,1);
        if(!VF || !Count) continue;
        const auto Version=*VF&7, Flags=*VF>>3;
        const uint64_t Bytes=4+2*((*Count+1)&~uint64_t{1});
        if((Version!=1 && Version!=2) || Flags>7 || ((Flags&4) && (Flags&3))
           || !Reader.mapped(At,Bytes+((Flags&4)?12:((Flags&3)?4:0)))) continue;
        if(Flags&4)
        {
            const auto Parent=readRow(At+Bytes);
            if(!Parent) continue;
            const auto P=intern(*Parent); // vector may reallocate
            Records[I].Parent=P;
            ++Result.ChainedFunctions;
            if(P==I) continue;
        }
        Records[I].Valid=true;
    }
    const size_t Invalid=Records.size();
    std::vector<size_t> Root(Records.size(),Invalid);
    std::vector<uint8_t> State(Records.size(),0);
    for(size_t I=0; I<Records.size(); ++I) if(!State[I])
    {
        std::vector<size_t> Path;
        size_t At=I, Resolved=Invalid;
        while(!State[At])
        {
            State[At]=1; Path.push_back(At);
            if(!Records[At].Valid) break;
            if(Records[At].Parent==At) { Resolved=At; break; }
            At=Records[At].Parent;
        }
        if(State[At]==2) Resolved=Root[At];
        for(auto N:Path) { Root[N]=Resolved; State[N]=2; }
    }
    std::map<size_t,PeRuntimeScope> Families;
    for(size_t I=0; I<Records.size(); ++I)
    {
        if(Root[I]==Invalid) { if(I<Original) ++Result.RejectedFunctions; continue; }
        const auto [B,E,U]=Records[I].Row;
        auto &Family=Families[Root[I]];
        Family.Entry=Image+std::get<0>(Records[Root[I]].Row);
        Family.Fragments.emplace_back(Image+B,Image+E);
    }
    for(auto &[RootId,Family]:Families)
    {
        auto &F=Family.Fragments;
        std::sort(F.begin(),F.end()); F.erase(std::unique(F.begin(),F.end()),F.end());
        bool Overlap=false;
        for(size_t I=1; I<F.size(); ++I) Overlap|=F[I].first<F[I-1].second;
        if(Overlap) { Result.RejectedFunctions+=F.size(); continue; }
        Result.Scopes.push_back(std::move(Family));
    }
    return Result;
}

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

PeSehMetadata recoverPeSehMetadata(const gtirb::Module &Module)
{
    PeSehMetadata Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        Result.Diagnostic = "SEH scope recovery applies only to PE32+ x64 modules";
        return Result;
    }
    const auto *Directories = Module.getAuxData<gtirb::schema::PeDataDirectories>();
    if(!Directories)
    {
        Result.Diagnostic = "PE data-directory auxiliary data is absent";
        return Result;
    }

    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
    if(ImageBase > std::numeric_limits<uint64_t>::max()
                         - std::numeric_limits<uint32_t>::max())
    {
        Result.Diagnostic = "PE image range overflows";
        return Result;
    }
    const PeRuntimeScopes RuntimeScopes = recoverPeRuntimeScopes(Module);
    if(RuntimeScopes.Scopes.empty())
    {
        Result.Diagnostic = "no validated PE runtime-function scopes";
        return Result;
    }
    const PeRuntimeScopeIndex ScopeIndex(RuntimeScopes.Scopes);
    ByteReader Reader(Module);

    struct Seed
    {
        uint64_t Table;
        size_t Scope;
    };
    std::map<uint32_t, std::vector<Seed>> Seeds;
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
        for(uint64_t Offset = 0; Offset < Size; Offset += 12)
        {
            ++Result.RuntimeFunctions;
            const auto Begin = Reader.read(Address + Offset, 4);
            const auto End = Reader.read(Address + Offset + 4, 4);
            const auto Unwind = Reader.read(Address + Offset + 8, 4);
            if(!Begin || !End || !Unwind || *Begin == 0 || *Begin >= *End
               || *Unwind == 0 || *Begin > std::numeric_limits<uint32_t>::max()
               || *End > std::numeric_limits<uint32_t>::max()
               || *Unwind > std::numeric_limits<uint32_t>::max())
            {
                continue;
            }
            const auto Owner = ScopeIndex.owner(ImageBase + *Begin);
            if(!Owner)
            {
                continue;
            }

            RuntimeFunction Runtime{static_cast<uint32_t>(*Begin),
                                    static_cast<uint32_t>(*End),
                                    static_cast<uint32_t>(*Unwind)};
            std::set<std::tuple<uint32_t, uint32_t, uint32_t>> Seen;
            for(size_t Depth = 0; Depth < MaxUnwindChain; ++Depth)
            {
                if(!Seen.emplace(Runtime.Begin, Runtime.End, Runtime.Unwind).second)
                {
                    break;
                }
                const uint32_t UnwindRva = Runtime.Unwind & ~uint32_t{3};
                const uint64_t UnwindAddress = ImageBase + UnwindRva;
                const auto VersionFlags = Reader.read(UnwindAddress, 1);
                const auto CodeCount = Reader.read(UnwindAddress + 2, 1);
                if(!VersionFlags || !CodeCount)
                {
                    break;
                }
                const uint8_t Version = static_cast<uint8_t>(*VersionFlags) & 7;
                const uint8_t Flags = static_cast<uint8_t>(*VersionFlags) >> 3;
                if((Version != 1 && Version != 2) || Flags > 7
                   || ((Flags & UnwindFlagChainInfo)
                       && (Flags & (UnwindFlagEHandler | UnwindFlagUHandler))))
                {
                    break;
                }
                const uint64_t CodesSize =
                    2 * ((*CodeCount + 1) & ~uint64_t{1});
                const uint64_t Tail = UnwindAddress + 4 + CodesSize;
                if(Flags & (UnwindFlagEHandler | UnwindFlagUHandler))
                {
                    const auto Handler = Reader.read(Tail, 4);
                    if(Handler && *Handler != 0
                       && *Handler <= std::numeric_limits<uint32_t>::max()
                       && Reader.executable(ImageBase + *Handler) == true)
                    {
                        Seeds[static_cast<uint32_t>(*Handler)].push_back(
                            {Tail + 4, *Owner});
                    }
                    break;
                }
                if(!(Flags & UnwindFlagChainInfo))
                {
                    break;
                }
                const auto ParentBegin = Reader.read(Tail, 4);
                const auto ParentEnd = Reader.read(Tail + 4, 4);
                const auto ParentUnwind = Reader.read(Tail + 8, 4);
                if(!ParentBegin || !ParentEnd || !ParentUnwind
                   || *ParentBegin == 0 || *ParentBegin >= *ParentEnd
                   || *ParentUnwind == 0
                   || *ParentBegin > std::numeric_limits<uint32_t>::max()
                   || *ParentEnd > std::numeric_limits<uint32_t>::max()
                   || *ParentUnwind > std::numeric_limits<uint32_t>::max())
                {
                    break;
                }
                Runtime = {static_cast<uint32_t>(*ParentBegin),
                           static_cast<uint32_t>(*ParentEnd),
                           static_cast<uint32_t>(*ParentUnwind)};
            }
        }
    }
    Result.CandidateHandlers = Seeds.size();

    struct TableGraph
    {
        std::map<uint64_t, PeSehRvaField> Fields;
    };
    struct Candidate
    {
        uint32_t HandlerRva{0};
        std::map<std::pair<uint64_t, size_t>, TableGraph> Tables;
        size_t Rejected{0};
    };
    constexpr uint64_t MaxScopeRecords = 10000;
    std::vector<Candidate> Candidates;
    for(const auto &[Handler, HandlerSeeds] : Seeds)
    {
        Candidate Item;
        Item.HandlerRva = Handler;
        std::set<std::pair<uint64_t, size_t>> UniqueSeeds;
        for(const Seed &Seed : HandlerSeeds)
        {
            if(!UniqueSeeds.emplace(Seed.Table, Seed.Scope).second)
            {
                continue;
            }
            const auto CountValue = Reader.read(Seed.Table, 4);
            if(!CountValue || *CountValue == 0 || *CountValue > MaxScopeRecords
               || *CountValue > (std::numeric_limits<uint64_t>::max() - 4) / 16)
            {
                ++Item.Rejected;
                continue;
            }
            const uint64_t TableSize = 4 + *CountValue * 16;
            if(!Reader.mapped(Seed.Table, TableSize)
               || Reader.executable(Seed.Table) != false
               || Seed.Scope >= RuntimeScopes.Scopes.size())
            {
                ++Item.Rejected;
                continue;
            }

            TableGraph Graph;
            bool Valid = true;
            for(uint64_t Index = 0; Index < *CountValue && Valid; ++Index)
            {
                const uint64_t Record = Seed.Table + 4 + Index * 16;
                const auto Begin = Reader.read(Record, 4);
                const auto End = Reader.read(Record + 4, 4);
                const auto HandlerAddress = Reader.read(Record + 8, 4);
                const auto JumpTarget = Reader.read(Record + 12, 4);
                if(!Begin || !End || !HandlerAddress || !JumpTarget
                   || *Begin == 0 || *Begin >= *End
                   || *Begin > std::numeric_limits<uint32_t>::max()
                   || *End > std::numeric_limits<uint32_t>::max()
                   || *HandlerAddress > std::numeric_limits<uint32_t>::max()
                   || *JumpTarget > std::numeric_limits<uint32_t>::max())
                {
                    Valid = false;
                    break;
                }
                const uint64_t BeginAddress = ImageBase + *Begin;
                const uint64_t EndAddress = ImageBase + *End;
                if(!RuntimeScopes.Scopes[Seed.Scope].covers(BeginAddress,
                                                            EndAddress)
                   || Reader.executable(BeginAddress) != true
                   || Reader.executable(EndAddress - 1) != true)
                {
                    Valid = false;
                    break;
                }
                const auto AddField = [&](uint64_t Source, uint64_t Rva,
                                          PeSehFieldKind Kind) {
                    if(Rva == 0)
                    {
                        return true;
                    }
                    const uint64_t Target = ImageBase + Rva;
                    if(Reader.executable(Target) != true)
                    {
                        return false;
                    }
                    const PeSehRvaField Field{Source, Target, Kind};
                    auto [It, Inserted] = Graph.Fields.emplace(Source, Field);
                    return Inserted || (It->second.Target == Target
                                        && It->second.Kind == Kind);
                };
                Valid = AddField(Record, *Begin, PeSehFieldKind::Begin)
                     && AddField(Record + 4, *End, PeSehFieldKind::End);
                // HandlerAddress 0 and 1 are architectural filter sentinels,
                // not RVAs.  Every larger value must name executable code.
                if(Valid && *HandlerAddress > 1)
                {
                    Valid = AddField(Record + 8, *HandlerAddress,
                                     PeSehFieldKind::Handler);
                }
                if(Valid && *JumpTarget != 0)
                {
                    const uint64_t JumpAddress = ImageBase + *JumpTarget;
                    Valid = RuntimeScopes.Scopes[Seed.Scope].contains(JumpAddress)
                         && AddField(Record + 12, *JumpTarget,
                                     PeSehFieldKind::JumpTarget);
                }
            }
            if(!Valid || Graph.Fields.empty())
            {
                ++Item.Rejected;
                continue;
            }
            Item.Tables.emplace(std::make_pair(Seed.Table, Seed.Scope),
                                std::move(Graph));
        }
        Candidates.push_back(std::move(Item));
    }
    std::map<uint64_t, PeSehRvaField> Combined;
    std::vector<std::pair<uint64_t, size_t>> AcceptedHandlers;
    for(const Candidate &Item : Candidates)
    {
        const uint64_t HandlerAddress = ImageBase + Item.HandlerRva;
        const bool Named = symbolNamesSpecificHandler(Module, HandlerAddress);
        // A binary may legitimately use both __C_specific_handler and its
        // noexcept variant.  Selecting only the numerically largest family
        // drops the other one's relocation-bearing scope records.  Accept
        // each family independently when every unique handler tail parses as
        // a complete scope table.  Without a surviving handler name, require
        // several independent tables so a single coincidental DWORD sequence
        // cannot establish a language-specific metadata format.
        if(Item.Rejected != 0 || Item.Tables.empty()
           || (!Named && Item.Tables.size() < 4))
        {
            continue;
        }
        AcceptedHandlers.emplace_back(HandlerAddress, Item.Tables.size());
        for(const auto &[Key, Graph] : Item.Tables)
        {
            (void)Key;
            for(const auto &[Source, Field] : Graph.Fields)
            {
                auto [It, Inserted] = Combined.emplace(Source, Field);
                if(!Inserted
                   && (It->second.Target != Field.Target
                       || It->second.Kind != Field.Kind))
                {
                    Result.Diagnostic =
                        "conflicting fields across x64 C scope handler families";
                    return Result;
                }
            }
        }
    }
    if(AcceptedHandlers.empty() || Combined.empty())
    {
        Result.Diagnostic = "no independently validated x64 C scope handler family";
        return Result;
    }
    Result.Accepted = true;
    Result.HandlerFamilies = AcceptedHandlers.size();
    Result.Handler = AcceptedHandlers.size() == 1
                         ? AcceptedHandlers.front().first
                         : 0;
    for(const auto &[HandlerAddress, Tables] : AcceptedHandlers)
    {
        (void)HandlerAddress;
        Result.ScopeTables += Tables;
    }
    Result.Fields.reserve(Combined.size());
    for(const auto &[Source, Field] : Combined)
    {
        (void)Source;
        Result.Fields.push_back(Field);
    }
    std::ostringstream Message;
    Message << "accepted x64 C scope handler families="
            << Result.HandlerFamilies << ": tables=" << Result.ScopeTables
            << " fields=" << Result.Fields.size() << " handlers=";
    for(size_t Index = 0; Index < AcceptedHandlers.size(); ++Index)
    {
        if(Index != 0)
        {
            Message << ',';
        }
        Message << "0x" << std::hex << AcceptedHandlers[Index].first
                << std::dec << '/' << AcceptedHandlers[Index].second;
    }
    Result.Diagnostic = Message.str();
    return Result;
}

std::string peEhSourceLabel(uint64_t Source)
{
    std::ostringstream Name;
    Name << "$L_" << std::hex << std::nouppercase << Source;
    return Name.str();
}

PeEhIntegrationStats addPeEhBoundariesAndSourceSymbols(
    gtirb::Context &Context, gtirb::Module &Module,
    const PeEhMetadata &Metadata, std::set<gtirb::Addr> &DataBoundaries)
{
    PeEhIntegrationStats Stats;
    if(!Metadata.Accepted)
    {
        return Stats;
    }
    std::set<gtirb::Addr> Boundaries;
    std::set<gtirb::Addr> LabelCandidates;
    for(const PeEhObject &Object : Metadata.Objects)
    {
        // Every validated FH4 map is an independently RVA-addressed,
        // self-delimiting metadata object.  Its boundary is intrinsic to the
        // PE encoding and does not depend on an analyzer/source label.
        Boundaries.insert(gtirb::Addr(Object.Address));
    }
    for(const PeEhRvaField &Field : Metadata.Fields)
    {
        if(Field.Kind != PeEhFieldKind::UnwindFuncInfo)
        {
            Boundaries.insert(gtirb::Addr(Field.Source));
            LabelCandidates.insert(gtirb::Addr(Field.Source));
        }
    }
    for(gtirb::Addr Boundary : Boundaries)
    {
        const bool Inserted = DataBoundaries.insert(Boundary).second;
        if(Inserted)
        {
            ++Stats.Boundaries;
        }
        if(Inserted && LabelCandidates.count(Boundary) != 0
           && Module.findSymbols(Boundary).empty())
        {
            Module.addSymbol(Context, Boundary,
                             peEhSourceLabel(static_cast<uint64_t>(Boundary)));
            ++Stats.Symbols;
        }
    }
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
