//===- PeReader.cpp  --------------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2020 GrammaTech, Inc.
//
//  This code is licensed under the GNU Affero General Public License
//  as published by the Free Software Foundation, either version 3 of
//  the License, or (at your option) any later version. See the
//  LICENSE.txt file in the project root for license terms or visit
//  https://www.gnu.org/licenses/agpl.txt.
//
//  This program is distributed in the hope that it will be useful,
//  but WITHOUT ANY WARRANTY; without even the implied warranty of
//  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
//  GNU Affero General Public License for more details.
//
//  This project is sponsored by the Office of Naval Research, One Liberty
//  Center, 875 N. Randolph Street, Arlington, VA 22203 under contract #
//  N68335-17-C-0700.  The content of the information does not necessarily
//  reflect the position or policy of the Government and no official
//  endorsement should be inferred.
//
//===----------------------------------------------------------------------===//
#include <LIEF/PE/enums.h>
#include <LIEF/PE/DataDirectory.hpp>
#include <LIEF/PE/TLS.hpp>

#include <boost/filesystem.hpp>
#include <boost/uuid/uuid_io.hpp>

#include <algorithm>
#include <cctype>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>

namespace fs = boost::filesystem;
#include "PeReader.h"

using GTIRB = GtirbBuilder::GTIRB;

namespace
{
std::string toLower(std::string S)
{
    std::transform(S.begin(), S.end(), S.begin(), [](unsigned char C) {
        return static_cast<char>(std::tolower(C));
    });
    return S;
}

std::vector<std::string> splitTsv(const std::string &Line)
{
    std::vector<std::string> Fields;
    size_t Begin = 0;
    while(Begin <= Line.size())
    {
        size_t End = Line.find('\t', Begin);
        Fields.push_back(Line.substr(Begin, End == std::string::npos ? std::string::npos
                                                                    : End - Begin));
        if(End == std::string::npos)
        {
            break;
        }
        Begin = End + 1;
    }
    return Fields;
}

std::unordered_map<uint64_t, std::pair<std::string, std::string>>
loadAnalyzerImportNames(const std::string &Path)
{
    std::unordered_map<uint64_t, std::pair<std::string, std::string>> Result;
    if(Path.empty())
    {
        return Result;
    }

    std::ifstream Input(Path);
    if(!Input)
    {
        std::cerr << "WARNING: could not open analyzer imports TSV: " << Path << "\n";
        return Result;
    }

    std::string Line;
    while(std::getline(Input, Line))
    {
        if(!Line.empty() && Line.back() == '\r')
        {
            Line.pop_back();
        }
        if(Line.empty() || Line.front() == '#')
        {
            continue;
        }

        // library, symbol, external_address, ref_from_va, ref_type,
        // from_section, from_kind
        std::vector<std::string> Fields = splitTsv(Line);
        if(Fields.size() < 7 || Fields[0].empty() || Fields[1].empty()
           || Fields[3].size() < 3 || Fields[3].compare(0, 2, "0x") != 0)
        {
            continue;
        }

        try
        {
            uint64_t Address = std::stoull(Fields[3].substr(2), nullptr, 16);
            Result.emplace(Address, std::make_pair(Fields[0], Fields[1]));
        }
        catch(const std::exception &)
        {
            continue;
        }
    }
    return Result;
}

bool endsWithStdcallSuffix(const std::string &S)
{
    size_t At = S.rfind('@');
    if(At == std::string::npos || At + 1 == S.size())
    {
        return false;
    }
    return std::all_of(S.begin() + At + 1, S.end(), [](unsigned char C) {
        return std::isdigit(C) != 0;
    });
}

uint32_t readBE32(const std::vector<uint8_t> &Data, size_t Off)
{
    return (static_cast<uint32_t>(Data[Off]) << 24) | (static_cast<uint32_t>(Data[Off + 1]) << 16)
           | (static_cast<uint32_t>(Data[Off + 2]) << 8) | static_cast<uint32_t>(Data[Off + 3]);
}

std::string archiveIdent(const char *Ident)
{
    std::string S(Ident, 16);
    size_t End = S.find_last_not_of(' ');
    if(End == std::string::npos)
    {
        return "";
    }
    S.resize(End + 1);
    if(!S.empty() && S.back() == '/')
    {
        S.pop_back();
    }
    return S;
}

std::vector<std::string> readCoffArchiveSymbols(const fs::path &Path)
{
    std::ifstream Stream(Path.string(), std::ios::in | std::ios::binary);
    if(!Stream)
    {
        return {};
    }

    char Magic[8];
    Stream.read(Magic, sizeof(Magic));
    if(!Stream || std::string(Magic, sizeof(Magic)) != "!<arch>\n")
    {
        return {};
    }

    char Header[60];
    Stream.read(Header, sizeof(Header));
    if(!Stream || std::string(Header + 58, 2) != "`\n" || archiveIdent(Header) != "")
    {
        return {};
    }

    std::string SizeText(Header + 48, 10);
    size_t Size = std::strtoull(SizeText.c_str(), nullptr, 10);
    std::vector<uint8_t> Data(Size);
    Stream.read(reinterpret_cast<char *>(Data.data()), Data.size());
    if(!Stream || Data.size() < 4)
    {
        return {};
    }

    uint32_t Count = readBE32(Data, 0);
    size_t Strings = 4 + static_cast<size_t>(Count) * 4;
    if(Strings > Data.size())
    {
        return {};
    }

    std::vector<std::string> Symbols;
    for(size_t Pos = Strings; Pos < Data.size();)
    {
        size_t End = Pos;
        while(End < Data.size() && Data[End] != 0)
        {
            ++End;
        }
        if(End > Pos)
        {
            Symbols.emplace_back(reinterpret_cast<const char *>(Data.data() + Pos), End - Pos);
        }
        Pos = End + 1;
    }
    return Symbols;
}

bool stdcallImportCandidate(const std::string &ArchiveSymbol, std::string &RawName,
                            std::string &DecoratedName)
{
    std::string S = ArchiveSymbol;
    static const std::string ImpPrefix = "__imp__";
    if(S.compare(0, ImpPrefix.size(), ImpPrefix) == 0)
    {
        S.erase(0, ImpPrefix.size());
    }

    if(!endsWithStdcallSuffix(S))
    {
        return false;
    }

    size_t At = S.rfind('@');
    std::string Base = S.substr(0, At);
    if(Base.empty() || Base[0] == '?' || Base[0] == '@')
    {
        return false;
    }

    if(Base[0] == '_')
    {
        Base.erase(0, 1);
    }
    if(Base.empty())
    {
        return false;
    }

    RawName = Base;
    DecoratedName = Base + S.substr(At);
    return true;
}

void addIfDirectory(std::vector<fs::path> &Dirs, const fs::path &Dir)
{
    if(Dir.empty() || !fs::is_directory(Dir))
    {
        return;
    }
    fs::path Canonical = fs::absolute(Dir);
    if(std::find(Dirs.begin(), Dirs.end(), Canonical) == Dirs.end())
    {
        Dirs.push_back(Canonical);
    }
}

void addEnvDirs(std::vector<fs::path> &Dirs, const char *Name)
{
    const char *Value = std::getenv(Name);
    if(!Value)
    {
        return;
    }
    std::string All(Value);
    size_t Pos = 0;
    while(Pos <= All.size())
    {
        size_t Next = All.find(';', Pos);
        std::string Part = All.substr(Pos, Next == std::string::npos ? std::string::npos : Next - Pos);
        if(!Part.empty())
        {
            addIfDirectory(Dirs, fs::path(Part));
        }
        if(Next == std::string::npos)
        {
            break;
        }
        Pos = Next + 1;
    }
}

void addWindowsSdkLibDirs(std::vector<fs::path> &Dirs, const std::string &Arch)
{
    std::vector<fs::path> Roots;
    if(const char *SdkDir = std::getenv("WindowsSdkDir"))
    {
        Roots.emplace_back(SdkDir);
    }
    Roots.emplace_back("C:/Program Files (x86)/Windows Kits/10");

    for(const fs::path &Root : Roots)
    {
        fs::path LibRoot = Root / "Lib";
        if(!fs::is_directory(LibRoot))
        {
            continue;
        }
        std::vector<fs::path> Versions;
        for(fs::directory_iterator It(LibRoot), End; It != End; ++It)
        {
            if(fs::is_directory(It->path()))
            {
                Versions.push_back(It->path());
            }
        }
        std::sort(Versions.begin(), Versions.end());
        for(auto It = Versions.rbegin(); It != Versions.rend(); ++It)
        {
            addIfDirectory(Dirs, *It / "um" / Arch);
        }
    }
}

std::vector<fs::path> importLibrarySearchDirs(const std::string &BinaryPath, const std::string &Arch)
{
    std::vector<fs::path> Dirs;
    fs::path Input(BinaryPath);
    addIfDirectory(Dirs, fs::current_path() / "lib");
    addIfDirectory(Dirs, Input.parent_path() / "lib");
    addWindowsSdkLibDirs(Dirs, Arch);
    addEnvDirs(Dirs, "LIB");
    return Dirs;
}

std::unordered_map<std::string, std::string> loadImportDecorations(
    const std::string &BinaryPath, const std::vector<std::string> &Libraries, const std::string &Arch)
{
    std::unordered_map<std::string, std::string> Result;
    std::vector<fs::path> Dirs = importLibrarySearchDirs(BinaryPath, Arch);

    for(const std::string &Library : Libraries)
    {
        std::string LibBase = fs::path(Library).replace_extension("").string();
        std::string LibFile = LibBase + ".lib";
        for(const fs::path &Dir : Dirs)
        {
            fs::path Candidate = Dir / LibFile;
            if(!fs::exists(Candidate))
            {
                continue;
            }
            size_t Before = Result.size();
            for(const std::string &Symbol : readCoffArchiveSymbols(Candidate))
            {
                std::string RawName;
                std::string DecoratedName;
                if(stdcallImportCandidate(Symbol, RawName, DecoratedName))
                {
                    Result.emplace(toLower(LibBase) + "!" + RawName, DecoratedName);
                }
            }
            if(Result.size() != Before)
            {
                break;
            }
        }
    }
    return Result;
}
} // namespace

PeReader::PeReader(std::string Path, std::string Name, std::shared_ptr<gtirb::Context> Context,
                   gtirb::IR *IR, std::shared_ptr<LIEF::Binary> Binary,
                   const std::string &AnalyzerImportsPath)
    : GtirbBuilder(Path, Name, Context, IR, Binary)
{
    Pe = std::dynamic_pointer_cast<LIEF::PE::Binary>(Binary);
    assert(Pe && "Expected PE");
    AnalyzerImportNames = loadAnalyzerImportNames(AnalyzerImportsPath);
    if(!AnalyzerImportsPath.empty())
    {
        std::cerr << "Loaded analyzer import names: " << AnalyzerImportNames.size() << "\n";
    }
};

void PeReader::build()
{
    // TODO: Add support for Control Flow Guard.
    if(Pe->optional_header().has(LIEF::PE::OptionalHeader::DLL_CHARACTERISTICS::GUARD_CF))
    {
        std::cerr << "WARNING: Input binary has Control Flow Guard enabled. (unsupported)\n";
    }
    // TODO: Add support for Profile Guided Optimization (POGO).
    for(const auto &Debug : Pe->debug())
    {
        if(LIEF::PE::Pogo::classof(&Debug))
        {
            std::cerr << "WARNING: Input binary compiled with Profile Guided Optimization. "
                         "(unsupported)\n";
        }
    }
    return GtirbBuilder::build();
}

void PeReader::initModule()
{
    gtirb::Addr ImageBase = gtirb::Addr(Pe->optional_header().imagebase());
    Module->setPreferredAddr(ImageBase);
    GtirbBuilder::initModule();
}

void PeReader::buildSections()
{
    std::map<gtirb::UUID, std::tuple<uint64_t, uint64_t>> SectionProperties;

    for(auto &Section : Pe->sections())
    {
        using Flags = LIEF::PE::Section::CHARACTERISTICS;
        bool Executable = Section.has_characteristic(Flags::MEM_EXECUTE);
        bool Readable = Section.has_characteristic(Flags::MEM_READ);
        bool Writable = Section.has_characteristic(Flags::MEM_WRITE);
        bool Initialized = !Section.has_characteristic(Flags::CNT_UNINITIALIZED_DATA);
        bool Discardable = Section.has_characteristic(Flags::MEM_DISCARDABLE);
        bool Allocated = Readable;

        // Skip sections that are not loaded into memory.
        if(!Allocated || Discardable)
        {
            continue;
        }

        std::string SectionName = Section.name();
        bool IsExceptionDirectory = false;
        for(const auto &Directory : Pe->data_directories())
        {
            if(std::string(LIEF::PE::to_string(Directory.type())) == "EXCEPTION_TABLE"
               && Directory.RVA() == Section.virtual_address()
               && Directory.size() == Section.virtual_size())
            {
                IsExceptionDirectory = true;
                SectionName = "PDATA";
                break;
            }
        }
        if(SectionName == ".rdata" && Initialized && Readable && !Writable && !Executable)
        {
            SectionName = "CONST";
        }

        gtirb::Section *S = Module->addSection(*Context, SectionName);

        // Add section flags to GTIRB Section.
        if(Allocated)
        {
            S->addFlag(gtirb::SectionFlag::Loaded);
            S->addFlag(gtirb::SectionFlag::Readable);
        }
        if(Executable)
        {
            S->addFlag(gtirb::SectionFlag::Executable);
        }
        if(Writable)
        {
            S->addFlag(gtirb::SectionFlag::Writable);
        }
        if(Initialized)
        {
            S->addFlag(gtirb::SectionFlag::Initialized);
        }

        // Add named section to GTIRB Module.
        gtirb::Addr ImageBase = gtirb::Addr(Pe->optional_header().imagebase());
        gtirb::Addr Addr = gtirb::Addr(ImageBase + Section.virtual_address());
        uint64_t Size = Section.virtual_size();
        if(Initialized)
        {
            // Add allocated section contents to a single, contiguous ByteInterval.
            LIEF::span<const uint8_t> Bytes = Section.content();
            // IMAGE_RUNTIME_FUNCTION_ENTRY arrays are described by VirtualSize.
            // FileAlignment may leave extra bytes in SizeOfRawData; those bytes
            // are not part of the exception directory and must not become
            // printable/symbolizable PDATA records.
            const uint64_t InitializedSize =
                IsExceptionDirectory ? std::min<uint64_t>(Bytes.size(), Size) : Bytes.size();
            S->addByteInterval(*Context, Addr, Bytes.begin(), Bytes.begin() + InitializedSize,
                               Size, InitializedSize);
        }
        else
        {
            // Add an uninitialized section.
            S->addByteInterval(*Context, Addr, Size, 0);
        }

        SectionProperties[S->getUUID()] = {0, Section.characteristics()};
    }
    Module->addAuxData<gtirb::schema::SectionProperties>(std::move(SectionProperties));
}

void PeReader::buildSymbols()
{
    std::vector<gtirb::UUID> ImportedSymbols;
    std::vector<gtirb::UUID> ExportedSymbols;
    // Some binaries can have duplicated import entries
    // but we want to avoid creating duplicated symbols.
    std::set<std::string> ImportedNames;
    auto AddProxySymbol = [&](const std::string &Name, bool MarkImported) {
        if(!ImportedNames.count(Name))
        {
            gtirb::Symbol *Symbol = Module->addSymbol(*Context, Name);
            Symbol->setReferent(Module->addProxyBlock(*Context));
            if(MarkImported)
            {
                ImportedSymbols.push_back(Symbol->getUUID());
            }
            ImportedNames.insert(Name);
        }
    };

    // MASM treats __ImageBase as a linker-defined external symbol.  Model it
    // as a proxy from the start so the later PE symbolization pass reuses this
    // symbol instead of creating an integral symbol at the preferred address.
    // Having both forms makes pprinter emit an EXTERN and an equate with the
    // same name, which ml rejects as a symbol redefinition.
    AddProxySymbol(isa() == gtirb::ISA::IA32 ? "___ImageBase" : "__ImageBase", false);

    // The MSVC linker discovers an existing PE TLS directory through the
    // architecture-specific _tls_used symbol.  Without this symbol the
    // directory bytes are still printed, but LINK omits the TLS data-directory
    // entry and the loader never runs the callbacks or initializes _tls_index.
    // Recover the linker-defined TLS symbol directly from the PE TLS directory
    // instead of relying on debug symbols or analyzer hints. Empty-callback
    // IA32 directories still require it so the loader initializes the template.
    if(Pe->has_tls() && (!Pe->tls()->callbacks().empty() || isa() == gtirb::ISA::IA32))
    {
        const LIEF::PE::TLS *Tls = Pe->tls();
        if(Tls->has_data_directory() && Tls->directory()->RVA() != 0)
        {
            uint64_t Address = Pe->optional_header().imagebase() + Tls->directory()->RVA();
            gtirb::Symbol *TlsUsed =
                Module->addSymbol(*Context, gtirb::Addr(Address), "_tls_used");
            // MASM must emit PUBLIC for LINK to discover this linker contract
            // symbol.  The PE pprinter uses PeExportedSymbols as its PUBLIC
            // symbol set; without a .def file this does not export it from the
            // rebuilt image.
            ExportedSymbols.push_back(TlsUsed->getUUID());
        }
    }

    for(auto &Entry : importEntries())
    {
        std::string &Function = std::get<2>(Entry);
        AddProxySymbol(Function, true);
        if(Function.find('@') != std::string::npos)
        {
            AddProxySymbol("__imp__" + Function, false);
        }
    }
    for(auto &Entry : exportEntries())
    {
        gtirb::Addr Addr(std::get<0>(Entry));
        std::string &Name = std::get<2>(Entry);
        gtirb::Symbol *Symbol = Module->addSymbol(*Context, Addr, Name);
        ExportedSymbols.push_back(Symbol->getUUID());
    }
    Module->addAuxData<gtirb::schema::PeImportedSymbols>(std::move(ImportedSymbols));
    Module->addAuxData<gtirb::schema::PeExportedSymbols>(std::move(ExportedSymbols));
}

void PeReader::addEntryBlock()
{
    gtirb::Addr ImageBase = gtirb::Addr(Pe->optional_header().imagebase());
    gtirb::Addr Entry = gtirb::Addr(ImageBase + Pe->optional_header().addressof_entrypoint());
    if(auto It = Module->findByteIntervalsOn(Entry); !It.empty())
    {
        if(gtirb::ByteInterval &Interval = *It.begin(); Interval.getAddress())
        {
            uint64_t Offset = Entry - *Interval.getAddress();
            gtirb::CodeBlock *Block = Interval.addBlock<gtirb::CodeBlock>(*Context, Offset, 0);
            Module->setEntryPoint(Block);
        }
    }
}

void PeReader::addAuxData()
{
    // Add `binaryType' aux data table.
    bool DLL = Pe->header().has_characteristic(LIEF::PE::Header::CHARACTERISTICS::DLL);
    std::string Subsystem = LIEF::PE::to_string(Pe->optional_header().subsystem());
    std::vector<std::string> BinaryType = {"EXEC", DLL ? "DLL" : "EXE", Subsystem};
    Module->addAuxData<gtirb::schema::BinaryType>(std::move(BinaryType));

    // Add `libraries' aux data table.
    Module->addAuxData<gtirb::schema::Libraries>(Pe->imported_libraries());

    // TODO: Add `libraryPaths' aux data table.
    Module->addAuxData<gtirb::schema::LibraryPaths>({});

    // Add `relocations' aux data table.
    std::set<auxdata::Relocation> Relocations;
    uint64_t ImageBase = Pe->optional_header().imagebase();
    for(auto &Relocation : Pe->relocations())
    {
        for(auto &Entry : Relocation.entries())
        {
            std::string Type = LIEF::PE::to_string(Entry.type());
            Relocations.insert({ImageBase + Entry.address(), Type, "", 0, 0, "", ""});
        }
    }
    Module->addAuxData<gtirb::schema::Relocations>(std::move(Relocations));

    // Add `peImportEntries' aux data table.
    Module->addAuxData<gtirb::schema::ImportEntries>(importEntries());

    // Add `peExportEntries' aux data table.
    Module->addAuxData<gtirb::schema::ExportEntries>(exportEntries());

    // Do not embed PE resources into GTIRB. This pipeline keeps resources
    // outside the ASM/GTIRB path and links them separately.
    Module->addAuxData<gtirb::schema::PeResources>(std::vector<auxdata::PeResource>{});

    // Add `peDataDirectories` aux data table.
    Module->addAuxData<gtirb::schema::PeDataDirectories>(dataDirectories());

    // Add `peDebugData` aux data table.
    Module->addAuxData<gtirb::schema::PeDebugData>(debugData());

    // Add `peLoadConfig` aux data table.
    if(Pe->has_configuration())
    {
        std::map<std::string, uint64_t> PeLoadConfig;

        auto *LoadConfiguration = Pe->load_configuration();
        if(auto SEHandlerTable = LoadConfiguration->se_handler_table())
        {
            PeLoadConfig.insert({"SEHandlerTable", *SEHandlerTable});
        }
        if(auto SEHandlerCount = LoadConfiguration->se_handler_count())
        {
            PeLoadConfig.insert({"SEHandlerCount", *SEHandlerCount});
        }

        Module->addAuxData<gtirb::schema::PeLoadConfig>(std::move(PeLoadConfig));
    }

    // Add `overlay` aux data table.
    if(auto Overlay = Pe->overlay(); Overlay.size() > 0)
    {
        Module->addAuxData<gtirb::schema::Overlay>(std::vector(Overlay.begin(), Overlay.end()));
    }
}

std::vector<auxdata::PeResource> PeReader::resources()
{
    auto writeToStream = [](std::stringstream &ss, auto d, int n) {
        ss.write(reinterpret_cast<const char *>(&d), n);
    };

    std::vector<auxdata::PeResource> CollectedResources;

    if(Pe->has_resources())
    {
        const LIEF::PE::ResourceNode *ResourceNode = Pe->resources();

        const uint8_t Header[] = {0x00, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00, 0xff, 0xff, 0x00,
                                  0x00, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                                  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00};
        auto ResourceDir = dynamic_cast<const LIEF::PE::ResourceDirectory *>(ResourceNode);
        for(auto &TypeNode : ResourceNode->childs())
        {
            for(auto &IdNode : TypeNode.childs())
            {
                for(auto &LanguageNode : IdNode.childs())
                {
                    if(LanguageNode.is_data())
                    {
                        auto DataNode = dynamic_cast<LIEF::PE::ResourceData *>(&LanguageNode);
                        std::stringstream ss;

                        // 32b data length
                        uint32_t Tmp = DataNode->content().size();
                        uint16_t Tmp16 = 0;
                        writeToStream(ss, Tmp, 4);

                        // 32b Header length
                        uint32_t HeaderLen = 0x18;
                        int NameLen = 4, TypeLen = 4, PaddingLen = 0;
                        if(TypeNode.has_name())
                            TypeLen = ((TypeNode.name().size() + 1) * sizeof(uint16_t));
                        if(IdNode.has_name())
                            NameLen = ((IdNode.name().size() + 1) * sizeof(uint16_t));
                        HeaderLen += NameLen + TypeLen;
                        if(HeaderLen % 4 == 2)
                            PaddingLen = 2;
                        HeaderLen += PaddingLen;
                        writeToStream(ss, HeaderLen, 4);

                        // 32b type id, or unicode type name
                        if(TypeNode.has_name())
                        {
                            std::u16string n = TypeNode.name();
                            ss.write(reinterpret_cast<char *>(n.data()), TypeLen);
                        }
                        else
                        {
                            Tmp16 = 0xffff;
                            writeToStream(ss, Tmp16, 2);
                            Tmp16 = (uint16_t)TypeNode.id();
                            writeToStream(ss, Tmp16, 2);
                        }

                        // 32b id, or unicode name
                        if(IdNode.has_name())
                        {
                            std::u16string n = IdNode.name();
                            ss.write(reinterpret_cast<char *>(n.data()), NameLen);
                        }
                        else
                        {
                            Tmp16 = 0xffff;
                            writeToStream(ss, Tmp16, 2);
                            Tmp16 = (uint16_t)IdNode.id();
                            writeToStream(ss, Tmp16, 2);
                        }

                        // padding?
                        if(PaddingLen == 2)
                        {
                            Tmp16 = 0x0000;
                            writeToStream(ss, Tmp16, 2);
                        }

                        // uint32_t DataVersion;
                        // TODO : How is this different that the below 'version' field?
                        Tmp = ResourceDir->major_version() << 16 | ResourceDir->minor_version();
                        writeToStream(ss, Tmp, 4);

                        // uint16_t MemoryFlags;
                        // Reserved for backwards compatibility.  Determined empirically from some
                        // examples.
                        Tmp16 = 0x1030;
                        writeToStream(ss, Tmp16, 2);

                        // uint16_t LanguageId;
                        Tmp16 = LanguageNode.id();
                        writeToStream(ss, Tmp16, 2);

                        // uint32_t Version;
                        Tmp = ResourceDir->major_version() << 16 | ResourceDir->minor_version();
                        writeToStream(ss, Tmp, 4);

                        // uint32_t Characteristics;
                        Tmp = ResourceDir->characteristics();
                        writeToStream(ss, Tmp, 4);

                        auto DataFromLIEF = DataNode->content();

                        // LIEF ResourceData node 'offset' member is the offset in the file image of
                        // the resource data.  We need to identify it in the byte-intervals via EA.
                        // EA = <data offset> - <section image offset> + <section RVA> + <image
                        // base>
                        auto ResourceSection = Pe->section_from_offset(DataNode->offset());
                        uint64_t DataEA = DataNode->offset() - ResourceSection->offset()
                                          + ResourceSection->virtual_address()
                                          + Pe->optional_header().imagebase();
                        auto DataBIs = Module->findByteIntervalsOn(gtirb::Addr(DataEA));
                        if(DataBIs)
                        {
                            uint64_t BiOffset =
                                DataEA
                                - static_cast<uint64_t>(DataBIs.front().getAddress().value());
                            gtirb::Offset GtirbOffset =
                                gtirb::Offset(DataBIs.front().getUUID(), BiOffset);
                            std::vector<uint8_t> HeaderVec;
                            for(char c : ss.str())
                                HeaderVec.push_back(c);

                            const uint8_t *DataInBI =
                                reinterpret_cast<const uint8_t *>(
                                    DataBIs.front().rawBytes<const uint8_t *>())
                                + BiOffset;

                            // sanity check
                            if(memcmp(DataNode->content().data(), DataInBI,
                                      DataNode->content().size())
                               != 0)
                            {
                                std::cerr << "WARNING: PE Resource data in IR does not match data "
                                             "in original.\n";
                            }

                            // Add the resource to the vector to be added as the aux data
                            CollectedResources.push_back(
                                {HeaderVec, GtirbOffset, DataFromLIEF.size()});
                        }
                        else
                            std::cerr << "WARNING: No byte interval found for resource, resource "
                                         "data will be incomplete.\n";
                    }
                }
            }
        }
    }

    return CollectedResources;
}

std::vector<auxdata::PeImportEntry> PeReader::importEntries()
{
    std::vector<auxdata::PeImportEntry> ImportEntries;
    std::vector<std::string> Libraries;
    for(auto &Import : Pe->imports())
    {
        Libraries.push_back(Import.name());
    }
    std::unordered_map<std::string, std::string> ImportDecorations;
    if(isa() == gtirb::ISA::IA32)
    {
        ImportDecorations = loadImportDecorations(Path, Libraries, "x86");
    }
    if(std::getenv("DDISASM_DEBUG_IMPORT_DECORATIONS"))
    {
        std::cerr << "PE import decorations loaded: " << ImportDecorations.size() << "\n";
        for(const std::string &Name : {"kernel32!GetTickCount", "opengl32!glClear",
                                       "user32!SetWindowTextA"})
        {
            auto It = ImportDecorations.find(Name);
            if(It != ImportDecorations.end())
            {
                std::cerr << "  " << Name << " -> " << It->second << "\n";
            }
        }
        int Printed = 0;
        for(const auto &[Key, Value] : ImportDecorations)
        {
            std::string LowerKey = toLower(Key);
            if(LowerKey.find("gettick") != std::string::npos
               || LowerKey.find("glclear") != std::string::npos
               || LowerKey.find("setwindowtext") != std::string::npos)
            {
                std::cerr << "  candidate " << Key << " -> " << Value << "\n";
                if(++Printed >= 12)
                {
                    break;
                }
            }
        }
    }

    for(auto &Import : Pe->imports())
    {
        uint64_t ImageBase = Pe->optional_header().imagebase();
        for(auto &Entry : Import.entries())
        {
            std::string ImportName = fs::path(Import.name()).replace_extension("").string();
            int64_t Ordinal = Entry.is_ordinal() ? Entry.ordinal() : -1;
            std::string Function = Entry.is_ordinal()
                                       ? ImportName + '@' + std::to_string(Entry.ordinal())
                                       : Entry.name();
            uint64_t IatAddress = ImageBase + Entry.iat_address();
            auto AnalyzerIt = AnalyzerImportNames.find(IatAddress);
            if(AnalyzerIt != AnalyzerImportNames.end()
               && toLower(fs::path(AnalyzerIt->second.first).replace_extension("").string())
                      == toLower(ImportName))
            {
                Function = AnalyzerIt->second.second;
            }
            if(Function.find('@') == std::string::npos)
            {
                auto It = ImportDecorations.find(toLower(ImportName) + "!" + Function);
                if(It != ImportDecorations.end())
                {
                    Function = It->second;
                }
            }
            ImportEntries.push_back({IatAddress, Ordinal, Function, Import.name()});
        }
    }
    return ImportEntries;
}

std::vector<auxdata::PeExportEntry> PeReader::exportEntries()
{
    std::vector<auxdata::PeExportEntry> ExportEntries;
    if(Pe->has_exports())
    {
        uint64_t ImageBase = Pe->optional_header().imagebase();
        for(auto &Entry : Pe->get_export()->entries())
        {
            ExportEntries.push_back({ImageBase + Entry.address(), Entry.ordinal(), Entry.name()});
        }
    }
    return ExportEntries;
}

std::vector<auxdata::PeDataDirectory> PeReader::dataDirectories()
{
    std::vector<auxdata::PeDataDirectory> DataDirectories;

    uint64_t ImageBase = Pe->optional_header().imagebase();
    for(auto &Entry : Pe->data_directories())
    {
        std::string Type = LIEF::PE::to_string(Entry.type());
        DataDirectories.push_back({Type, ImageBase + Entry.RVA(), Entry.size()});
    }

    return DataDirectories;
}

std::vector<auxdata::PeDebugData> PeReader::debugData()
{
    std::vector<auxdata::PeDebugData> DebugData;

    uint64_t ImageBase = Pe->optional_header().imagebase();
    for(auto &Debug : Pe->debug())
    {
        std::string Type = LIEF::PE::to_string(Debug.type());
        DebugData.push_back({Type, ImageBase + Debug.addressof_rawdata(), Debug.sizeof_data()});
    }

    return DebugData;
}
