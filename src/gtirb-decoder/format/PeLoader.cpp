//===- PeLoader.cpp ---------------------------------------------*- C++ -*-===//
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
#include "PeLoader.h"

#include <algorithm>
#include <cstdint>

void PeSymbolLoader(const gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    if(auto *ExportEntries = Module.getAuxData<gtirb::schema::ExportEntries>())
    {
        relations::insert(Program, "pe_export_entry", *ExportEntries);
    }

    if(auto *ImportEntries = Module.getAuxData<gtirb::schema::ImportEntries>())
    {
        relations::insert(Program, "pe_import_entry", *ImportEntries);
    }

    if(auto *Relocations = Module.getAuxData<gtirb::schema::Relocations>())
    {
        relations::insert(Program, "relocation", *Relocations);
    }
}

void PeDataDirectoryLoader(const gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    if(auto *DataDirectories = Module.getAuxData<gtirb::schema::PeDataDirectories>())
    {
        relations::insert(Program, "pe_data_directory", *DataDirectories);

        // PE32+ records native unwind/function ranges in the exception data
        // directory as an array of IMAGE_RUNTIME_FUNCTION_ENTRY values:
        // three little-endian 32-bit RVAs (begin, end, unwind info).  Decode
        // the table from the module bytes so early function inference and
        // use-def analysis can honor the binary's own function boundaries.
        // PE32 uses a different exception model and has no such table.
        if(Module.getISA() == gtirb::ISA::X64)
        {
            auto *Relation = Program.getRelation("pe_runtime_function");
            auto *EntryRelation = Program.getRelation("pe_runtime_function_entry");
            if(Relation || EntryRelation)
            {
                const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
                for(const auto &[Type, Address, Size] : *DataDirectories)
                {
                    if(Type != "EXCEPTION_TABLE" || Size < 12)
                    {
                        continue;
                    }

                    auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(Address));
                    if(Intervals.empty())
                    {
                        continue;
                    }
                    const gtirb::ByteInterval &Interval = *Intervals.begin();
                    if(!Interval.getAddress())
                    {
                        continue;
                    }

                    const uint64_t IntervalAddress =
                        static_cast<uint64_t>(*Interval.getAddress());
                    const uint64_t Offset = Address - IntervalAddress;
                    if(Offset >= Interval.getInitializedSize())
                    {
                        continue;
                    }
                    const uint64_t Available = Interval.getInitializedSize() - Offset;
                    const uint64_t TableSize = std::min<uint64_t>(Size, Available);
                    const uint8_t *Bytes = Interval.rawBytes<const uint8_t>() + Offset;
                    const auto Read32 = [](const uint8_t *P) {
                        return static_cast<uint32_t>(P[0])
                               | (static_cast<uint32_t>(P[1]) << 8)
                               | (static_cast<uint32_t>(P[2]) << 16)
                               | (static_cast<uint32_t>(P[3]) << 24);
                    };

                    for(uint64_t Entry = 0; Entry + 12 <= TableSize; Entry += 12)
                    {
                        const uint32_t BeginRVA = Read32(Bytes + Entry);
                        const uint32_t EndRVA = Read32(Bytes + Entry + 4);
                        const uint32_t UnwindRVA = Read32(Bytes + Entry + 8);
                        if(BeginRVA == 0 || BeginRVA >= EndRVA || UnwindRVA == 0)
                        {
                            continue;
                        }
                        if(Relation)
                        {
                            souffle::tuple Row(Relation);
                            Row << ImageBase + BeginRVA << ImageBase + EndRVA;
                            Relation->insert(Row);
                        }
                        if(EntryRelation)
                        {
                            souffle::tuple Row(EntryRelation);
                            Row << Address + Entry << ImageBase + BeginRVA << ImageBase + EndRVA
                                << ImageBase + UnwindRVA;
                            EntryRelation->insert(Row);
                        }
                    }
                }
            }
        }
    }

    if(auto *DebugData = Module.getAuxData<gtirb::schema::PeDebugData>())
    {
        relations::insert(Program, "pe_debug_data", *DebugData);
    }

    if(auto *LoadConfig = Module.getAuxData<gtirb::schema::PeLoadConfig>())
    {
        if(auto *Relation = Program.getRelation("pe_load_config"))
        {
            for(const auto [Name, Value] : *LoadConfig)
            {
                souffle::tuple Row(Relation);
                Row << Name << Value;
                Relation->insert(Row);
            }
        }
    }
}

namespace souffle
{
    souffle::tuple &operator<<(souffle::tuple &T, const relations::PeExportEntry &ExportEntry)
    {
        auto &[Address, Ordinal, Name] = ExportEntry;
        T << Address << Ordinal << Name;
        return T;
    }

    souffle::tuple &operator<<(souffle::tuple &T, const relations::PeImportEntry &ImportEntry)
    {
        auto &[Address, Ordinal, Function, Library] = ImportEntry;
        T << Address << Ordinal << Function << Library;
        return T;
    }

    souffle::tuple &operator<<(souffle::tuple &T, const relations::PeDataDirectory &DataDirectory)
    {
        auto &[Type, Address, Size] = DataDirectory;
        T << Type << Address << Size;
        return T;
    }
} // namespace souffle
