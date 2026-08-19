//===- DisassemblyPass.cpp =-------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2023 GrammaTech, Inc.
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
#include "DisassemblyPass.h"

#include "../gtirb-decoder/CompositeLoader.h"
#include "../gtirb-decoder/DatalogIO.h"
#include "../gtirb-decoder/Relations.h"
#include "../gtirb-decoder/core/ModuleLoader.h"
#include "Disassembler.h"
#include "PeEhMetadata.h"

#include <fstream>
#include <set>

std::map<DisassemblyPass::Target, DisassemblyPass::Factory>& DisassemblyPass::loaders()
{
    static std::map<Target, Factory> Loaders;
    return Loaders;
}

void DisassemblyPass::loadImpl(AnalysisPassResult& Result, const gtirb::Context& Context,
                               const gtirb::Module& Module, AnalysisPass* PreviousPass)
{
    auto Target = std::make_tuple(Module.getFileFormat(), Module.getISA(), Module.getByteOrder());
    auto Factories = loaders();
    if(auto It = Factories.find(Target); It != Factories.end())
    {
        auto Loader = (It->second)();
        Program = Loader.load(Module);
    }
    else
    {
        std::stringstream StrBuilder;
        StrBuilder << Module.getName() << ": "
                   << "Unsupported binary target: " << binaryFormat(Module.getFileFormat()) << "-"
                   << binaryISA(Module.getISA()) << "-" << binaryEndianness(Module.getByteOrder())
                   << "\n\nAvailable targets:\n";

        for(auto [AvailableTarget, Loader] : Factories)
        {
            auto [FileFormat, Arch, ByteOrder] = AvailableTarget;
            StrBuilder << "\t" << binaryFormat(FileFormat) << "-" << binaryISA(Arch) << "-"
                       << binaryEndianness(ByteOrder) << "\n";
        }
        Result.Errors.push_back(StrBuilder.str());
    }

    if(NoCfiDirectives)
    {
        std::vector<std::string> Options;
        Options.push_back("no-cfi-directives");
        relations::insert(*Program, "option", Options);
    }

    // Publish intrinsic FH4 targets before code inference so ordinary block
    // splitting, function membership, and CFG construction all see the same
    // exact entry points.  The decoder is fail-closed; an unaccepted graph
    // contributes no facts.
    if(Program && Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::X64)
    {
        const ddisasm::PeEhMetadata Metadata =
            ddisasm::recoverPeEhMetadata(Module);
        if(Metadata.Accepted)
        {
            std::set<gtirb::Addr> CodeTargets;
            std::set<gtirb::Addr> DataTargets;
            for(const ddisasm::PeEhRvaField &Field : Metadata.Fields)
            {
                (Field.CodeTarget ? CodeTargets : DataTargets)
                    .insert(gtirb::Addr(Field.Target));
            }
            relations::insert(*Program, "pe_eh_code_target", CodeTargets);
            relations::insert(*Program, "pe_eh_data_target", DataTargets);
        }
    }
}

void DisassemblyPass::transformImpl(AnalysisPassResult& Result, gtirb::Context& Context,
                                    gtirb::Module& Module)
{
    DatalogAnalysisPass::transformImpl(Result, Context, Module);

    if(!ProbeRelations.empty())
    {
        if(!ProbeInputOnly)
            writeProbeRelations();
        return;
    }

    disassembleModule(Context, Module, *Program, SelfDiagnose);
    performSanityChecks(Result, *Program, SelfDiagnose, IgnoreErrors);
}

void DisassemblyPass::analyzeImpl(AnalysisPassResult& Result, const gtirb::Module& Module)
{
    if(ProbeInputOnly && !ProbeRelations.empty())
    {
        writeProbeRelations();
        return;
    }
    DatalogAnalysisPass::analyzeImpl(Result, Module);
}

void DisassemblyPass::writeProbeRelations()
{
    std::ofstream ProbeFile;
    std::ostream *ProbeStream = &std::cerr;
    if(!ProbeOutput.empty())
    {
        ProbeFile.open(ProbeOutput, std::ios::out | std::ios::trunc);
        if(!ProbeFile)
            throw std::runtime_error("Cannot open relation probe output: " + ProbeOutput);
        ProbeStream = &ProbeFile;
    }
    for(const std::string &Name : ProbeRelations)
    {
        if(const souffle::Relation *Relation = Program->getRelation(Name))
        {
            *ProbeStream << "PROBE relation " << Name << " size=" << Relation->size() << "\n";
            size_t Shown = 0;
            for(souffle::tuple Tuple : *Relation)
            {
                *ProbeStream << "PROBE tuple " << Name;
                for(size_t I = 0; I < Tuple.size(); ++I)
                {
                    *ProbeStream << (I == 0 ? " " : "\t");
                    DatalogIO::serializeAttribute(
                        *ProbeStream, *Program, Relation->getAttrType(I), Tuple[I]);
                }
                *ProbeStream << "\n";
                if(++Shown == 256)
                    break;
            }
        }
        else
        {
            *ProbeStream << "PROBE relation " << Name << " unavailable\n";
        }
    }
}
