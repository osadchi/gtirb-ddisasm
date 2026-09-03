//===- FunctionInferencePass.cpp --------------------------------*- C++ -*-===//
//
//  Copyright (C) 2019-2023 GrammaTech, Inc.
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
#include "FunctionInferencePass.h"

#include <boost/uuid/uuid_generators.hpp>
#include <optional>

#include "../AuxDataSchema.h"
#include "../gtirb-decoder/CompositeLoader.h"
#include "../gtirb-decoder/arch/X64Loader.h"
#include "../gtirb-decoder/core/AuxDataLoader.h"
#include "../gtirb-decoder/core/EdgesLoader.h"
#include "../gtirb-decoder/core/InstructionLoader.h"
#include "../gtirb-decoder/core/SymbolicExpressionLoader.h"

void FunctionInferencePass::transformImpl(AnalysisPassResult& Result, gtirb::Context& Context,
                                          gtirb::Module& Module)
{
    DatalogAnalysisPass::transformImpl(Result, Context, Module);

    auto* SymbolInfo = Module.getAuxData<gtirb::schema::ElfSymbolInfo>();

    // PE metadata may intentionally use a zero-sized CodeBlock as a transparent
    // symbol anchor alongside data bytes.  Such an anchor is not executable and
    // must never be selected as a function entry/body merely because it is the
    // first overlapping CodeBlock returned by GTIRB.
    const auto SelectFunctionBlock = [&](auto&& Blocks) -> gtirb::CodeBlock* {
        if(Blocks.empty())
            return nullptr;
        if(Module.getFileFormat() != gtirb::FileFormat::PE)
            return &*Blocks.begin();
        for(gtirb::CodeBlock& Block : Blocks)
        {
            gtirb::ByteInterval* Interval = Block.getByteInterval();
            gtirb::Section* Section = Interval ? Interval->getSection() : nullptr;
            if(Block.getSize() != 0 && Section
               && Section->isFlagSet(gtirb::SectionFlag::Executable))
                return &Block;
        }
        return nullptr;
    };

    std::map<gtirb::UUID, std::set<gtirb::UUID>> FunctionEntries;
    std::map<gtirb::Addr, gtirb::UUID> FunctionEntry2function;
    std::map<gtirb::UUID, gtirb::UUID> FunctionNames;
    boost::uuids::random_generator Generator;
    for(auto& Output : *Program->getRelation("function_entry_final"))
    {
        gtirb::Addr FunctionEntry(Output[0]);
        auto BlockRange = Module.findCodeBlocksAt(FunctionEntry);
        if(gtirb::CodeBlock* EntryBlock = SelectFunctionBlock(BlockRange))
        {
            const gtirb::UUID& EntryBlockUUID = EntryBlock->getUUID();
            gtirb::UUID FunctionUUID = Generator();
            FunctionEntry2function[FunctionEntry] = FunctionUUID;
            FunctionEntries[FunctionUUID].insert(EntryBlockUUID);

            auto It = Module.findSymbols(FunctionEntry);
            if(It.empty())
            {
                // Create a new label for the function entry.
                std::stringstream Label;
                Label << ".L_" << std::hex << static_cast<uint64_t>(FunctionEntry);
                gtirb::Symbol* Symbol = Module.addSymbol(Context, FunctionEntry, Label.str());

                // Map function to symbol and create new symbol information.
                FunctionNames.insert({FunctionUUID, Symbol->getUUID()});
                if(SymbolInfo)
                {
                    auxdata::ElfSymbolInfo Info = {0, "FUNC", "LOCAL", "DEFAULT", 0};
                    SymbolInfo->insert({Symbol->getUUID(), Info});
                }

                // Connect new symbol to the code-block.
                Symbol->setReferent(EntryBlock);
            }
            else if(SymbolInfo)
            {
                // Prefer symbols with type FUNC, GLOBAL binding, and no
                // underscores, in that order.
                std::vector<std::tuple<bool, bool, bool, const gtirb::Symbol*>> Candidates;
                for(auto& Symbol : It)
                {
                    if(const auto& Found = SymbolInfo->find(Symbol.getUUID());
                       Found != SymbolInfo->end())
                    {
                        std::string& Type = std::get<1>(Found->second);
                        std::string& Binding = std::get<2>(Found->second);
                        const std::string& Name = Symbol.getName();
                        Candidates.emplace_back(
                            // Prefer symbols of type FUNC.
                            Type == "FUNC",
                            // Prefer GLOBAL FUNC symbols to LOCAL FUNC symbols.
                            Binding == "GLOBAL",
                            // Prefer symbols without underscore prefixes.
                            !Name.empty() && Name.at(0) != '_',
                            // Simplify retrieving the best candidate.
                            &Symbol);
                    }
                }
                const gtirb::Symbol* Best;
                if(!Candidates.empty())
                {
                    Best = std::get<const gtirb::Symbol*>(
                        *std::max_element(Candidates.begin(), Candidates.end()));
                }
                else
                {
                    // No symbols found in SymbolInfo; fall back to an arbitrary symbol.
                    Best = &*It.begin();
                }
                FunctionNames.insert({FunctionUUID, Best->getUUID()});
            }
            else
            {
                // Use an arbitrary symbol at this address as the function label.
                gtirb::Symbol* Symbol = &*It.begin();
                FunctionNames.insert({FunctionUUID, Symbol->getUUID()});
            }
        }
    }
    std::map<gtirb::UUID, std::set<gtirb::UUID>> FunctionBlocks;
    for(auto& Output : *Program->getRelation("in_function_final"))
    {
        gtirb::Addr BlockAddr(Output[0]), FunctionEntryAddr(Output[1]);
        auto BlockRange = Module.findCodeBlocksOn(BlockAddr);
        auto FunctionIt = FunctionEntry2function.find(FunctionEntryAddr);
        if(FunctionIt != FunctionEntry2function.end())
        {
            if(gtirb::CodeBlock* Block = SelectFunctionBlock(BlockRange))
                FunctionBlocks[FunctionIt->second].insert(Block->getUUID());
        }
    }

    // A bounded fallthrough recovery can prove that selected code belongs to
    // an existing analyzer function before this pass runs. Function inference
    // may nevertheless make a local label inside that range a separate
    // function. Merge only a partition whose every entry block carries the
    // same transient owner proof; an independently inferred entry therefore
    // remains untouched.
    size_t MergedAnalyzerPartitions = 0;
    if(const auto* BlockOwners =
           Module.getAuxData<gtirb::schema::AnalyzerFallthroughBlockOwners>())
    {
        std::vector<gtirb::UUID> FunctionsToMerge;
        std::map<gtirb::UUID, gtirb::UUID> MergeTargets;
        for(const auto& [FunctionUuid, Entries] : FunctionEntries)
        {
            if(Entries.empty())
                continue;
            std::optional<uint64_t> OwnerAddress;
            bool SameOwner = true;
            for(const gtirb::UUID& EntryBlock : Entries)
            {
                auto OwnerIt = BlockOwners->find(EntryBlock);
                if(OwnerIt == BlockOwners->end()
                   || (OwnerAddress && *OwnerAddress != OwnerIt->second))
                {
                    SameOwner = false;
                    break;
                }
                OwnerAddress = OwnerIt->second;
            }
            if(!SameOwner || !OwnerAddress)
                continue;
            auto OwnerFunction =
                FunctionEntry2function.find(gtirb::Addr(*OwnerAddress));
            if(OwnerFunction == FunctionEntry2function.end()
               || OwnerFunction->second == FunctionUuid)
                continue;
            FunctionsToMerge.push_back(FunctionUuid);
            MergeTargets.emplace(FunctionUuid, OwnerFunction->second);
        }
        for(const gtirb::UUID& FunctionUuid : FunctionsToMerge)
        {
            const gtirb::UUID& OwnerFunction = MergeTargets.at(FunctionUuid);
            if(auto It = FunctionBlocks.find(FunctionUuid);
               It != FunctionBlocks.end())
            {
                FunctionBlocks[OwnerFunction].insert(It->second.begin(),
                                                     It->second.end());
            }
            FunctionEntries.erase(FunctionUuid);
            FunctionBlocks.erase(FunctionUuid);
            FunctionNames.erase(FunctionUuid);
            ++MergedAnalyzerPartitions;
        }
    }
    Module.removeAuxData<gtirb::schema::AnalyzerFallthroughBlockOwners>();
    if(MergedAnalyzerPartitions != 0)
        std::cerr << "INFO: Merged " << MergedAnalyzerPartitions
                  << " analyzer-owned function partitions after inference\n";

    Module.removeAuxData<gtirb::schema::FunctionEntries>();
    Module.removeAuxData<gtirb::schema::FunctionBlocks>();
    Module.removeAuxData<gtirb::schema::FunctionNames>();
    Module.addAuxData<gtirb::schema::FunctionEntries>(std::move(FunctionEntries));
    Module.addAuxData<gtirb::schema::FunctionBlocks>(std::move(FunctionBlocks));
    Module.addAuxData<gtirb::schema::FunctionNames>(std::move(FunctionNames));
}

void FunctionInferencePass::loadImpl(AnalysisPassResult& Result, const gtirb::Context& Context,
                                     const gtirb::Module& Module, AnalysisPass* PreviousPass)
{
    // Build GTIRB loader.
    CompositeLoader Loader("souffle_function_inference");
    Loader.add(BlocksLoader);
    Loader.add(CfgLoader);
    Loader.add(SymbolicExpressionLoader);

    // TODO: Add support for ARM64 prologues.
    if(Module.getISA() == gtirb::ISA::X64)
        Loader.add<CodeBlockLoader<X64Loader>>();

    if(Module.getAuxData<gtirb::schema::Padding>())
        Loader.add(PaddingLoader{&Context});
    if(Module.getAuxData<gtirb::schema::CfiDirectives>())
        Loader.add(FdeEntriesLoader{&Context});
    if(Module.getAuxData<gtirb::schema::FunctionEntries>())
        Loader.add(FunctionEntriesLoader{&Context});

    // Load GTIRB and build program.
    Program = Loader.load(Module);
    if(!Program)
    {
        Result.Errors.push_back("Could not create souffle_function_inference program");
    }
}
