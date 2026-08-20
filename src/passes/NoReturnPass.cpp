//===- NoReturnPass.cpp -----------------------------------------*- C++ -*-===//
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
#include "NoReturnPass.h"

#include <algorithm>
#include <deque>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "../gtirb-decoder/CompositeLoader.h"
#include "../gtirb-decoder/Relations.h"
#include "../gtirb-decoder/core/AuxDataLoader.h"
#include "../gtirb-decoder/core/EdgesLoader.h"

namespace
{
enum class DependencyKind : uint8_t
{
    Call,
    Branch,
    Fallthrough
};

struct Dependency
{
    size_t Block;
    DependencyKind Kind;
};

struct NoReturnBlockState
{
    uint64_t Address;
    std::vector<uint64_t> Sccs;
    bool Incomplete = false;
    bool Returns = false;
    bool HasBranchExit = false;
    bool BranchExitSatisfied = false;
    bool HasFallthroughExit = false;
    bool FallthroughExitSatisfied = false;
    bool CallNoReturn = false;
    bool Qualified = false;
    bool NoReturn = false;
};

struct NoReturnSccState
{
    size_t Blocks = 0;
    size_t QualifiedBlocks = 0;
    bool NoReturn = false;
    std::vector<size_t> BlockIndexes;
};
} // namespace

void NoReturnPass::analyzeImpl(AnalysisPassResult& Result, const gtirb::Module& Module)
{
    (void)Module;
    NoReturnCallBlocks.clear();

    if(ExecutionMode == DatalogExecutionMode::INTERPRETED || WriteSouffleOutputs
       || !DebugDirRoot.empty())
    {
        DatalogAnalysisPass::analyzeImpl(Result, Module);
        if(souffle::Relation* Relation = Program->getRelation("block_call_no_return"))
        {
            for(auto& Row : *Relation)
            {
                souffle::RamUnsigned Address;
                Row >> Address;
                NoReturnCallBlocks.insert(gtirb::Addr(static_cast<uint64_t>(Address)));
            }
        }
        return;
    }

    souffle::Relation* InScc = Program->getRelation("in_scc");
    souffle::Relation* CfgEdge = Program->getRelation("cfg_edge");
    souffle::Relation* CfgEdgeToTop = Program->getRelation("cfg_edge_to_top");
    souffle::Relation* CfgEdgeToSymbol = Program->getRelation("cfg_edge_to_symbol");
    souffle::Relation* Output = Program->getRelation("block_call_no_return");
    if(!InScc || !CfgEdge || !CfgEdgeToTop || !CfgEdgeToSymbol || !Output)
    {
        Result.Errors.push_back("NoReturnPass is missing required relations");
        return;
    }

    std::vector<NoReturnBlockState> Blocks;
    Blocks.reserve(InScc->size());
    std::unordered_map<uint64_t, size_t> BlockByAddress;
    BlockByAddress.reserve(InScc->size());
    std::unordered_map<uint64_t, NoReturnSccState> Sccs;

    for(auto& Row : *InScc)
    {
        souffle::RamUnsigned RawScc, RawBlockAddress;
        souffle::RamSigned Index;
        Row >> RawScc >> Index >> RawBlockAddress;
        (void)Index;
        const uint64_t Scc = static_cast<uint64_t>(RawScc);
        const uint64_t Address = static_cast<uint64_t>(RawBlockAddress);
        auto [It, Inserted] = BlockByAddress.emplace(Address, Blocks.size());
        if(Inserted)
        {
            Blocks.push_back({Address});
        }
        NoReturnBlockState& Block = Blocks[It->second];
        if(std::find(Block.Sccs.begin(), Block.Sccs.end(), Scc) == Block.Sccs.end())
        {
            Block.Sccs.push_back(Scc);
            NoReturnSccState& SccState = Sccs[Scc];
            ++SccState.Blocks;
            SccState.BlockIndexes.push_back(It->second);
        }
    }

    std::unordered_map<uint64_t, std::vector<Dependency>> Dependents;
    auto FindBlock = [&](gtirb::Addr Address) -> NoReturnBlockState* {
        auto It = BlockByAddress.find(static_cast<uint64_t>(Address));
        return It == BlockByAddress.end() ? nullptr : &Blocks[It->second];
    };
    auto AddDependency = [&](uint64_t DestinationAddress, NoReturnBlockState& Source,
                             DependencyKind Kind) {
        Dependents[DestinationAddress].push_back(
            {BlockByAddress.at(Source.Address), Kind});
    };
    auto IsOutsideScc = [](const NoReturnBlockState& Source,
                           const NoReturnBlockState& Destination) {
        for(uint64_t SourceScc : Source.Sccs)
        {
            for(uint64_t DestinationScc : Destination.Sccs)
            {
                if(SourceScc != DestinationScc)
                    return true;
            }
        }
        return false;
    };

    for(auto& Row : *CfgEdge)
    {
        souffle::RamUnsigned RawSourceAddress, RawDestinationAddress;
        std::string Conditional, Indirect, Type;
        Row >> RawSourceAddress >> RawDestinationAddress >> Conditional >> Indirect >> Type;
        (void)Conditional;
        const gtirb::Addr SourceAddress(static_cast<uint64_t>(RawSourceAddress));
        const gtirb::Addr DestinationAddress(static_cast<uint64_t>(RawDestinationAddress));
        NoReturnBlockState* Source = FindBlock(SourceAddress);
        NoReturnBlockState* Destination = FindBlock(DestinationAddress);
        if(!Source)
            continue;

        if(Type == "return" || Type == "sysret")
            Source->Returns = true;
        if(Type == "branch" && Indirect == "true")
            Source->Incomplete = true;
        if(!Destination || Indirect != "false")
            continue;

        if(Type == "call")
        {
            AddDependency(Destination->Address, *Source, DependencyKind::Call);
        }
        else if(IsOutsideScc(*Source, *Destination) && Type == "branch")
        {
            Source->HasBranchExit = true;
            AddDependency(Destination->Address, *Source, DependencyKind::Branch);
        }
        else if(IsOutsideScc(*Source, *Destination) && Type == "fallthrough")
        {
            Source->HasFallthroughExit = true;
            AddDependency(Destination->Address, *Source, DependencyKind::Fallthrough);
        }
    }

    for(auto& Row : *CfgEdgeToTop)
    {
        souffle::RamUnsigned RawSourceAddress;
        std::string Conditional, Indirect, Type;
        Row >> RawSourceAddress >> Conditional >> Indirect >> Type;
        (void)Conditional;
        const gtirb::Addr SourceAddress(static_cast<uint64_t>(RawSourceAddress));
        NoReturnBlockState* Source = FindBlock(SourceAddress);
        if(!Source)
            continue;
        if(Type == "return" || Type == "sysret")
            Source->Returns = true;
        if(Type == "branch" && Indirect == "true")
            Source->Incomplete = true;
    }

    static const std::unordered_set<std::string> NoReturnFunctions = {
        "exit", "_exit", "abort", "__stack_chk_fail", "__assert_fail", "longjump"};
    for(auto& Row : *CfgEdgeToSymbol)
    {
        souffle::RamUnsigned RawSourceAddress;
        std::string Symbol, Conditional, Indirect, Type;
        Row >> RawSourceAddress >> Symbol >> Conditional >> Indirect >> Type;
        (void)Conditional;
        const gtirb::Addr SourceAddress(static_cast<uint64_t>(RawSourceAddress));
        NoReturnBlockState* Source = FindBlock(SourceAddress);
        if(!Source)
            continue;
        if(Type == "branch" && Indirect == "true")
            Source->Incomplete = true;
        if(Type == "call" && NoReturnFunctions.count(Symbol) != 0)
        {
            Source->CallNoReturn = true;
            NoReturnCallBlocks.insert(gtirb::Addr(Source->Address));
        }
    }

    std::deque<uint64_t> Worklist;
    auto Qualify = [&](size_t BlockIndex) {
        NoReturnBlockState& Block = Blocks[BlockIndex];
        if(Block.Qualified)
            return;
        const bool Structural =
            !Block.Incomplete && !Block.Returns
            && (!Block.HasBranchExit || Block.BranchExitSatisfied)
            && (!Block.HasFallthroughExit || Block.FallthroughExitSatisfied);
        if(!Block.CallNoReturn && !Structural)
            return;
        Block.Qualified = true;
        for(uint64_t SccId : Block.Sccs)
        {
            NoReturnSccState& Scc = Sccs[SccId];
            if(++Scc.QualifiedBlocks == Scc.Blocks && !Scc.NoReturn)
            {
                Scc.NoReturn = true;
                Worklist.push_back(SccId);
            }
        }
    };

    for(size_t I = 0; I < Blocks.size(); ++I)
        Qualify(I);

    while(!Worklist.empty())
    {
        const uint64_t Scc = Worklist.front();
        Worklist.pop_front();
        for(size_t NoReturnBlockIndex : Sccs[Scc].BlockIndexes)
        {
            NoReturnBlockState& NoReturnBlock = Blocks[NoReturnBlockIndex];
            if(NoReturnBlock.NoReturn)
                continue;
            NoReturnBlock.NoReturn = true;
            auto It = Dependents.find(NoReturnBlock.Address);
            if(It == Dependents.end())
                continue;
            for(const Dependency& Item : It->second)
            {
                NoReturnBlockState& Block = Blocks[Item.Block];
                switch(Item.Kind)
                {
                case DependencyKind::Call:
                    if(!Block.CallNoReturn)
                    {
                        Block.CallNoReturn = true;
                        NoReturnCallBlocks.insert(gtirb::Addr(Block.Address));
                    }
                    break;
                case DependencyKind::Branch:
                    Block.BranchExitSatisfied = true;
                    break;
                case DependencyKind::Fallthrough:
                    Block.FallthroughExitSatisfied = true;
                    break;
                }
                Qualify(Item.Block);
            }
        }
    }

    for(gtirb::Addr Address : NoReturnCallBlocks)
    {
        souffle::tuple Row(Output);
        Row << Address;
        Output->insert(Row);
    }
}

void NoReturnPass::transformImpl(AnalysisPassResult& Result, gtirb::Context& Context,
                                 gtirb::Module& Module)
{
    DatalogAnalysisPass::transformImpl(Result, Context, Module);

    std::set<gtirb::CodeBlock*> NoReturn;
    for(gtirb::Addr BlockAddr : NoReturnCallBlocks)
    {
        // this should correspond to only one block
        for(auto& Block : Module.findCodeBlocksOn(BlockAddr))
        {
            NoReturn.insert(&Block);
        }
    }
    gtirb::CFG& Cfg = Module.getIR()->getCFG();
    boost::remove_edge_if(
        [&](auto Edge) {
            gtirb::EdgeLabel Label = *static_cast<const gtirb::EdgeLabel*>(Edge.get_property());
            if(auto* Block = gtirb::dyn_cast<gtirb::CodeBlock>(Cfg[Edge.m_source]))
                return NoReturn.count(Block) && Label
                       && std::get<gtirb::EdgeType>(*Label) == gtirb::EdgeType::Fallthrough;
            return false;
        },
        Cfg);
}

void NoReturnPass::loadImpl(AnalysisPassResult& Result, const gtirb::Context& Context,
                            const gtirb::Module& Module, AnalysisPass* PreviousPass)
{
    // Build GTIRB loader.
    CompositeLoader Loader("souffle_no_return");
    Loader.add(SccLoader);
    Loader.add(CfgLoader);

    Program = Loader.load(Module);
    if(!Program)
    {
        Result.Errors.push_back("Could not create souffle_no_return program");
    }
}
