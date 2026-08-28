#include "../src/AuxDataSchema.h"
#include "../src/passes/ExactTargetPlanner.h"

#include <gtirb/gtirb.hpp>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

namespace
{
using namespace ddisasm::exact_target;

std::vector<std::string> split(const std::string &Line)
{
    std::vector<std::string> Fields;
    std::stringstream Stream(Line);
    std::string Field;
    while(std::getline(Stream, Field, '\t'))
        Fields.push_back(std::move(Field));
    return Fields;
}

uint64_t integer(const std::string &Text)
{
    return std::stoull(Text, nullptr, 0);
}

std::map<std::string, size_t> header(const std::string &Line)
{
    std::map<std::string, size_t> Result;
    const auto Fields = split(Line.size() && Line[0] == '#'
                                  ? Line.substr(1) : Line);
    for(size_t Index = 0; Index < Fields.size(); ++Index)
    {
        std::string Name = Fields[Index];
        while(!Name.empty() && Name.front() == ' ')
            Name.erase(Name.begin());
        Result.emplace(std::move(Name), Index);
    }
    return Result;
}

std::optional<uint64_t> read32(const gtirb::ByteInterval &Interval,
                               uint64_t Offset)
{
    if(Offset + 4 > Interval.getInitializedSize())
        return std::nullopt;
    uint32_t Value = 0;
    std::memcpy(&Value,
                Interval.rawBytes<const uint8_t>() + Offset, 4);
    return Value;
}
} // namespace

int main(int Argc, char **Argv)
{
    if(Argc != 7)
    {
        std::cerr << "usage: replay_exact_target_failures GTIRB INSTRUCTIONS CODE_BLOCKS FUNCTIONS PCREL_FACTS OUTPUT\n";
        return 1;
    }
    gtirb::AuxDataContainer::registerAuxDataType<
        gtirb::schema::SymbolicExpressionSizes>();
    gtirb::AuxDataContainer::registerAuxDataType<
        gtirb::schema::FunctionEntries>();
    gtirb::Context Context;
    std::ifstream Input(Argv[1], std::ios::binary);
    auto Loaded = gtirb::IR::load(Context, Input);
    if(!Loaded)
        throw std::runtime_error("cannot load GTIRB");
    gtirb::IR *Ir = *Loaded;
    if(std::distance(Ir->modules().begin(), Ir->modules().end()) != 1)
        throw std::runtime_error("expected one module");
    gtirb::Module &Module = *Ir->modules().begin();
    const auto *Sizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!Sizes)
        throw std::runtime_error("missing symbolicExpressionSizes");
    const uint64_t ImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());

    std::set<uint64_t> Targets;
    std::set<uint64_t> ZeroOffsetSymbolTargets;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        const uint64_t Base =
            static_cast<uint64_t>(*Interval.getAddress());
        for(auto Element : Interval.symbolic_expressions())
        {
            const uint64_t Offset = Element.getOffset();
            auto Size = Sizes->find(
                gtirb::Offset(Interval.getUUID(), Offset));
            if(Size == Sizes->end())
                continue;
            const auto &Expression = Element.getSymbolicExpression();
            if(const auto *Value =
                   std::get_if<gtirb::SymAddrConst>(&Expression))
            {
                if(Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0)
                    continue;
                if(!Value->Sym || !Value->Sym->getAddress())
                    continue;
                const uint64_t Address =
                    static_cast<uint64_t>(*Value->Sym->getAddress());
                if(Value->Offset == 0)
                    ZeroOffsetSymbolTargets.insert(Address);
                else
                {
                    const int64_t Target =
                        static_cast<int64_t>(Address) + Value->Offset;
                    if(Target >= 0)
                        Targets.insert(static_cast<uint64_t>(Target));
                }
            }
            else if(const auto *Value =
                        std::get_if<gtirb::SymAddrAddr>(&Expression))
            {
                if(Size->second == 4 && Value->Scale == 1 && Value->Sym2
                   && Value->Sym2->getName() == "__ImageBase")
                {
                    if(auto Raw = read32(Interval, Offset))
                        Targets.insert(ImageBase + *Raw);
                }
                else if(Value->Offset != 0 && Value->Scale != 0
                        && Value->Sym1 && Value->Sym1->getAddress())
                {
                    const int64_t Target =
                        static_cast<int64_t>(static_cast<uint64_t>(
                            *Value->Sym1->getAddress()))
                        + Value->Offset * Value->Scale;
                    if(Target >= 0)
                        Targets.insert(static_cast<uint64_t>(Target));
                }
            }
        }
    }
    std::set<uint64_t> Requested = Targets;
    Requested.insert(
        ZeroOffsetSymbolTargets.begin(), ZeroOffsetSymbolTargets.end());

    std::map<uint64_t, std::pair<uint64_t, uint64_t>> Instructions;
    std::set<uint64_t> AnalyzerFunctionEntries;
    std::map<uint64_t, uint64_t> SelfInstructionSizes;
    std::set<uint64_t> AmbiguousInstructions;
    {
        std::ifstream Stream(Argv[2]);
        std::string Line;
        std::getline(Stream, Line);
        const auto H = header(Line);
        while(std::getline(Stream, Line))
        {
            const auto F = split(Line);
            const uint64_t Address = integer(F.at(H.at("va")));
            const uint64_t Size = integer(F.at(H.at("size")));
            const uint64_t Owner = F.at(H.at("function_entry")).empty()
                ? 0 : integer(F.at(H.at("function_entry")));
            if(Owner)
                AnalyzerFunctionEntries.insert(Owner);
            if(Size && Address == Owner)
            {
                auto [It, Inserted] =
                    SelfInstructionSizes.emplace(Address, Size);
                if(!Inserted && It->second != Size)
                    It->second = 0;
            }
            if(Requested.count(Address) == 0)
                continue;
            auto [It, Inserted] =
                Instructions.emplace(Address, std::make_pair(Size, Owner));
            if(!Inserted && It->second != std::make_pair(Size, Owner))
                AmbiguousInstructions.insert(Address);
        }
    }
    for(uint64_t Address : AmbiguousInstructions)
        Instructions.erase(Address);
    for(uint64_t Address : ZeroOffsetSymbolTargets)
        if(Instructions.count(Address) != 0)
            Targets.insert(Address);

    std::map<uint64_t, std::pair<uint64_t, uint64_t>> OwnedBlocks;
    std::map<uint64_t, uint64_t> SelfBlockSizes;
    {
        std::ifstream Stream(Argv[3]);
        std::string Line;
        std::getline(Stream, Line);
        const auto H = header(Line);
        while(std::getline(Stream, Line))
        {
            const auto F = split(Line);
            const uint64_t Address = integer(F.at(H.at("start_va")));
            const uint64_t Size = integer(F.at(H.at("size")));
            const uint64_t Owner = F.at(H.at("function_entry")).empty()
                ? 0 : integer(F.at(H.at("function_entry")));
            if(Owner)
            {
                AnalyzerFunctionEntries.insert(Owner);
                if(Address == Owner && Size)
                {
                    auto [It, Inserted] =
                        SelfBlockSizes.emplace(Address, Size);
                    if(!Inserted && It->second != Size)
                        It->second = 0;
                }
                if(Targets.count(Address) != 0)
                    OwnedBlocks.emplace(
                        Address, std::make_pair(Size, Owner));
            }
        }
    }
    {
        std::ifstream Stream(Argv[4]);
        std::string Line;
        std::getline(Stream, Line);
        const auto H = header(Line);
        while(std::getline(Stream, Line))
        {
            const auto F = split(Line);
            AnalyzerFunctionEntries.insert(
                integer(F.at(H.at("entry_va"))));
        }
    }
    std::set<uint64_t> CurrentInferenceEntries;
    if(const auto *Entries =
           Module.getAuxData<gtirb::schema::FunctionEntries>())
        for(const auto &[Function, EntryBlocks] : *Entries)
        {
            (void)Function;
            for(const gtirb::UUID &EntryUuid : EntryBlocks)
            {
                auto *Entry = gtirb::dyn_cast<gtirb::CodeBlock>(
                    gtirb::Node::getByUUID(Context, EntryUuid));
                if(Entry && Entry->getAddress())
                    CurrentInferenceEntries.insert(
                        static_cast<uint64_t>(*Entry->getAddress()));
            }
        }
    std::set<uint64_t> DeferredPcRelTargets;
    {
        std::ifstream Stream(Argv[5]);
        std::string Line;
        std::getline(Stream, Line);
        const auto H = header(Line);
        while(std::getline(Stream, Line))
        {
            const auto F = split(Line);
            if(F.at(H.at("kind")) == "data")
                DeferredPcRelTargets.insert(integer(F.at(H.at("target"))));
        }
    }

    struct IntervalInfo
    {
        StableId Id;
        gtirb::ByteInterval *Interval;
        uint64_t Begin;
        uint64_t End;
    };
    std::vector<IntervalInfo> Intervals;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
        if(Interval.getAddress() && Interval.getSize())
        {
            const uint64_t Begin =
                static_cast<uint64_t>(*Interval.getAddress());
            Intervals.push_back(
                {0, &Interval, Begin, Begin + Interval.getSize()});
        }
    std::sort(Intervals.begin(), Intervals.end(), [](const auto &A,
                                                     const auto &B) {
        return std::tie(A.Begin, A.End) < std::tie(B.Begin, B.End);
    });
    std::vector<IntervalExtent> Extents;
    for(size_t Index = 0; Index < Intervals.size(); ++Index)
    {
        Intervals[Index].Id = Index + 1;
        Extents.push_back(
            {Index + 1, Intervals[Index].Begin, Intervals[Index].End});
    }
    IntervalSweepCounters Sweep;
    const auto TargetIntervals = resolveUniqueIntervals(
        Extents, std::vector<uint64_t>(Targets.begin(), Targets.end()), Sweep);
    std::set<StableId> Affected;
    for(const auto &[Address, Interval] : TargetIntervals)
    {
        (void)Address;
        Affected.insert(Interval);
    }
    std::vector<BlockSpan> Blocks;
    StableId NextBlock = 1;
    for(const IntervalInfo &Info : Intervals)
    {
        if(Affected.count(Info.Id) == 0)
            continue;
        for(gtirb::CodeBlock &Block : Info.Interval->code_blocks())
            if(Block.getAddress() && Block.getSize())
            {
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                Blocks.push_back(
                    {Info.Id, NextBlock++, Begin, Begin + Block.getSize(),
                     BlockKind::Code,
                     static_cast<uint64_t>(Block.getDecodeMode()), false, 0,
                     false, 0, false, 0});
            }
        for(gtirb::DataBlock &Block : Info.Interval->data_blocks())
            if(Block.getAddress() && Block.getSize())
            {
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                Blocks.push_back(
                    {Info.Id, NextBlock++, Begin, Begin + Block.getSize(),
                     BlockKind::Data, 0, false, 0, false, 0, false, 0});
            }
    }
    struct Coverage
    {
        size_t Code = 0;
        size_t Data = 0;
        size_t ExactCode = 0;
    };
    std::map<uint64_t, Coverage> CoverageAt;
    for(const BlockSpan &Block : Blocks)
        for(auto It = Targets.lower_bound(Block.Begin);
            It != Targets.end() && *It < Block.End; ++It)
        {
            auto &C = CoverageAt[*It];
            if(Block.Kind == BlockKind::Code)
            {
                ++C.Code;
                C.ExactCode += Block.Begin == *It;
            }
            else
                ++C.Data;
        }
    std::vector<AnchorRequest> Anchors;
    std::vector<CarveRequest> Carves;
    std::map<StableId, uint64_t> AnchorAddress;
    StableId NextRequest = 1;
    for(const auto &[Target, Interval] : TargetIntervals)
    {
        const auto Instruction = Instructions.find(Target);
        const bool PreferCode = Instruction != Instructions.end()
            || OwnedBlocks.count(Target) != 0;
        if(PreferCode && DeferredPcRelTargets.count(Target) != 0)
            continue;
        BlockKind Kind = BlockKind::Data;
        bool Positive = false, Covered = false;
        uint64_t Owner = 0;
        if(PreferCode)
        {
            if(Instruction == Instructions.end()
               || CoverageAt[Target].Code > 1)
                continue;
            Kind = BlockKind::Code;
            Positive = Covered = true;
            Owner = OwnedBlocks.count(Target)
                ? OwnedBlocks[Target].second : Instruction->second.second;
        }
        else if(CoverageAt[Target].Data == 1)
            Positive = Covered = true;
        else if(CoverageAt[Target].Data == 0
                && CoverageAt[Target].Code == 1
                && CoverageAt[Target].ExactCode == 1)
        {
            Kind = BlockKind::Code;
            Positive = Covered = true;
        }
        else if(CoverageAt[Target].Data || CoverageAt[Target].Code)
            continue;
        const StableId Anchor = NextRequest++;
        Anchors.push_back(
            {Interval, Anchor, Target, Kind, Positive, Covered,
             Owner != 0, Owner, false, 0, false});
        AnchorAddress.emplace(Anchor, Target);
        if(Kind == BlockKind::Code && Instruction != Instructions.end())
            Carves.push_back(
                {Interval, NextRequest++, Target,
                 Target + Instruction->second.first,
                 BlockKind::Data, false});
    }

    const ExactTargetPlan Plan = planExactTargets(
        Extents, Blocks, Anchors, Carves, {});
    std::ofstream Output(Argv[6], std::ios::binary | std::ios::trunc);
    Output << "failure\tanchor\ttarget\tinterval\tbegin\tend"
              "\tkind\tpositive\tcovered\tmatching_carves\tblocks\n";
    size_t Count = 0;
    for(const Failure &Failure : Plan.Failures)
    {
        if(Failure.Class != FailureClass::UncoveredAnchor
           && Failure.Class != FailureClass::MissingPositiveAnchor)
            continue;
        const auto Anchor = std::find_if(
            Anchors.begin(), Anchors.end(), [&](const AnchorRequest &Item) {
                return Item.AnchorId == Failure.ItemId;
            });
        if(Anchor == Anchors.end())
            continue;
        size_t MatchingCarves = 0;
        for(const CarveRequest &Carve : Carves)
            MatchingCarves += Carve.IntervalId == Anchor->IntervalId
                && Carve.Begin == Anchor->Address
                && Carve.RemoveKind != Anchor->RequestedKind;
        std::ostringstream BlockText;
        for(const BlockSpan &Block : Blocks)
            if(Block.IntervalId == Anchor->IntervalId
               && Block.Begin <= Anchor->Address
               && Anchor->Address < Block.End)
                BlockText << Block.BlockId << ":0x" << std::hex
                          << Block.Begin << "-0x" << Block.End << ':'
                          << (Block.Kind == BlockKind::Code ? "code" : "data")
                          << ';' << std::dec;
        Output << static_cast<unsigned>(Failure.Class) << '\t'
               << Anchor->AnchorId << "\t0x" << std::hex
               << Anchor->Address << std::dec << '\t'
               << Anchor->IntervalId << "\t0x" << std::hex
               << Failure.Begin << "\t0x" << Failure.End << std::dec
               << '\t'
               << (Anchor->RequestedKind == BlockKind::Code ? "code" : "data")
               << '\t' << Anchor->RequirePositive << '\t'
               << Anchor->RequireCovered << '\t' << MatchingCarves
               << '\t' << BlockText.str() << '\n';
        ++Count;
    }
    const std::string OwnerPath = std::string(Argv[6]) + ".owners.tsv";
    std::ofstream OwnerOutput(
        OwnerPath, std::ios::binary | std::ios::trunc);
    OwnerOutput << "begin\tend\towner\taction\tanalyzer_function"
                   "\tself_block_size\tself_instruction_size"
                   "\tcurrent_inference\tproducible\tmissing\n";
    size_t OwnerHandoffs = 0, MissingOwners = 0;
    for(const PartitionDescriptor &Partition : Plan.Partitions)
    {
        if(Partition.Kind != BlockKind::Code || !Partition.HasOwner)
            continue;
        auto Existing = OwnedBlocks.find(Partition.Begin);
        const bool NeedsHandoff =
            Partition.Action != PartitionAction::Keep
            || Existing == OwnedBlocks.end()
            || Existing->second.first != Partition.End - Partition.Begin
            || Existing->second.second != Partition.OwnerId;
        if(!NeedsHandoff)
            continue;
        ++OwnerHandoffs;
        const bool Analyzer =
            AnalyzerFunctionEntries.count(Partition.OwnerId) != 0;
        const uint64_t SelfBlock = SelfBlockSizes[Partition.OwnerId];
        const uint64_t SelfInstruction =
            SelfInstructionSizes[Partition.OwnerId];
        const bool Producible = Analyzer && SelfBlock != 0
            && SelfInstruction != 0 && SelfInstruction <= SelfBlock;
        const bool Current =
            CurrentInferenceEntries.count(Partition.OwnerId) != 0;
        const bool Missing = !Producible && !Current;
        MissingOwners += Missing;
        OwnerOutput << "0x" << std::hex << Partition.Begin << "\t0x"
                    << Partition.End << "\t0x" << Partition.OwnerId
                    << std::dec << '\t'
                    << (Partition.Action == PartitionAction::Keep
                            ? "keep" : "create")
                    << '\t' << Analyzer << '\t' << SelfBlock << '\t'
                    << SelfInstruction << '\t' << Current << '\t'
                    << Producible << '\t' << Missing << '\n';
    }
    std::cerr << "targets=" << Targets.size()
              << " anchors=" << Anchors.size()
              << " carves=" << Carves.size()
              << " failures=" << Plan.Failures.size()
              << " selected_failures=" << Count
              << " owner_handoffs=" << OwnerHandoffs
              << " missing_owners=" << MissingOwners << '\n';
    return Count == 0 && MissingOwners == 0 ? 0 : 2;
}
