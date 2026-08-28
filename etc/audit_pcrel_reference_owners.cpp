#include "../src/AuxDataSchema.h"

#include <gtirb/gtirb.hpp>

#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace
{
std::vector<std::string> split(const std::string &Line)
{
    std::vector<std::string> Result;
    std::stringstream Stream(Line);
    std::string Field;
    while(std::getline(Stream, Field, '\t'))
        Result.push_back(std::move(Field));
    return Result;
}

uint64_t integer(const std::string &Text)
{
    return std::stoull(Text, nullptr, 0);
}
} // namespace

int main(int Argc, char **Argv)
{
    if(Argc != 5)
    {
        std::cerr << "usage: audit_pcrel_reference_owners INPUT_LEDGER REFERENCE_GTIRB OUTPUT_LEDGER SUMMARY\n";
        return 1;
    }
    struct Fact
    {
        uint64_t Source;
        uint64_t Target;
        std::string Kind;
    };
    std::vector<Fact> Facts;
    std::set<uint64_t> Addresses;
    std::ifstream InputLedger(Argv[1]);
    std::string Line;
    std::getline(InputLedger, Line);
    while(std::getline(InputLedger, Line))
    {
        const auto Fields = split(Line);
        if(Fields.size() < 3)
            continue;
        Fact Item{integer(Fields[0]), integer(Fields[1]), Fields[2]};
        Addresses.insert(Item.Source);
        Addresses.insert(Item.Target);
        Facts.push_back(std::move(Item));
    }

    gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::FunctionBlocks>();
    gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::FunctionEntries>();
    gtirb::Context Context;
    std::ifstream InputGtirb(Argv[2], std::ios::binary);
    auto Loaded = gtirb::IR::load(Context, InputGtirb);
    if(!Loaded)
        throw std::runtime_error("cannot load reference GTIRB");
    gtirb::IR *Ir = *Loaded;
    if(std::distance(Ir->modules().begin(), Ir->modules().end()) != 1)
        throw std::runtime_error("reference GTIRB must contain one module");
    gtirb::Module &Module = *Ir->modules().begin();
    const auto *FunctionBlocks =
        Module.getAuxData<gtirb::schema::FunctionBlocks>();
    const auto *FunctionEntries =
        Module.getAuxData<gtirb::schema::FunctionEntries>();
    if(!FunctionBlocks || !FunctionEntries)
        throw std::runtime_error("reference lacks function AuxData");

    std::map<gtirb::UUID, std::set<uint64_t>> FunctionOwners;
    for(const auto &[Function, Entries] : *FunctionEntries)
    {
        for(const gtirb::UUID &EntryUuid : Entries)
        {
            auto *Entry = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                gtirb::Node::getByUUID(Context, EntryUuid));
            if(Entry && Entry->getAddress())
                FunctionOwners[Function].insert(
                    static_cast<uint64_t>(*Entry->getAddress()));
        }
    }

    std::map<gtirb::UUID, std::set<uint64_t>> RequestedBlockAddresses;
    for(uint64_t Address : Addresses)
    {
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(Block.getSize() != 0)
                RequestedBlockAddresses[Block.getUUID()].insert(Address);
        }
    }
    std::map<uint64_t, std::set<uint64_t>> OwnersByAddress;
    for(const auto &[Function, Blocks] : *FunctionBlocks)
    {
        auto Owners = FunctionOwners.find(Function);
        if(Owners == FunctionOwners.end())
            continue;
        for(const gtirb::UUID &Block : Blocks)
        {
            auto Requested = RequestedBlockAddresses.find(Block);
            if(Requested == RequestedBlockAddresses.end())
                continue;
            for(uint64_t Address : Requested->second)
                OwnersByAddress[Address].insert(
                    Owners->second.begin(), Owners->second.end());
        }
    }

    uint64_t Same = 0, Different = 0, Missing = 0;
    std::ofstream Output(Argv[3], std::ios::binary | std::ios::trunc);
    Output << "source\ttarget\tkind\tsource_ref_owners\ttarget_ref_owners\tclassification\n";
    auto Text = [](const std::set<uint64_t> &Values) {
        std::ostringstream Result;
        bool First = true;
        for(uint64_t Value : Values)
        {
            if(!First)
                Result << ';';
            First = false;
            Result << "0x" << std::hex << Value;
        }
        return Result.str();
    };
    for(const Fact &Item : Facts)
    {
        const auto &Source = OwnersByAddress[Item.Source];
        const auto &Target = OwnersByAddress[Item.Target];
        std::string Classification;
        if(Source.size() == 1 && Source == Target)
        {
            ++Same;
            Classification = "same_unique_owner";
        }
        else if(!Source.empty() && !Target.empty())
        {
            ++Different;
            Classification = "different_or_ambiguous_owners";
        }
        else
        {
            ++Missing;
            Classification = "source_or_target_missing_owner";
        }
        Output << "0x" << std::hex << Item.Source << "\t0x" << Item.Target
               << std::dec << '\t' << Item.Kind << '\t' << Text(Source)
               << '\t' << Text(Target) << '\t' << Classification << '\n';
    }
    std::ofstream Summary(Argv[4], std::ios::binary | std::ios::trunc);
    Summary << "{\n  \"facts\": " << Facts.size()
            << ",\n  \"same_unique_owner\": " << Same
            << ",\n  \"different_or_ambiguous_owners\": " << Different
            << ",\n  \"source_or_target_missing_owner\": " << Missing
            << "\n}\n";
    std::cout << "reference owners: facts=" << Facts.size()
              << " same=" << Same << " different=" << Different
              << " missing=" << Missing << "\n";
    return 0;
}
