#include <gtest/gtest.h>
#include <boost/filesystem.hpp>
#include <fstream>
#include <memory>
#include <map>
#include <set>
#include <sstream>
#include <utility>

#include "../Hints.h"

namespace
{
struct TemporaryXrefs
{
    const boost::filesystem::path Path = boost::filesystem::temp_directory_path()
                                        / boost::filesystem::unique_path("ddisasm-xrefs-%%%%-%%%%.tsv");
    ~TemporaryXrefs()
    {
        boost::system::error_code Error;
        boost::filesystem::remove(Path, Error);
    }
};
}

#ifdef DDISASM_X86_64
TEST(HintsLoader, LateRvaDeclarationsSurviveProductionAnalyzerInputPurge)
{
    auto Program=std::unique_ptr<souffle::SouffleProgram>(
        souffle::ProgramFactory::newInstance("souffle_disasm_x86_64"));
    ASSERT_TRUE(Program);
    auto insert=[&](const char *Name,auto... Values) {
        auto *R=Program->getRelation(Name);
        if(!R) throw std::runtime_error(std::string("missing relation ")+Name);
        souffle::tuple T(R); (T << ... << Values); R->insert(T);
    };
    insert("binary_format",std::string("PE"));
    insert("analyzer_ida_offset_dword",uint64_t{0x140002008});
    insert("analyzer_ida_offset_dword",uint64_t{0x140003014});
    insert("analyzer_ida_numeric",uint64_t{0x140003010},uint64_t{0x1000},uint64_t{4});
    insert("analyzer_ida_numeric",uint64_t{0x140004000},uint64_t{0x1000},uint64_t{4});
    insert("analyzer_ida_numeric_byte_row",uint64_t{0x140002004},uint64_t{4});
    insert("analyzer_ida_numeric_byte_row",uint64_t{0x140003000},uint64_t{4});
    insert("analyzer_ida_numeric_byte_row",uint64_t{0x140002006},uint64_t{1});
    Program->setNumThreads(1);
    Program->runAll("","",false,true);
    // Same lifecycle as DatalogAnalysisPass::analyzeImpl, not a test which
    // directly supplies the native pass with facts production has discarded.
    for(auto *R:Program->getInputRelations())
        if(R->getName().rfind("analyzer_",0)==0) R->purge();
    ASSERT_EQ(Program->getRelation("analyzer_ida_offset_dword")->size(),0);
    auto *D=Program->getRelation("pe_native_declared_offset_dword");
    auto *B=Program->getRelation("pe_native_declared_data_prefix");
    ASSERT_NE(D,nullptr); ASSERT_NE(B,nullptr);
    EXPECT_EQ(D->size(),2); ASSERT_EQ(B->size(),2);
    const auto T=*B->begin();
    EXPECT_EQ(souffle::ramBitCast<souffle::RamUnsigned>(T[0]),0x140002004);
    EXPECT_EQ(souffle::ramBitCast<souffle::RamUnsigned>(T[1]),4);
}

TEST(HintsLoader, IndexedReadReachesItsOwnRelationWithoutChangingDataXrefs)
{
    TemporaryXrefs File;
    {
        std::ofstream Out(File.Path.string());
        ASSERT_TRUE(Out);
        Out << "from_va\tto_va\tref_type\tfrom_kind\tinstr_size\tinstr_bytes\tto_section\n"
            << "0x140001000\t0x140002004\tREAD\tcode\t7\t8B848500200000\t.text\n"
            << "0x140001010\t0x140002008\tREAD\tcode\t8\t418B848600200000\t.text\n"
            << "0x140001020\t0x140002000\tDATA\tcode\t7\t8B848500200000\t.text\n"
            << "0x140001030\t0x140002000\tWRITE\tcode\t7\t8B848500200000\t.text\n"
            << "0x140001040\t0x140002000\tREAD\tdata\t7\t8B848500200000\t.text\n"
            << "0x140001050\t0x140002000\tREAD\tcode\t8\t488B848500200000\t.text\n"
            << "0x140001060\t0x140002000\tREAD\tcode\t7\t8B848500200000\t.rdata\n"
            << "0x140001070\t0x140002000\tREAD\tcode\t8\t8B848500200000\t.text\n";
    }
    auto Program = std::unique_ptr<souffle::SouffleProgram>(
        souffle::ProgramFactory::newInstance("souffle_disasm_x86_64"));
    ASSERT_TRUE(Program);
    HintsLoader Loader;
    Loader.readAnalyzerXrefs(File.Path.string());
    Loader.insert(*Program, "disassembly", true);

    auto* Reads = Program->getRelation("analyzer_indexed_dword_read_xref");
    ASSERT_NE(Reads, nullptr);
    std::set<std::pair<uint64_t, uint64_t>> Actual;
    for(const auto& Tuple : *Reads)
        Actual.emplace(souffle::ramBitCast<souffle::RamUnsigned>(Tuple[0]),
                       souffle::ramBitCast<souffle::RamUnsigned>(Tuple[1]));
    const std::set<std::pair<uint64_t, uint64_t>> Expected = {
        {0x140001000, 0x140002004}, {0x140001010, 0x140002008}};
    EXPECT_EQ(Actual, Expected);
    auto* Data = Program->getRelation("analyzer_data_xref");
    ASSERT_NE(Data, nullptr);
    ASSERT_EQ(Data->size(), 1);
    const auto Tuple = *Data->begin();
    EXPECT_EQ(souffle::ramBitCast<souffle::RamUnsigned>(Tuple[0]), 0x140001020);
    EXPECT_EQ(souffle::ramBitCast<souffle::RamUnsigned>(Tuple[1]), 0x140002000);
}
#endif

#ifdef DDISASM_X86_32
TEST(HintsLoader, SkippingIa32LatticePreservesAllOtherListingEvidence)
{
    TemporaryXrefs Blocks, Listing;
    {
        std::ofstream Out(Blocks.Path.string());
        ASSERT_TRUE(Out);
        Out << "start_va\tsize\tsection\tfunction_entry\n"
            << "0x401000\t6\t.text\t0x401000\n";
    }
    {
        std::ofstream Out(Listing.Path.string());
        ASSERT_TRUE(Out);
        Out << ".text:00401000 example proc near\n"
            << ".text:00401000 call sub_402000\n"
            << ".text:00401005 retn\n"
            << ".text:00401005 example endp\n"
            << ".text:00401006 db 0CCh\n"
            << ".text:00401007 db 0CCh\n"
            << ".text:00401008 dd offset sub_402000\n"
            << ".text:0040100C db 0CCh\n";
    }
    std::map<std::string, std::string> Evidence[2];
    for(unsigned Enabled = 0; Enabled != 2; ++Enabled)
    {
        auto Program = std::unique_ptr<souffle::SouffleProgram>(
            souffle::ProgramFactory::newInstance("souffle_disasm_x86_32"));
        ASSERT_TRUE(Program);
        HintsLoader Loader;
        Loader.readAnalyzerCodeBlocks(Blocks.Path.string());
        Loader.readAnalyzerIdaListing(Listing.Path.string(), Enabled != 0);
        Loader.insert(*Program, "disassembly", true);
        auto* Starts = Program->getRelation("analyzer_ida_procedure_instruction_start");
        auto* Extents = Program->getRelation("analyzer_ida_procedure_extent");
        ASSERT_NE(Starts, nullptr);
        ASSERT_NE(Extents, nullptr);
        EXPECT_EQ(Starts->size(), Enabled ? 2 : 0);
        EXPECT_EQ(Extents->size(), Enabled ? 1 : 0);
        for(auto* Relation : Program->getAllRelations())
        {
            if(Relation == Starts || Relation == Extents)
                continue;
            std::ostringstream Serialized;
            DatalogIO::writeRelation(Serialized, *Program, Relation);
            Evidence[Enabled].emplace(Relation->getName(), Serialized.str());
        }
    }
    EXPECT_EQ(Evidence[0], Evidence[1]);
    EXPECT_FALSE(Evidence[0].at("analyzer_ida_rel32_instruction").empty());
    EXPECT_FALSE(Evidence[0].at("analyzer_ida_offset_dword").empty());
}
#endif
