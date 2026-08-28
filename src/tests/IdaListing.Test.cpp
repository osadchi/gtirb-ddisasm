#include "../Hints.h"

#include <gtest/gtest.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <string>

namespace
{
class TemporaryIdaFixture
{
public:
    TemporaryIdaFixture()
    {
        const char *ConfiguredRoot = std::getenv("DDISASM_TEST_TMP");
        Root = ConfiguredRoot && *ConfiguredRoot
                   ? std::filesystem::path(ConfiguredRoot)
                   : std::filesystem::temp_directory_path();
        Root /= "ddisasm-ida-listing-test";
        std::filesystem::create_directories(Root);
        Instructions = Root / "instructions.tsv";
        CodeBlocks = Root / "code_blocks.tsv";
        Listing = Root / "listing.lst";
    }

    void write(const std::string &Tsv, const std::string &Lst)
    {
        std::ofstream TsvStream(Instructions, std::ios::binary | std::ios::trunc);
        std::ofstream BlockStream(CodeBlocks, std::ios::binary | std::ios::trunc);
        std::ofstream ListingStream(Listing, std::ios::binary | std::ios::trunc);
        ASSERT_TRUE(TsvStream && BlockStream && ListingStream);
        TsvStream << Tsv;
        BlockStream
            << "# start_va\tsize\tsection\tfunction_entry\tfallthrough\tflow_dests\n"
               "0x140001000\t2\t.text\t0x140001000\t\t\n"
               "0x140001010\t1\t.text\t0x140001000\t\t\n"
               "0x140001020\t1\t.text\t0x140001000\t\t\n"
               "0x140001030\t1\t.text\t0x140001000\t\t\n"
               "0x140002000\t2\t.text\t0x140002000\t\t\n"
               "0x140002010\t1\t.text\t0x140002000\t\t\n";
        ListingStream << Lst;
    }

    std::filesystem::path Root;
    std::filesystem::path Instructions;
    std::filesystem::path CodeBlocks;
    std::filesystem::path Listing;
};

const char *Header =
    "# va\tsize\tsection\tfunction_entry\tmnemonic\toperands\tflow_type\tfallthrough\tbytes\n";
} // namespace

TEST(Unit_IdaListing, AddresslessAnchorsWidthsResyncAndJumpTableSuffix)
{
    TemporaryIdaFixture Fixture;
    Fixture.write(
        std::string(Header)
            + "0x140001000\t1\t.text\t0x140001000\tPUSH\tRBX\tFALL_THROUGH\t0x140001001\t53\n"
              "0x140001001\t1\t.text\t0x140001000\tRET\t\tTERMINATOR\t\tC3\n"
              "0x140001010\t1\t.text\t0x140001000\tNOP\t\tFALL_THROUGH\t0x140001011\t90\n"
              "0x140001020\t1\t.text\t0x140001000\tNOP\t\tFALL_THROUGH\t0x140001021\t90\n"
              "0x140001030\t1\t.text\t0x140001000\tNOP\t\tFALL_THROUGH\t0x140001031\t90\n",
        "sub_140001000 proc near\n"
        "push rbx\n"
        "retn\n"
        "db 14 dup(0)\n"
        "nop\n"
        "not_a_real_mnemonic\n"
        "nop\n"
        "loc_140001020:\n"
        "nop\n"
        "jpt_140001030:\n"
        "db 15 dup(0)\n"
        "nop\n"
        "sub_140001000 endp\n");

    HintsLoader Loader;
    Loader.readAnalyzerCodeBlocks(Fixture.CodeBlocks.string());
    Loader.readAnalyzerInstructions(Fixture.Instructions.string());
    Loader.readAnalyzerIdaListing(Fixture.Listing.string());
    const auto &Stats = Loader.getIdaListingStats();
    EXPECT_EQ(Stats.ReconstructedInstructions, 2u);
    EXPECT_EQ(Stats.ExactInstructions, 2u);
    EXPECT_EQ(Stats.ConsensusInstructions, 2u);
    EXPECT_EQ(Stats.RejectedJumpTableAnchors, 1u);
    EXPECT_GE(Stats.Desynchronizations, 2u);
}

TEST(Unit_IdaListing, FailsClosedOnRawTsvMismatchAndUnknownEmitter)
{
    TemporaryIdaFixture Fixture;
    Fixture.write(
        std::string(Header)
            + "0x140002000\t2\t.text\t0x140002000\tNOP\t\tFALL_THROUGH\t0x140002002\t90\n"
              "0x140002010\t1\t.text\t0x140002000\tNOP\t\tFALL_THROUGH\t0x140002011\t90\n",
        "sub_140002000 proc near\n"
        "nop\n"
        "loc_140002010:\n"
        "SomeTypedObject <1,2,3>\n"
        "nop\n");

    HintsLoader Loader;
    Loader.readAnalyzerCodeBlocks(Fixture.CodeBlocks.string());
    Loader.readAnalyzerInstructions(Fixture.Instructions.string());
    Loader.readAnalyzerIdaListing(Fixture.Listing.string());
    const auto &Stats = Loader.getIdaListingStats();
    EXPECT_EQ(Stats.ReconstructedInstructions, 0u);
    EXPECT_EQ(Stats.ExactInstructions, 0u);
    EXPECT_EQ(Stats.ConsensusInstructions, 0u);
    EXPECT_EQ(Stats.Desynchronizations, 2u);
}

TEST(Offline_IdaListing, ExactFixtureCountsAndTupleHash)
{
    const char *Tsv = std::getenv("DDISASM_IDA_TSV");
    const char *CodeBlocks = std::getenv("DDISASM_IDA_CODE_BLOCKS");
    const char *Listing = std::getenv("DDISASM_IDA_LISTING");
    if(!Tsv || !*Tsv || !CodeBlocks || !*CodeBlocks || !Listing || !*Listing)
    {
        GTEST_SKIP() << "DDISASM_IDA_CODE_BLOCKS/DDISASM_IDA_TSV/"
                        "DDISASM_IDA_LISTING are not configured";
    }

    HintsLoader Loader;
    Loader.readAnalyzerCodeBlocks(CodeBlocks);
    Loader.readAnalyzerInstructions(Tsv);
    Loader.readAnalyzerIdaListing(Listing);
    const auto &Stats = Loader.getIdaListingStats();
    const std::string Path = Listing;
    if(Path.find("14aug26") != std::string::npos)
    {
        EXPECT_EQ(Stats.ReconstructedInstructions, 8208476u);
        EXPECT_EQ(Stats.ExactInstructions, 8208428u);
        EXPECT_EQ(Stats.ConsensusInstructions, 8153675u);
    }
    else if(Path.find("18aug26II") != std::string::npos)
    {
        EXPECT_EQ(Stats.ReconstructedInstructions, 7831227u);
        EXPECT_EQ(Stats.ExactInstructions, 7831185u);
        EXPECT_EQ(Stats.ConsensusInstructions, 7772566u);
    }
    else
    {
        FAIL() << "Unknown offline fixture path: " << Path;
    }
    EXPECT_NE(Stats.ExactTupleHash, 1469598103934665603ULL);
}
