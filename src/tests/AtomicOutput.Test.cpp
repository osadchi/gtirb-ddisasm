#include <gtest/gtest.h>

#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include "../AtomicOutput.h"

namespace
{
namespace fs = std::filesystem;
using namespace ddisasm::atomic_output;
using namespace std::string_literals;

class AtomicOutputTest : public ::testing::Test
{
protected:
    void SetUp() override
    {
        const char *Configured = std::getenv("DDISASM_TEST_TMP");
        Root = (Configured && *Configured
                    ? fs::path(Configured) : fs::temp_directory_path())
            / ("ddisasm-atomic-output-" + makeRunId());
        ASSERT_TRUE(fs::create_directories(Root));
        Final = Root / "sentinel.gtirb";
        writeFile(Final, Sentinel);
    }

    void TearDown() override
    {
        std::error_code Ignored;
        fs::remove_all(Root, Ignored);
    }

    static void writeFile(const fs::path &Path, const std::string &Bytes)
    {
        std::ofstream Out(Path, std::ios::binary | std::ios::trunc);
        ASSERT_TRUE(Out.is_open());
        Out.write(Bytes.data(), static_cast<std::streamsize>(Bytes.size()));
        ASSERT_TRUE(Out.good());
    }

    static std::string readFile(const fs::path &Path)
    {
        std::ifstream In(Path, std::ios::binary);
        std::ostringstream Bytes(std::ios::binary);
        Bytes << In.rdbuf();
        return Bytes.str();
    }

    void expectSentinelAndNoTemporary() const
    {
        EXPECT_EQ(readFile(Final), Sentinel);
        size_t TemporaryCount = 0;
        for(const fs::directory_entry &Entry : fs::directory_iterator(Root))
            TemporaryCount += Entry.path().filename().string().find(".tmp")
                != std::string::npos;
        EXPECT_EQ(TemporaryCount, 0u);
    }

    fs::path Root;
    fs::path Final;
    const std::string Sentinel = "canonical-sentinel-sha-input\0bytes\xff"s;
};

TEST_F(AtomicOutputTest, WritableProbeNeverOpensOrTruncatesFinal)
{
    checkPathIsWritable(Final);
    expectSentinelAndNoTemporary();
}

TEST_F(AtomicOutputTest, StartupFailurePreservesSentinelBytesAndHash)
{
    EXPECT_THROW(
        writeAtomically(
            Final, true, [](std::ostream &Out) { Out << "replacement"; },
            [](const fs::path &) {}, FaultPoint::Startup),
        std::runtime_error);
    expectSentinelAndNoTemporary();
}

TEST_F(AtomicOutputTest, WriteFailurePreservesSentinelBytesAndHash)
{
    EXPECT_THROW(
        writeAtomically(
            Final, true, [](std::ostream &Out) { Out << "replacement"; },
            [](const fs::path &) {}, FaultPoint::Write),
        std::runtime_error);
    expectSentinelAndNoTemporary();
}

TEST_F(AtomicOutputTest, ValidationFailurePreservesSentinelBytesAndHash)
{
    EXPECT_THROW(
        writeAtomically(
            Final, true, [](std::ostream &Out) { Out << "replacement"; },
            [](const fs::path &) {}, FaultPoint::Validation),
        std::runtime_error);
    expectSentinelAndNoTemporary();
}

TEST_F(AtomicOutputTest, WriterExceptionPreservesSentinelBytesAndHash)
{
    EXPECT_THROW(
        writeAtomically(
            Final, true,
            [](std::ostream &Out) {
                Out << "partial";
                throw std::runtime_error("writer failed");
            },
            [](const fs::path &) {}),
        std::runtime_error);
    expectSentinelAndNoTemporary();
}

TEST_F(AtomicOutputTest, ValidatedPublishReplacesOnceFromSameDirectory)
{
    fs::path Validated;
    writeAtomically(
        Final, true, [](std::ostream &Out) { Out << "replacement"; },
        [&](const fs::path &Temporary) {
            Validated = Temporary;
            EXPECT_EQ(Temporary.parent_path(), Final.parent_path());
            EXPECT_EQ(readFile(Temporary), "replacement");
        });
    EXPECT_EQ(readFile(Final), "replacement");
    EXPECT_FALSE(fs::exists(Validated));
}

TEST_F(AtomicOutputTest, CanonicalAndHardLinkAliasesAreRejected)
{
    const fs::path LexicalAlias = Root / "." / "sentinel.gtirb";
    EXPECT_THROW(
        requireDistinctPaths(Final, {{"ir", LexicalAlias}}),
        std::runtime_error);

    const fs::path HardLink = Root / "hardlink.gtirb";
    std::error_code Error;
    fs::create_hard_link(Final, HardLink, Error);
    ASSERT_FALSE(Error) << Error.message();
    EXPECT_THROW(
        requireDistinctPaths(Final, {{"json", HardLink}}),
        std::runtime_error);
}

TEST_F(AtomicOutputTest, OutputAliasesAreRejectedBeforeWriting)
{
    const fs::path First = Root / "first.out";
    const fs::path Alias = Root / "sub" / ".." / "first.out";
    EXPECT_THROW(
        requireDistinctPaths(Final, {{"ir", First}, {"asm", Alias}}),
        std::runtime_error);
    expectSentinelAndNoTemporary();
}

TEST(AtomicOutputRunIdTest, RejectsTraversalAndAcceptsPortableIds)
{
    EXPECT_TRUE(isSafeRunId("20260828-run_01.test"));
    EXPECT_FALSE(isSafeRunId("../escape"));
    EXPECT_FALSE(isSafeRunId("with/slash"));
    EXPECT_FALSE(isSafeRunId(""));
}

} // namespace
