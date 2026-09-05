#include <gtest/gtest.h>

#include <limits>
#include <string>
#include <string_view>

#include "../IdaListingAddress.h"

TEST(IdaListingAddress, PreservesPe32AddressAndContent)
{
    const std::string_view Line = ".text:00401000\tpush ebp";
    const auto Parsed = parseIdaListingAddress(Line);
    ASSERT_TRUE(Parsed);
    EXPECT_EQ(Parsed->Va, 0x401000u);
    EXPECT_EQ(Line.substr(0, Parsed->SectionEnd), ".text");
    EXPECT_EQ(Line.substr(Parsed->ContentBegin), "\tpush ebp");
}

TEST(IdaListingAddress, PreservesFullPe64AddressAndContent)
{
    const std::string_view Line = ".text:0000000140001000 mov rax, rbx";
    const auto Parsed = parseIdaListingAddress(Line);
    ASSERT_TRUE(Parsed);
    EXPECT_EQ(Parsed->Va, UINT64_C(0x140001000));
    EXPECT_EQ(Line.substr(Parsed->ContentBegin), " mov rax, rbx");
}

TEST(IdaListingAddress, DoesNotCollapseDistinctPe64AddressesToOne)
{
    const auto First = parseIdaListingAddress(".text:0000000140001000 first:");
    const auto Second = parseIdaListingAddress(".text:0000000140001020 second:");
    ASSERT_TRUE(First);
    ASSERT_TRUE(Second);
    EXPECT_EQ(Second->Va - First->Va, 0x20u);
    EXPECT_NE(First->Va, 1u);
}

TEST(IdaListingAddress, SupportsWideAddressesAcrossListingKinds)
{
    for(const std::string_view Body : {
            " dd offset target", " func proc near", " func endp",
            " ; [00000001 BYTES: COLLAPSED FUNCTION nullsub]",
            " mov eax, offset loc_target"})
    {
        const std::string Line = ".rdata:000000014123aBcd" + std::string(Body);
        const auto Parsed = parseIdaListingAddress(Line);
        ASSERT_TRUE(Parsed) << Body;
        EXPECT_EQ(Parsed->Va, UINT64_C(0x14123abcd));
        EXPECT_EQ(std::string_view(Line).substr(Parsed->ContentBegin), Body);
    }
}

TEST(IdaListingAddress, SupportsIntermediateWidthsAndUpperBoundary)
{
    const auto Intermediate = parseIdaListingAddress(".text:140001000 ret");
    ASSERT_TRUE(Intermediate);
    EXPECT_EQ(Intermediate->Va, UINT64_C(0x140001000));
    const auto Highest = parseIdaListingAddress(".text:FFFFFFFFFFFFFFFF");
    ASSERT_TRUE(Highest);
    EXPECT_EQ(Highest->Va, std::numeric_limits<uint64_t>::max());
    EXPECT_EQ(Highest->ContentBegin, std::string_view(".text:FFFFFFFFFFFFFFFF").size());
}

TEST(IdaListingAddress, RejectsPartialMalformedAndOverflowingAddresses)
{
    for(const std::string_view Line : {
            "", "; no listing address", ":00401000 ret", ".text:",
            ".text: 00401000 ret", ".text:0401000 ret", ".text:0040100Z ret",
            ".text:00401000label:", ".text:00401000;comment",
            ".text:0000000140001000G ret", ".text:10000000000000000 ret",
            ".text:00000000000000001 ret", ".text:+0401000 ret",
            ".text:-0401000 ret", ".text:0x00401000 ret"})
    {
        EXPECT_FALSE(parseIdaListingAddress(Line)) << Line;
    }
}

TEST(IdaListingAddress, AcceptsAddressOnlyAndWhitespaceDelimiters)
{
    for(const std::string_view Suffix : {"", " ", "\t", "\r", "\r\n"})
    {
        const std::string Line = ".text:00000000" + std::string(Suffix);
        const auto Parsed = parseIdaListingAddress(Line);
        ASSERT_TRUE(Parsed);
        EXPECT_EQ(Parsed->Va, 0u);
        EXPECT_EQ(std::string_view(Line).substr(Parsed->ContentBegin), Suffix);
    }
}
