#include <gtest/gtest.h>

#include "../AnalyzerIndexedRead.h"

TEST(AnalyzerIndexedRead, AcceptsOnlyIndexedDwordDisp32Loads)
{
    for(const std::string_view Bytes : {"8B848510200000", "418B848610200000",
                                       "428b84a510200000", "448B848610200000"})
        EXPECT_TRUE(isX64IndexedDwordRead(Bytes, Bytes.size() / 2)) << Bytes;
}

TEST(AnalyzerIndexedRead, RejectsOtherWidthsDirectionsAndAddressing)
{
    for(const std::string_view Bytes : {
            "488B848510200000", // QWORD (REX.W).
            "668B848510200000", // WORD.
            "8A848510200000",   // BYTE.
            "89848510200000",   // Write, not read.
            "8B844510200000",   // Scale two.
            "8B84C510200000",   // Scale eight.
            "8B84A510200000",   // SIB index NONE without REX.X.
            "8B841510200000",   // Scale one.
            "8B058510200000",   // No indexed operand.
            "8B048510200000",   // No base (mod=0).
            "8B448510200000",   // disp8 with trailing bytes.
            "678B848510200000"}) // Address-size override.
        EXPECT_FALSE(isX64IndexedDwordRead(Bytes, Bytes.size() / 2)) << Bytes;
}

TEST(AnalyzerIndexedRead, RejectsMalformedOrInexactBytes)
{
    EXPECT_FALSE(isX64IndexedDwordRead("8B848510200000", 8));
    EXPECT_FALSE(isX64IndexedDwordRead("8B84851020000", 7));
    EXPECT_FALSE(isX64IndexedDwordRead("8B84851020000090", 8));
    EXPECT_FALSE(isX64IndexedDwordRead("8B84851020000g", 7));
    EXPECT_FALSE(isX64IndexedDwordRead("", 0));
    EXPECT_FALSE(isX64IndexedDwordRead("8B 84 85 10 20 00 00", 7));
}
