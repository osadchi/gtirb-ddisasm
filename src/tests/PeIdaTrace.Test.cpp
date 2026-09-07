#include <gtest/gtest.h>
#include "../passes/PeIdaTrace.h"
#include <boost/property_tree/json_parser.hpp>

namespace
{
void orderObjectKeys(boost::property_tree::ptree &Tree)
{
    for(auto &Child : Tree) orderObjectKeys(Child.second);
    // Protobuf map serialization order is unspecified. Sort object keys only;
    // unnamed array elements retain their original order and multiplicity.
    if(!Tree.empty() && !Tree.front().first.empty())
        Tree.sort([](const auto &A, const auto &B) { return A.first < B.first; });
}
}

TEST(PeIdaTrace, RecordsOwnersExpressionsAndDoesNotMutateIr)
{
    gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::SymbolicExpressionSizes>();
    gtirb::Context C;
    auto *IR = gtirb::IR::Create(C);
    auto *M = IR->addModule(C, "trace-only");
    M->setFileFormat(gtirb::FileFormat::PE);
    M->setISA(gtirb::ISA::X64);
    auto *S = M->addSection(C, ".text");
    std::vector<uint8_t> Bytes(64, 0x90);
    auto *BI = S->addByteInterval(C, gtirb::Addr(0x140001000), Bytes.begin(), Bytes.end());
    auto *Code = BI->addBlock<gtirb::CodeBlock>(C, 0, 8);
    auto *Data = BI->addBlock<gtirb::DataBlock>(C, 8, 16);
    auto *From = M->addSymbol(C, Code, "from");
    auto *To = M->addSymbol(C, Data, "to");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(1, 3, To,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    BI->addSymbolicExpression<gtirb::SymAddrAddr>(8, 1, -7, To, From,
        gtirb::SymAttributeSet{});
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(BI->getUUID(), 1), 4}, {gtirb::Offset(BI->getUUID(), 8), 4}});
    std::ostringstream Before, After, Log;
    IR->saveJSON(Before);
    ddisasm::PeIdaTrace Trace(Log);
    Trace.range(*M, "late-functions", "ida-procedure", "before", 0x140001000, 24);
    Trace.range(*M, "late-functions", "ida-procedure", "after", 0x140001000, 24);
    Trace.finish(*M);
    IR->saveJSON(After);
    boost::property_tree::ptree BeforeTree, AfterTree;
    std::istringstream BeforeInput(Before.str()), AfterInput(After.str());
    boost::property_tree::read_json(BeforeInput, BeforeTree);
    boost::property_tree::read_json(AfterInput, AfterTree);
    orderObjectKeys(BeforeTree);
    orderObjectKeys(AfterTree);
    EXPECT_TRUE(BeforeTree == AfterTree);
    EXPECT_NE(Log.str().find("SymAddrConst"), std::string::npos);
    EXPECT_NE(Log.str().find("SymAddrAddr"), std::string::npos);
    EXPECT_NE(Log.str().find(":addend=-7"), std::string::npos);
    EXPECT_NE(Log.str().find("\tcode\t"), std::string::npos);
    EXPECT_NE(Log.str().find("\tdata\t"), std::string::npos);
    EXPECT_NE(Log.str().find("\tfinal\t"), std::string::npos);
}

TEST(PeIdaTrace, EmptyAndOverflowRangesAreDiagnosticOnly)
{
    gtirb::Context C;
    auto *IR = gtirb::IR::Create(C);
    auto *M = IR->addModule(C, "empty");
    M->setFileFormat(gtirb::FileFormat::PE);
    M->setISA(gtirb::ISA::X64);
    std::ostringstream Log;
    ddisasm::PeIdaTrace Trace(Log);
    Trace.range(*M, "early-root", "root", "candidate", 123, 0);
    Trace.range(*M, "early-known", "overflow", "candidate", UINT64_MAX, 16);
    const std::string Text = Log.str();
    EXPECT_EQ(std::count(Text.begin(), Text.end(), '\n'), 3);
    EXPECT_EQ(Log.str().find("owner\t"), std::string::npos);
    EXPECT_NE(Log.str().find("overflow"), std::string::npos);
}
