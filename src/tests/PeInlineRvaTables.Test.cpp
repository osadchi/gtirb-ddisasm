#include <gtest/gtest.h>
#include "../passes/PeInlineRvaTables.h"
#include "../AuxDataSchema.h"
#include <cstring>

namespace
{
class PeInlineRvaTables : public testing::Test
{
protected:
    static constexpr uint64_t Image = 0x140000000, Start = Image + 0x1000;
    gtirb::Context C;
    gtirb::IR *IR = gtirb::IR::Create(C);
    gtirb::Module *M = IR->addModule(C, "bounded-inline-tables");
    gtirb::Section *Text = M->addSection(C, ".text");
    gtirb::ByteInterval *BI = nullptr;
    gtirb::CodeBlock *FalseCode = nullptr;
    std::set<uint64_t> Dwords;
    std::vector<std::pair<uint64_t, uint64_t>> ByteRows;

    void raw(size_t At, std::initializer_list<uint8_t> Bytes)
    { std::copy(Bytes.begin(), Bytes.end(), BI->rawBytes<uint8_t>() + At); }
    void word(size_t At, uint32_t Value)
    { std::memcpy(BI->rawBytes<uint8_t>() + At, &Value, 4); }
    auto *block(size_t At, size_t Size)
    { return BI->addBlock<gtirb::CodeBlock>(C, At, Size); }
    void consumer(size_t At, size_t Base)
    {
        raw(At, {0x8b,0x84,0x85,0,0,0,0,0x48,0x03,0xc5,0xff,0xe0});
        word(At + 3, static_cast<uint32_t>(Start + Base - Image));
        block(At, 12);
    }
    void SetUp() override
    {
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::Relocations>();
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::SymbolicExpressionSizes>();
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::FunctionEntries>();
        M->setISA(gtirb::ISA::X64); M->setFileFormat(gtirb::FileFormat::PE);
        M->setPreferredAddr(gtirb::Addr(Image));
        Text->addFlag(gtirb::SectionFlag::Executable);
        const std::vector<uint8_t> Bytes(128, 0xcc);
        BI = Text->addByteInterval(C, gtirb::Addr(Start), Bytes.begin(), Bytes.end());
        raw(0, {0x48,0x8d,0x2d,0,0,0,0,0x75,0x17}); // ImageBase; two consumers
        word(3, static_cast<uint32_t>(Image - (Start + 7))); block(0, 9);
        consumer(9, 0x50); consumer(0x20, 0x60);
        for(size_t At : {0x18,0x19,0x30,0x31}) { raw(At, {0xc3}); block(At, 1); }
        const unsigned Targets[] = {0x18,0x19,0x18,0x19,0x30,0x31};
        for(size_t I = 0; I < 6; ++I)
        { word(0x50 + I*4, 0x1000 + Targets[I]); Dwords.insert(Start + 0x50 + I*4); }
        raw(0x4e, {0x90,0x90}); ByteRows.emplace_back(Start + 0x4e, Start + 0x50);
        raw(0x68, {0xc7,0x01,0x01,0,0,0,0xc3}); // following leaf, NO .pdata entry
        FalseCode = block(0x4e, 0x6f - 0x4e);
        auto E = gtirb::addEdge(FalseCode, M->addProxyBlock(C), IR->getCFG());
        IR->getCFG()[*E] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
            gtirb::DirectEdge::IsIndirect, gtirb::EdgeType::Return);
    }
    auto recover()
    { return ddisasm::recoverPeInlineRvaTables(C, *M, {{Start,Start + 0x68}}, Dwords, ByteRows); }
};

TEST_F(PeInlineRvaTables, RecoversSeparateTablesAndPreservesFollowingLeafAndBytes)
{
    const std::vector<uint8_t> Original(BI->rawBytes<uint8_t>(), BI->rawBytes<uint8_t>() + 128);
    const auto Id = FalseCode->getUUID();
    const auto R = recover();
    ASSERT_EQ(R.Tables, 2); ASSERT_EQ(R.Entries, 6); ASSERT_EQ(R.Fields.size(), 8);
    EXPECT_EQ(R.RetypedBytes, 26); EXPECT_EQ(R.PreservedSuffixes, 1);
    EXPECT_EQ(FalseCode->getUUID(), Id);
    EXPECT_EQ(FalseCode->getAddress(), gtirb::Addr(Start + 0x68));
    EXPECT_EQ(FalseCode->getSize(), 7);
    EXPECT_EQ(boost::out_degree(*gtirb::getVertex(FalseCode, IR->getCFG()), IR->getCFG()), 1);
    EXPECT_EQ(std::vector<uint8_t>(BI->rawBytes<uint8_t>(), BI->rawBytes<uint8_t>() + 128), Original);
    EXPECT_TRUE(M->symbols().empty());
    for(const auto &B : BI->code_blocks()) EXPECT_GT(B.getSize(), 0);
    for(const auto &F : R.Fields) EXPECT_NE(F.Source, Start + 0x4c);
    const auto Again = recover();
    EXPECT_EQ(Again.Fields.size(), R.Fields.size());
    EXPECT_EQ(Again.RetypedBytes, 0); EXPECT_EQ(Again.PreservedSuffixes, 0);
}

TEST_F(PeInlineRvaTables, MissingDeclaredSlotDoesNotConvertPartialTable)
{
    Dwords.erase(Start + 0x58);
    EXPECT_TRUE(recover().Fields.empty());
    EXPECT_EQ(FalseCode->getAddress(), gtirb::Addr(Start + 0x4e));
    EXPECT_TRUE(BI->data_blocks().empty());
}

TEST_F(PeInlineRvaTables, ChainedScopeSeparatesLoadTableAndTargetFragments)
{
    const std::vector<ddisasm::PeAddressRange> Ranges{
        {Start,Start+9},{Start+9,Start+0x32},{Start+0x4e,Start+0x68}};
    EXPECT_TRUE(ddisasm::recoverPeInlineRvaTables(C,*M,Ranges,Dwords,ByteRows).Fields.empty());
    const std::vector<ddisasm::PeRuntimeScope> Scopes{{Start,Ranges}};
    const auto R=ddisasm::recoverPeInlineRvaTables(C,*M,Ranges,Dwords,ByteRows,&Scopes);
    EXPECT_EQ(R.Tables,2); EXPECT_EQ(R.Entries,6);
    EXPECT_EQ(R.PreservedSuffixes,1);
}

TEST_F(PeInlineRvaTables, MixedOwnersAndFalseOutgoingBranchDoNotTruncateDwords)
{
    BI->removeBlock(FalseCode);
    auto *First=block(0x4e,4); // complete pseudo SBB, but only half of the first DWORD
    BI->addBlock<gtirb::DataBlock>(C,0x52,14);
    auto *Last=block(0x60,15);
    const auto LastId=Last->getUUID();
    auto Edge=gtirb::addEdge(First,&*BI->findCodeBlocksAt(gtirb::Addr(Start+0x18)).begin(),IR->getCFG());
    IR->getCFG()[*Edge]=std::make_tuple(gtirb::ConditionalEdge::OnTrue,
        gtirb::DirectEdge::IsDirect,gtirb::EdgeType::Branch);
    Edge=gtirb::addEdge(Last,M->addProxyBlock(C),IR->getCFG());
    IR->getCFG()[*Edge]=std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsIndirect,gtirb::EdgeType::Return);
    const std::vector<uint8_t> Original(BI->rawBytes<uint8_t>(),BI->rawBytes<uint8_t>()+128);
    const auto R=recover();
    EXPECT_EQ(R.Entries,6); EXPECT_EQ(R.RetypedBytes,26);
    EXPECT_EQ(Last->getUUID(),LastId); EXPECT_EQ(Last->getAddress(),gtirb::Addr(Start+0x68));
    EXPECT_EQ(Last->getSize(),7);
    EXPECT_FALSE(gtirb::getVertex(First,IR->getCFG()));
    EXPECT_EQ(boost::out_degree(*gtirb::getVertex(Last,IR->getCFG()),IR->getCFG()),1);
    EXPECT_EQ(std::vector<uint8_t>(BI->rawBytes<uint8_t>(),BI->rawBytes<uint8_t>()+128),Original);
    for(const auto &B:BI->code_blocks()) EXPECT_GT(B.getSize(),0);
}

TEST_F(PeInlineRvaTables, InvalidFamiliesCannotFallBackToUnvalidatedRuntimeRows)
{
    const std::vector<ddisasm::PeRuntimeScope> Invalid;
    EXPECT_TRUE(ddisasm::recoverPeInlineRvaTables(C,*M,{{Start,Start+0x68}},Dwords,ByteRows,&Invalid).Fields.empty());
    EXPECT_EQ(FalseCode->getSize(),33);
}

TEST_F(PeInlineRvaTables, DeclaredNumericDwordPrefixStaysRawRatherThanBecomingRva)
{
    BI->removeBlock(FalseCode);
    word(0x4c,0x1018); // A raw DWORD before the consumer's logical base.
    FalseCode=block(0x4c,0x6f-0x4c);
    ByteRows={{Start+0x4c,Start+0x50}};
    const auto R=recover();
    ASSERT_EQ(R.Entries,6);
    for(const auto &F:R.Fields) EXPECT_NE(F.Source,Start+0x4c);
    EXPECT_EQ(BI->getSymbolicExpression(0x4c),nullptr);
    uint32_t Value=0; std::memcpy(&Value,BI->rawBytes<uint8_t>()+0x4c,4);
    EXPECT_EQ(Value,0x1018);
    EXPECT_TRUE(M->symbols().empty());
}

TEST_F(PeInlineRvaTables, NativeIncomingWithoutCfgEdgeStillPreventsDataRetyping)
{
    raw(7,{0x75,0x45}); // Native JNE to the old owner's prefix, without a CFG edge.
    EXPECT_TRUE(recover().Fields.empty());
    EXPECT_EQ(FalseCode->getSize(),33);
    EXPECT_EQ(FalseCode->getAddress(),gtirb::Addr(Start+0x4e));
    EXPECT_TRUE(BI->data_blocks().empty());
}

TEST_F(PeInlineRvaTables, ExistingAdjacentTableKeepsItsSymbolsFieldsAndOwners)
{
    BI->removeBlock(FalseCode);
    block(0x4e,4); BI->addBlock<gtirb::DataBlock>(C,0x52,14);
    auto *Second=BI->addBlock<gtirb::DataBlock>(C,0x60,4);
    auto *Last=BI->addBlock<gtirb::DataBlock>(C,0x64,4);
    block(0x68,7);
    auto *Label=M->addSymbol(C,Second,"existing_table");
    auto *Target=M->addSymbol(C,&*BI->findCodeBlocksAt(gtirb::Addr(Start+0x30)).begin(),"case");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x60,0,Target);
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x64,1,Target);
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(BI->getUUID(),0x60),4},{gtirb::Offset(BI->getUUID(),0x64),4}});
    const auto SecondId=Second->getUUID(), LastId=Last->getUUID();
    const auto R=recover();
    EXPECT_EQ(R.Tables,2); EXPECT_EQ(R.Entries,6);
    EXPECT_EQ(Label->getReferent<gtirb::DataBlock>(),Second);
    EXPECT_EQ(Second->getUUID(),SecondId); EXPECT_EQ(Last->getUUID(),LastId);
    EXPECT_EQ(Second->getSize(),4); EXPECT_EQ(Last->getSize(),4);
    EXPECT_EQ(Second->getAddress(),gtirb::Addr(Start+0x60));
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*BI->getSymbolicExpression(0x60)).Sym,Target);
    EXPECT_EQ(std::get<gtirb::SymAddrConst>(*BI->getSymbolicExpression(0x64)).Offset,1);
}

TEST_F(PeInlineRvaTables, NumericRvaLookingPrefixIsNotAnotherEntry)
{
    word(0x4a, 0x1018); // valid code address, not a declared table field
    auto R = recover();
    ASSERT_EQ(R.Entries, 6);
    for(const auto &F : R.Fields) EXPECT_NE(F.Source, Start + 0x4a);
}

TEST_F(PeInlineRvaTables, RemovesOnlyFalseNativeBranchFieldInsideProvenDword)
{
    BI->removeBlock(FalseCode);
    raw(0x4e,{0x90,0x75}); // JNE's disp8 is the first byte of a proven DWORD.
    auto *Pseudo=block(0x4e,5);
    BI->addBlock<gtirb::DataBlock>(C,0x53,0x68-0x53);
    block(0x68,7);
    auto *Label=M->addSymbol(C,gtirb::Addr(Start+0x69),"false_branch");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x50,0,Label,
        std::set<gtirb::SymAttribute>{gtirb::SymAttribute::PCREL});
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>({{gtirb::Offset(BI->getUUID(),0x50),1}});
    const auto Original=std::vector<uint8_t>(BI->rawBytes<uint8_t>(),BI->rawBytes<uint8_t>()+128);
    const auto R=recover();
    EXPECT_EQ(R.Entries,6); EXPECT_EQ(R.RemovedFalseCodeExpressions,1);
    EXPECT_EQ(BI->getSymbolicExpression(0x50),nullptr);
    EXPECT_EQ(M->getAuxData<gtirb::schema::SymbolicExpressionSizes>()->count(gtirb::Offset(BI->getUUID(),0x50)),0);
    EXPECT_FALSE(gtirb::getVertex(Pseudo,IR->getCFG()));
    EXPECT_EQ(std::vector<uint8_t>(BI->rawBytes<uint8_t>(),BI->rawBytes<uint8_t>()+128),Original);
}

TEST_F(PeInlineRvaTables, NativeIncomingVetoKeepsFalseBranchFieldAtomically)
{
    BI->removeBlock(FalseCode);
    raw(0x4e,{0x90,0x75});
    auto *Pseudo=block(0x4e,5);
    BI->addBlock<gtirb::DataBlock>(C,0x53,0x68-0x53);
    block(0x68,7);
    raw(7,{0x75,0x45}); // True entry into the proposed data prefix.
    auto *Label=M->addSymbol(C,gtirb::Addr(Start+0x69),"false_branch");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x50,0,Label,
        std::set<gtirb::SymAttribute>{gtirb::SymAttribute::PCREL});
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>({{gtirb::Offset(BI->getUUID(),0x50),1}});
    const auto R=recover();
    EXPECT_EQ(R.RemovedFalseCodeExpressions,0); EXPECT_EQ(R.RetypedBytes,0);
    EXPECT_NE(BI->getSymbolicExpression(0x50),nullptr);
    EXPECT_EQ(Pseudo->getSize(),5);
}

TEST_F(PeInlineRvaTables, OpcodeProvesFalseBranchEvenWithoutPcrelAttribute)
{
    BI->removeBlock(FalseCode);
    raw(0x4e,{0x90,0x75}); block(0x4e,5);
    BI->addBlock<gtirb::DataBlock>(C,0x53,0x68-0x53); block(0x68,7);
    auto *Label=M->addSymbol(C,gtirb::Addr(Start+0x69),"false_branch");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x50,0,Label);
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>({{gtirb::Offset(BI->getUUID(),0x50),1}});
    const auto R=recover();
    EXPECT_EQ(R.Entries,6); EXPECT_EQ(R.RemovedFalseCodeExpressions,1);
    EXPECT_EQ(BI->getSymbolicExpression(0x50),nullptr);
}

TEST_F(PeInlineRvaTables, OverlappingNonBranchFieldVetoKeepsAllExpressions)
{
    BI->removeBlock(FalseCode);
    raw(0x4e,{0x90,0x75}); block(0x4e,5);
    BI->addBlock<gtirb::DataBlock>(C,0x53,0x68-0x53); block(0x68,7);
    auto *Label=M->addSymbol(C,gtirb::Addr(Start+0x69),"false_branch");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x50,0,Label,
        std::set<gtirb::SymAttribute>{gtirb::SymAttribute::PCREL});
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x4f,0,Label);
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(BI->getUUID(),0x50),1},{gtirb::Offset(BI->getUUID(),0x4f),4}});
    const auto R=recover();
    EXPECT_EQ(R.RetypedBytes,0); EXPECT_EQ(R.RemovedFalseCodeExpressions,0);
    EXPECT_NE(BI->getSymbolicExpression(0x50),nullptr);
    EXPECT_NE(BI->getSymbolicExpression(0x4f),nullptr);
}

TEST_F(PeInlineRvaTables, TargetMustBeExactExistingCode)
{
    word(0x54, 0x101a); // executable section but no selected code owner
    EXPECT_TRUE(recover().Fields.empty());
    EXPECT_EQ(FalseCode->getSize(), 33);
}

TEST_F(PeInlineRvaTables, UnknownBaseAndNarrowArithmeticAreNotProof)
{
    raw(0, {0x40}); // LEA EBP truncates an image above 4 GiB
    EXPECT_TRUE(recover().Fields.empty());
    raw(0, {0x48}); raw(9 + 7, {0x40}); // ADD EAX,EBP truncates target
    EXPECT_TRUE(recover().Fields.empty());
}

TEST_F(PeInlineRvaTables, ExistingBoundSymbolPreventsMovingCodeOwner)
{
    M->addSymbol(C, FalseCode, "live-owner");
    EXPECT_TRUE(recover().Fields.empty());
    EXPECT_EQ(FalseCode->getAddress(), gtirb::Addr(Start + 0x4e));
}

TEST_F(PeInlineRvaTables, IncomingExecutionPreventsDataRetyping)
{
    auto E = gtirb::addEdge(M->addProxyBlock(C), FalseCode, IR->getCFG());
    IR->getCFG()[*E] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Branch);
    EXPECT_TRUE(recover().Fields.empty());
}

TEST_F(PeInlineRvaTables, DeclaredPrefixCoverageHandlesNestedIntervals)
{
    ByteRows = {{Start + 0x4d,Start + 0x50},{Start + 0x4e,Start + 0x4f}};
    EXPECT_EQ(recover().Entries, 6);
}

TEST_F(PeInlineRvaTables, MissingPrefixOwnershipPreventsRetyping)
{
    ByteRows = {{Start + 0x4e,Start + 0x4f}};
    EXPECT_TRUE(recover().Fields.empty());
}

TEST_F(PeInlineRvaTables, OverlappingSymbolicFieldPreventsGeometryChange)
{
    auto *S = M->addSymbol(C, gtirb::Addr(Image), "numeric-source");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x4f, 0, S);
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>({{gtirb::Offset(BI->getUUID(),0x4f),4}});
    EXPECT_TRUE(recover().Fields.empty());
    EXPECT_NE(BI->getSymbolicExpression(0x4f), nullptr);
}

TEST_F(PeInlineRvaTables, SourceRelocationVetoesImageRelativeInterpretation)
{
    M->addAuxData<gtirb::schema::Relocations>({{Start + 0x4f,"DIR64","",0,0,".text",""}});
    EXPECT_TRUE(recover().Fields.empty());
}

TEST_F(PeInlineRvaTables, SourceMustRemainFullyInitialized)
{
    BI->setInitializedSize(0x67);
    EXPECT_TRUE(recover().Fields.empty());
}

TEST_F(PeInlineRvaTables, IncompleteFollowingCodeIsNotDiscarded)
{
    raw(0x6e, {0xe8});
    EXPECT_TRUE(recover().Fields.empty());
    EXPECT_EQ(FalseCode->getSize(), 33);
}
} // namespace
