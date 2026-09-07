#include <gtest/gtest.h>
#include "../passes/PeImageBaseFlow.h"
#include "../passes/PeEhMetadata.h"
#include "../AuxDataSchema.h"
#include <capstone/capstone.h>
#include <cstring>

namespace
{
class PeImageBaseFlow : public testing::Test
{
protected:
    static constexpr uint64_t Image = 0x140000000, Start = Image + 0x1000;
    gtirb::Context Context;
    gtirb::IR *IR = gtirb::IR::Create(Context);
    gtirb::Module *M = IR->addModule(Context, "flow-test");
    gtirb::Section *Text = M->addSection(Context, ".text");
    gtirb::ByteInterval *BI = nullptr;
    void SetUp() override
    {
        M->setFileFormat(gtirb::FileFormat::PE);
        M->setISA(gtirb::ISA::X64);
        M->setPreferredAddr(gtirb::Addr(Image));
        Text->addFlag(gtirb::SectionFlag::Executable);
        const std::vector<uint8_t> Bytes(128, 0xcc);
        BI = Text->addByteInterval(Context, gtirb::Addr(Start), Bytes.begin(), Bytes.end());
    }
    void raw(size_t Offset, std::initializer_list<uint8_t> Bytes)
    { std::copy(Bytes.begin(), Bytes.end(), BI->rawBytes<uint8_t>() + Offset); }
    void lea(size_t Offset, bool Wide = true, int64_t Addend = 0)
    {
        raw(Offset, {uint8_t(Wide ? 0x48 : 0x40), 0x8d, 0x2d, 0, 0, 0, 0});
        const auto Disp = static_cast<int32_t>(Image + Addend - (Start + Offset + 7));
        std::memcpy(BI->rawBytes<uint8_t>() + Offset + 3, &Disp, 4);
    }
    auto *block(size_t Offset, size_t Size)
    { return BI->addBlock<gtirb::CodeBlock>(Context, Offset, Size); }
    auto run(size_t End, std::initializer_list<size_t> Offsets)
    {
        std::vector<uint64_t> Queries;
        for(size_t Offset : Offsets) Queries.push_back(Start + Offset);
        return ddisasm::analyzePeImageBaseFlow(*M, {{Start, Start + End}}, Queries);
    }
    std::optional<int64_t> value(const ddisasm::PeImageBaseFlowResult &R, size_t Offset,
                                 unsigned Reg = X86_REG_RBP)
    {
        auto It = R.Before.find(Start + Offset);
        return It == R.Before.end() ? std::nullopt : It->second.value(Reg);
    }
};

TEST_F(PeImageBaseFlow, CrossBlockCallsPreserveAbiRegistersWithoutFunctionOwners)
{
    lea(0); block(0, 7);
    raw(7, {0xe8, 0, 0x20, 0, 0}); block(7, 5);
    raw(12, {0x48, 0x89, 0xe8, 0xe8, 0, 0x20, 0, 0, 0x90}); block(12, 9);
    auto R = run(21, {7, 12, 15, 20});
    EXPECT_EQ(value(R, 20), 0);
    EXPECT_EQ(value(R, 15, X86_REG_RAX), 0);
    EXPECT_FALSE(value(R, 20, X86_REG_RAX));
    EXPECT_EQ(R.Regions, 1);
}

TEST_F(PeImageBaseFlow, ChainedFragmentsTransferAcrossRealEdgesButNotAcrossHoles)
{
    lea(0); raw(7,{0xeb,7}); block(0,9);
    raw(16,{0x90}); auto *Target=block(16,1);
    const std::vector<ddisasm::PeRuntimeScope> Scopes{{Start,{{Start,Start+9},{Start+16,Start+17}}}};
    const auto R=ddisasm::analyzePeImageBaseFlowScopes(*M,Scopes,{Start+16});
    EXPECT_EQ(value(R,16),0);
    EXPECT_EQ(R.Regions,1);
    EXPECT_FALSE(Scopes[0].contains(Start+12));
    EXPECT_FALSE(Scopes[0].covers(Start+7,Start+17));
    raw(12,{0x31,0xed}); auto *Outside=block(12,2);
    auto Edge=gtirb::addEdge(Outside,Target,IR->getCFG());
    IR->getCFG()[*Edge]=std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsDirect,gtirb::EdgeType::Branch);
    EXPECT_FALSE(value(ddisasm::analyzePeImageBaseFlowScopes(*M,Scopes,{Start+16}),16));
}

TEST_F(PeImageBaseFlow, AdjacentChainedFragmentsCarryFallthrough)
{
    lea(0); block(0,7); raw(7,{0x90}); block(7,1);
    const std::vector<ddisasm::PeRuntimeScope> Scopes{{Start,{{Start,Start+7},{Start+7,Start+8}}}};
    EXPECT_TRUE(Scopes[0].covers(Start,Start+8));
    EXPECT_EQ(value(ddisasm::analyzePeImageBaseFlowScopes(*M,Scopes,{Start+7}),7),0);
}

TEST_F(PeImageBaseFlow, NativeExternalInteriorJumpIsUnknownWithoutCfgEdge)
{
    lea(0); raw(7,{0x90,0x90}); block(0,9);
    raw(64,{0xe9,0,0,0,0});
    const int32_t Delta=7-69; std::memcpy(BI->rawBytes<uint8_t>()+65,&Delta,4);
    block(64,5);
    EXPECT_FALSE(value(run(9,{7,8}),7));
    EXPECT_FALSE(value(run(9,{7,8}),8));
    EXPECT_EQ(boost::num_edges(IR->getCFG()),0);
}

TEST_F(PeImageBaseFlow, NativeExternalFallthroughAcrossFamilyHoleIsUnknown)
{
    lea(0); raw(7,{0xeb,7}); block(0,9);
    raw(12,{0x90,0x90,0x90,0x90}); block(12,4);
    raw(16,{0x90}); block(16,1);
    const std::vector<ddisasm::PeRuntimeScope> Scopes{{Start,{{Start,Start+9},{Start+16,Start+17}}}};
    EXPECT_FALSE(value(ddisasm::analyzePeImageBaseFlowScopes(*M,Scopes,{Start+16}),16));
    EXPECT_EQ(boost::num_edges(IR->getCFG()),0);
}

TEST_F(PeImageBaseFlow, ExternalEntryInsideOpcodeRejectsTheDecodingProof)
{
    lea(0); raw(7,{0x90}); block(0,8);
    raw(64,{0xe9,0,0,0,0});
    const int32_t Delta=3-69; std::memcpy(BI->rawBytes<uint8_t>()+65,&Delta,4);
    block(64,5);
    const auto R=run(8,{7});
    EXPECT_FALSE(value(R,7));
    EXPECT_EQ(R.RejectedRegions,1);
}

TEST_F(PeImageBaseFlow, UnresolvedLocalEntryCannotPreserveRegistersThroughUnknownBytes)
{
    lea(0); raw(7,{0x75,0xfa,0x90}); block(0,10); // JNE into the LEA immediate.
    EXPECT_FALSE(value(run(10,{9}),9));
}

TEST_F(PeImageBaseFlow, PeChainDecoderUsesExactParentsAndRejectsCycles)
{
    gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::PeDataDirectories>();
    auto *XData=M->addSection(Context,".xdata");
    const std::vector<uint8_t> Bytes(192,0);
    auto *U=XData->addByteInterval(Context,gtirb::Addr(Image+0x2000),Bytes.begin(),Bytes.end());
    auto *P=XData->addByteInterval(Context,gtirb::Addr(Image+0x3000),Bytes.begin(),Bytes.end());
    auto put=[](gtirb::ByteInterval *I,size_t O,uint32_t V) { std::memcpy(I->rawBytes<uint8_t>()+O,&V,4); };
    auto row=[&](gtirb::ByteInterval *I,size_t O,uint32_t B,uint32_t E,uint32_t W) {
        put(I,O,B); put(I,O+4,E); put(I,O+8,W);
    };
    row(P,0,0x1000,0x1010,0x2000);
    row(P,12,0x1010,0x1020,0x2020);
    row(P,24,0x1040,0x1050,0x2040);
    U->rawBytes<uint8_t>()[0]=1;
    U->rawBytes<uint8_t>()[0x20]=0x21;
    U->rawBytes<uint8_t>()[0x40]=0x21;
    row(U,0x24,0x1000,0x1010,0x2000);
    row(U,0x44,0x1010,0x1020,0x2020);
    M->addAuxData<gtirb::schema::PeDataDirectories>(
        gtirb::schema::PeDataDirectories::Type{{"EXCEPTION_TABLE",Image+0x3000,36}});
    auto R=ddisasm::recoverPeRuntimeScopes(*M);
    ASSERT_EQ(R.Scopes.size(),1);
    EXPECT_EQ(R.Scopes[0].Fragments.size(),3);
    EXPECT_EQ(R.ChainedFunctions,2);
    EXPECT_FALSE(R.Scopes[0].contains(Start+0x30));
    // Make root point back to a child: all dependent rows must be rejected.
    U->rawBytes<uint8_t>()[0]=0x21;
    row(U,4,0x1040,0x1050,0x2040);
    R=ddisasm::recoverPeRuntimeScopes(*M);
    EXPECT_TRUE(R.Scopes.empty());
    EXPECT_EQ(R.RejectedFunctions,3);
    // Illegal CHAININFO+EHANDLER is not a valid family either.
    U->rawBytes<uint8_t>()[0]=0x29;
    EXPECT_TRUE(ddisasm::recoverPeRuntimeScopes(*M).Scopes.empty());
}

TEST_F(PeImageBaseFlow, NativeSehScopeTableRecoversExecutableRvaFields)
{
    gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::PeDataDirectories>();
    auto *XData = M->addSection(Context, ".xdata");
    auto *PData = M->addSection(Context, ".pdata");
    const std::vector<uint8_t> XBytes(64, 0), PBytes(12, 0);
    auto *U = XData->addByteInterval(
        Context, gtirb::Addr(Image + 0x2000), XBytes.begin(), XBytes.end());
    auto *P = PData->addByteInterval(
        Context, gtirb::Addr(Image + 0x3000), PBytes.begin(), PBytes.end());
    const auto put = [](gtirb::ByteInterval *I, size_t O, uint32_t V) {
        std::memcpy(I->rawBytes<uint8_t>() + O, &V, 4);
    };
    put(P, 0, 0x1000); put(P, 4, 0x1080); put(P, 8, 0x2000);
    U->rawBytes<uint8_t>()[0] = 0x09; // version 1, UNW_FLAG_EHANDLER
    put(U, 4, 0x1060);               // language-specific handler
    put(U, 8, 1);                    // one C_SCOPE_TABLE record
    put(U, 12, 0x1004);              // BeginAddress
    put(U, 16, 0x1020);              // EndAddress
    put(U, 20, 0x1040);              // HandlerAddress
    put(U, 24, 0x1020);              // JumpTarget
    auto *Handler = block(0x60, 1);
    M->addSymbol(Context, Handler, "__C_specific_handler");
    M->addAuxData<gtirb::schema::PeDataDirectories>(
        gtirb::schema::PeDataDirectories::Type{
            {"EXCEPTION_TABLE", Image + 0x3000, 12}});

    const auto R = ddisasm::recoverPeSehMetadata(*M);
    ASSERT_TRUE(R.Accepted) << R.Diagnostic;
    ASSERT_EQ(R.ScopeTables, 1);
    ASSERT_EQ(R.Fields.size(), 4);
    EXPECT_EQ(R.Fields[0].Source, Image + 0x200c);
    EXPECT_EQ(R.Fields[0].Target, Image + 0x1004);
    EXPECT_EQ(R.Fields[2].Source, Image + 0x2014);
    EXPECT_EQ(R.Fields[2].Target, Image + 0x1040);

    // HandlerAddress 1 is the execute-handler sentinel and must remain raw.
    put(U, 20, 1);
    const auto Sentinel = ddisasm::recoverPeSehMetadata(*M);
    ASSERT_TRUE(Sentinel.Accepted) << Sentinel.Diagnostic;
    ASSERT_EQ(Sentinel.Fields.size(), 3);
    EXPECT_TRUE(std::none_of(
        Sentinel.Fields.begin(), Sentinel.Fields.end(),
        [](const ddisasm::PeSehRvaField &F) {
            return F.Kind == ddisasm::PeSehFieldKind::Handler;
        }));
}

TEST_F(PeImageBaseFlow, NativeSehScopeTableRejectsForeignProtectedRange)
{
    gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::PeDataDirectories>();
    auto *XData = M->addSection(Context, ".xdata");
    auto *PData = M->addSection(Context, ".pdata");
    const std::vector<uint8_t> XBytes(64, 0), PBytes(12, 0);
    auto *U = XData->addByteInterval(
        Context, gtirb::Addr(Image + 0x2000), XBytes.begin(), XBytes.end());
    auto *P = PData->addByteInterval(
        Context, gtirb::Addr(Image + 0x3000), PBytes.begin(), PBytes.end());
    const auto put = [](gtirb::ByteInterval *I, size_t O, uint32_t V) {
        std::memcpy(I->rawBytes<uint8_t>() + O, &V, 4);
    };
    put(P, 0, 0x1000); put(P, 4, 0x1080); put(P, 8, 0x2000);
    U->rawBytes<uint8_t>()[0] = 0x09;
    put(U, 4, 0x1060); put(U, 8, 1);
    put(U, 12, 0x1080); put(U, 16, 0x1090); // outside runtime scope
    put(U, 20, 0x1040); put(U, 24, 0x1020);
    auto *Handler = block(0x60, 1);
    M->addSymbol(Context, Handler, "__C_specific_handler");
    M->addAuxData<gtirb::schema::PeDataDirectories>(
        gtirb::schema::PeDataDirectories::Type{
            {"EXCEPTION_TABLE", Image + 0x3000, 12}});

    const auto R = ddisasm::recoverPeSehMetadata(*M);
    EXPECT_FALSE(R.Accepted);
    EXPECT_TRUE(R.Fields.empty());
}

TEST_F(PeImageBaseFlow, NativeSehAcceptsIndependentRegularAndNoexceptFamilies)
{
    gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::PeDataDirectories>();
    auto *XData = M->addSection(Context, ".xdata");
    auto *PData = M->addSection(Context, ".pdata");
    const std::vector<uint8_t> XBytes(128, 0), PBytes(24, 0);
    auto *U = XData->addByteInterval(
        Context, gtirb::Addr(Image + 0x2000), XBytes.begin(), XBytes.end());
    auto *P = PData->addByteInterval(
        Context, gtirb::Addr(Image + 0x3000), PBytes.begin(), PBytes.end());
    const auto put = [](gtirb::ByteInterval *I, size_t O, uint32_t V) {
        std::memcpy(I->rawBytes<uint8_t>() + O, &V, 4);
    };
    const auto runtime = [&](size_t O, uint32_t Begin, uint32_t End,
                             uint32_t Unwind) {
        put(P, O, Begin); put(P, O + 4, End); put(P, O + 8, Unwind);
    };
    const auto scope = [&](size_t O, uint32_t Handler, uint32_t Begin,
                           uint32_t End, uint32_t Filter, uint32_t Jump) {
        U->rawBytes<uint8_t>()[O] = 0x09;
        put(U, O + 4, Handler); put(U, O + 8, 1);
        put(U, O + 12, Begin); put(U, O + 16, End);
        put(U, O + 20, Filter); put(U, O + 24, Jump);
    };
    runtime(0, 0x1000, 0x1040, 0x2000);
    runtime(12, 0x1040, 0x1080, 0x2040);
    scope(0, 0x1060, 0x1004, 0x1020, 0x1068, 0x1020);
    scope(0x40, 0x1070, 0x1044, 0x1050, 0x1078, 0x1050);
    M->addSymbol(Context, block(0x60, 1), "__C_specific_handler");
    M->addSymbol(Context, block(0x70, 1), "__C_specific_handler_noexcept");
    M->addAuxData<gtirb::schema::PeDataDirectories>(
        gtirb::schema::PeDataDirectories::Type{
            {"EXCEPTION_TABLE", Image + 0x3000, 24}});

    const auto R = ddisasm::recoverPeSehMetadata(*M);
    ASSERT_TRUE(R.Accepted) << R.Diagnostic;
    EXPECT_EQ(R.HandlerFamilies, 2);
    EXPECT_EQ(R.Handler, 0);
    EXPECT_EQ(R.ScopeTables, 2);
    EXPECT_EQ(R.Fields.size(), 8);
}

TEST_F(PeImageBaseFlow, ReachableUnknownPathDestroysProofAtJoin)
{
    lea(0); raw(7, {0x75, 4}); block(0, 9);
    raw(9, {0x89, 0xc5, 0xeb, 4}); block(9, 4); // MOV EBP,EAX
    raw(13, {0x90, 0x90, 0x90, 0x90}); block(13, 4);
    raw(17, {0x90}); block(17, 1);
    EXPECT_FALSE(value(run(18, {17}), 17));
}

TEST_F(PeImageBaseFlow, MatchedCalleeReturnUsesCallerAbiState)
{
    lea(0); block(0, 7);
    raw(7, {0xe8, 0, 0x20, 0, 0}); block(7, 5);
    raw(12, {0x90}); auto *Continuation = block(12, 1);
    auto *CalleeReturn = M->addProxyBlock(Context);
    auto Edge = gtirb::addEdge(CalleeReturn, Continuation, IR->getCFG());
    IR->getCFG()[*Edge] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsDirect, gtirb::EdgeType::Return);
    EXPECT_EQ(value(run(13, {12}), 12), 0);
    raw(7, {0x90, 0x90, 0x90, 0x90, 0x90});
    EXPECT_FALSE(value(run(13, {12}), 12)); // unmatched return cannot be ignored
}

TEST_F(PeImageBaseFlow, CompleteOwnerCrossingRuntimeEndDoesNotBecomeOpaque)
{
    lea(0); block(0, 7);
    raw(7, {0xff, 0xe0}); block(7, 2);
    raw(9, {0x90, 0x48, 0x89, 0xc3, 0xc3}); block(9, 5);
    EXPECT_EQ(value(run(12, {7}), 7), 0);
}

TEST_F(PeImageBaseFlow, AgreeingPathsKeepProof)
{
    lea(0); raw(7, {0x75, 4}); block(0, 9);
    raw(9, {0x89, 0xc3, 0xeb, 4}); block(9, 4); // MOV EBX,EAX
    raw(13, {0x90, 0x90, 0x90, 0x90}); block(13, 4);
    raw(17, {0x90}); block(17, 1);
    EXPECT_EQ(value(run(18, {17}), 17), 0);
}

TEST_F(PeImageBaseFlow, DifferentAddendsDoNotAgree)
{
    lea(0); raw(7, {0x75, 6}); block(0, 9);
    raw(9, {0x48, 0x83, 0xc5, 4, 0xeb, 1}); block(9, 6);
    raw(15, {0x90}); block(15, 1);
    raw(16, {0x90}); block(16, 1);
    EXPECT_FALSE(value(run(17, {16}), 16));
}

TEST_F(PeImageBaseFlow, UnknownExternalPredecessorIsNotDead)
{
    lea(0); auto *A = block(0, 7);
    raw(7, {0x90}); auto *B = block(7, 1);
    EXPECT_EQ(value(run(8, {7}), 7), 0);
    auto *Unknown = M->addProxyBlock(Context);
    auto Edge = gtirb::addEdge(Unknown, B, IR->getCFG());
    IR->getCFG()[*Edge] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
        gtirb::DirectEdge::IsIndirect, gtirb::EdgeType::Branch);
    EXPECT_FALSE(value(run(8, {7}), 7)); // recompute after the graph changes
    (void)A;
}

TEST_F(PeImageBaseFlow, LoopAndUnknownIndirectReachFixedPoint)
{
    lea(0); block(0, 7);
    raw(7, {0xe8, 0, 0x20, 0, 0, 0x75, 0xf9}); block(7, 7);
    raw(14, {0xff, 0xe0}); block(14, 2);
    const auto R = run(16, {7, 14});
    EXPECT_EQ(value(R, 14), 0);
    EXPECT_EQ(R.IndirectTransfers, 1);
    EXPECT_LT(R.WorklistSteps, 100);
}

TEST_F(PeImageBaseFlow, PartialWritesIncludingHighByteKillAliasFamily)
{
    lea(0); raw(7, {0x48, 0x89, 0xe8, 0xb4, 1, 0x90, 0x40, 0xb5, 1, 0x90});
    block(0, 17);
    const auto R = run(17, {12, 16});
    EXPECT_FALSE(value(R, 12, X86_REG_RAX));
    EXPECT_FALSE(value(R, 16));
}

TEST_F(PeImageBaseFlow, NarrowLeaCannotMaterializeImageBaseAboveFourGiB)
{
    lea(0, false); raw(7, {0x90}); block(0, 8);
    EXPECT_FALSE(value(run(8, {7}), 7));
}

TEST_F(PeImageBaseFlow, FullWidthCopiesAndLeaPreserveExactAddend)
{
    lea(0); raw(7, {0x48, 0x89, 0xeb, 0x48, 0x8d, 0x43, 0x20, 0x90});
    block(0, 15);
    EXPECT_EQ(value(run(15, {14}), 14, X86_REG_RAX), 32);
}

TEST_F(PeImageBaseFlow, InstructionInteriorAndAmbiguousRuntimeRangeAreRejected)
{
    lea(0); raw(7, {0x90}); block(0, 8);
    EXPECT_EQ(run(8, {3}).Before.size(), 0);
    EXPECT_EQ(ddisasm::analyzePeImageBaseFlow(*M,
        {{Start, Start + 8}, {Start, Start + 16}}, {Start + 7}).Before.size(), 0);
}

TEST_F(PeImageBaseFlow, NativeConsumerMayLoadIntoItsIndexRegister)
{
    raw(0, {0x8b, 0x84, 0x85, 0x30, 0x10, 0, 0, 0x48, 0x01, 0xe8, 0xff, 0xe0});
    block(0, 12);
    const auto C = ddisasm::findPeInlineRvaConsumers(*M);
    ASSERT_EQ(C.size(), 1);
    EXPECT_EQ(C.front().LogicalBase, Image + 0x1030);
    EXPECT_EQ(C.front().BaseRegister, X86_REG_RBP);
    EXPECT_EQ(C.front().IndexRegister, X86_REG_RAX);
}

TEST_F(PeImageBaseFlow, NativeConsumerRejectsDestroyedBaseAndNarrowAdd)
{
    // MOV EAX,[RAX+RCX*4+disp]; ADD RAX,RAX
    raw(0, {0x8b, 0x84, 0x88, 0x30, 0x10, 0, 0, 0x48, 0x01, 0xc0, 0xff, 0xe0});
    block(0, 12);
    EXPECT_TRUE(ddisasm::findPeInlineRvaConsumers(*M).empty());
    // MOV EAX,[RBP+RAX*4+disp]; ADD EAX,EBP
    raw(0, {0x8b, 0x84, 0x85, 0x30, 0x10, 0, 0, 0x40, 0x01, 0xe8, 0xff, 0xe0});
    EXPECT_TRUE(ddisasm::findPeInlineRvaConsumers(*M).empty());
}

TEST_F(PeImageBaseFlow, NativeConsumerRejectsAddressSizeAndFsOverrides)
{
    raw(0, {0x67, 0x8b, 0x84, 0x85, 0x30, 0x10, 0, 0, 0x48, 0x01, 0xe8, 0xff, 0xe0});
    block(0, 13);
    EXPECT_TRUE(ddisasm::findPeInlineRvaConsumers(*M).empty());
    raw(0, {0x64});
    EXPECT_TRUE(ddisasm::findPeInlineRvaConsumers(*M).empty());
}
} // namespace
