#include <gtest/gtest.h>
#include "../passes/PeControlEntryRecovery.h"
#include "../passes/PeCodeOperands.h"
#include "../AuxDataSchema.h"
#include <cstring>

namespace
{
class PeControlEntryRecovery:public testing::Test
{
protected:
    static constexpr uint64_t Base=0x140000000,Start=Base+0x1000;
    gtirb::Context C;
    gtirb::IR *IR=gtirb::IR::Create(C);
    gtirb::Module *M=IR->addModule(C,"native-control-entry");
    gtirb::ByteInterval *BI;
    gtirb::CodeBlock *False;
    void raw(size_t O,std::initializer_list<uint8_t> B) { std::copy(B.begin(),B.end(),BI->rawBytes<uint8_t>()+O); }
    void dword(size_t O,int32_t V) { std::memcpy(BI->rawBytes<uint8_t>()+O,&V,4); }
    auto *code(size_t O,size_t N) { return BI->addBlock<gtirb::CodeBlock>(C,O,N); }
    auto *exact(size_t O) {
        auto R=BI->findCodeBlocksAt(gtirb::Addr(Start+O));
        return R.empty()?nullptr:&*R.begin();
    }
    void SetUp() override
    {
#define REG(T) gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::T>();
        REG(Padding) REG(Alignment) REG(Encodings) REG(CfiDirectives) REG(FunctionEntries)
        REG(FunctionBlocks) REG(Relocations) REG(SymbolicExpressionSizes) REG(MasmPCRelativeOffsets)
        REG(FunctionNames) REG(PeDataDirectories)
        REG(MasmPCRelativeAliases) REG(MasmAddressAliases) REG(MasmDataLabelOffsets)
        REG(MasmPCRelativeBranches) REG(Comments)
        REG(MasmFixedPadding) REG(MasmFixedNops)
#undef REG
        M->setISA(gtirb::ISA::X64); M->setFileFormat(gtirb::FileFormat::PE); M->setPreferredAddr(gtirb::Addr(Base));
        auto *S=M->addSection(C,".text"); S->addFlag(gtirb::SectionFlag::Executable);
        std::vector<uint8_t> Bytes(128,0xcc);
        BI=S->addByteInterval(C,gtirb::Addr(Start),Bytes.begin(),Bytes.end());
        raw(0,{0x75,0x2e}); code(0,2); // independently proven JNE -> split CALL
        raw(0x30,{0xe8,0,0,0,0}); dword(0x31,0x60-0x35);
        BI->addBlock<gtirb::DataBlock>(C,0x2f,5);
        False=code(0x34,5); // last byte of CALL + CC + 3-byte NOP
        raw(0x36,{0x0f,0x1f,0});
        BI->addBlock<gtirb::DataBlock>(C,0x5a,22);
        M->addAuxData<gtirb::schema::Padding>({{gtirb::Offset(BI->getUUID(),0x5a),22}});
    }
    auto recover() { return ddisasm::recoverPeNativeControlEntries(C,*M); }
};

TEST_F(PeControlEntryRecovery, RestoresWholeCallTrapAndNativeCfgWithoutChangingBytes)
{
    const auto Original=std::vector<uint8_t>(BI->rawBytes<uint8_t>(),BI->rawBytes<uint8_t>()+128);
    const auto R=recover();
    EXPECT_EQ(R.Calls,1); EXPECT_EQ(R.Traps,1); EXPECT_EQ(R.Groups,2);
    ASSERT_NE(exact(0x30),nullptr); ASSERT_NE(exact(0x60),nullptr);
    EXPECT_EQ(exact(0x30)->getSize(),5); EXPECT_EQ(exact(0x60)->getSize(),1);
    const auto P=ddisasm::repairPeX64CodeOperands(C,*M);
    EXPECT_GE(P.CfgEdges,2);
    auto &CFG=IR->getCFG(); auto V=gtirb::getVertex(exact(0x30),CFG);
    ASSERT_TRUE(V); EXPECT_EQ(boost::out_degree(*V,CFG),1);
    const auto E=*boost::out_edges(*V,CFG).first;
    EXPECT_EQ(CFG[boost::target(E,CFG)],exact(0x60));
    ASSERT_TRUE(CFG[E]); EXPECT_EQ(std::get<2>(*CFG[E]),gtirb::EdgeType::Call);
    EXPECT_EQ(boost::out_degree(*gtirb::getVertex(exact(0x60),CFG),CFG),0);
    EXPECT_EQ(std::vector<uint8_t>(BI->rawBytes<uint8_t>(),BI->rawBytes<uint8_t>()+128),Original);
    const auto *Pads=M->getAuxData<gtirb::schema::Padding>();
    ASSERT_NE(Pads,nullptr); EXPECT_EQ(Pads->at(gtirb::Offset(BI->getUUID(),0x5a)),6);
    EXPECT_EQ(Pads->at(gtirb::Offset(BI->getUUID(),0x61)),15);
    for(const auto &B:BI->code_blocks()) EXPECT_GT(B.getSize(),0);
    EXPECT_EQ(recover().Groups,0);
}

TEST_F(PeControlEntryRecovery, ExactOffsetFunctionNameFollowsRecoveredCodeEntry)
{
    auto Owners=BI->findDataBlocksOn(gtirb::Addr(Start+0x60));
    ASSERT_EQ(std::distance(Owners.begin(),Owners.end()),1);
    auto *Old=&*Owners.begin();
    ASSERT_EQ(BI->removeBlock(Old),gtirb::ChangeStatus::Accepted);
    BI->addBlock<gtirb::DataBlock>(C,0x5a,6);
    auto *Trap=code(0x60,1);
    BI->addBlock<gtirb::DataBlock>(C,0x61,15);
    auto *Name=M->addSymbol(C,gtirb::Addr(Start+0x60),"trap_code_operand");
    M->addAuxData<gtirb::schema::MasmPCRelativeOffsets>(
        {{Name->getUUID(),gtirb::Offset(BI->getUUID(),0x60)}});
    const auto Function=Trap->getUUID();
    M->addAuxData<gtirb::schema::FunctionEntries>({{Function,{Trap->getUUID()}}});
    M->addAuxData<gtirb::schema::FunctionBlocks>({{Function,{Trap->getUUID()}}});
    M->addAuxData<gtirb::schema::FunctionNames>({{Function,Name->getUUID()}});
    const auto R=ddisasm::repairPeNativeCode(C,*M);
    EXPECT_EQ(R.PromotedCodeAliases,2);
    EXPECT_EQ(Name->getReferent<gtirb::CodeBlock>(),Trap);
    EXPECT_FALSE(Name->getAtEnd());
    EXPECT_FALSE(M->getAuxData<gtirb::schema::MasmPCRelativeOffsets>()->count(Name->getUUID()));
    EXPECT_EQ(M->getAuxData<gtirb::schema::FunctionNames>()->at(Function),Name->getUUID());
    const auto *Expression=BI->getSymbolicExpression(0x31);
    ASSERT_NE(Expression,nullptr);
    const auto &Value=std::get<gtirb::SymAddrConst>(*Expression);
    EXPECT_EQ(Value.Sym,Name); EXPECT_EQ(Value.Offset,0);
    ASSERT_EQ(BI->removeBlock(Trap),gtirb::ChangeStatus::Accepted);
    ASSERT_EQ(BI->addBlock(0x70,Trap),gtirb::ChangeStatus::Accepted);
    EXPECT_EQ(Name->getAddress(),gtirb::Addr(Start+0x70));
    auto Indexed=M->findSymbols(gtirb::Addr(Start+0x70));
    EXPECT_NE(std::find_if(Indexed.begin(),Indexed.end(),
        [&](const auto &S) { return &S==Name; }),Indexed.end());
}

TEST_F(PeControlEntryRecovery, OffsetAliasWithDifferentEmissionAddressIsNotPromoted)
{
    code(0x70,1);
    auto *Name=M->addSymbol(C,gtirb::Addr(Start+0x71),"interior_alias");
    const gtirb::Offset Emission(BI->getUUID(),0x70);
    M->addAuxData<gtirb::schema::MasmPCRelativeOffsets>({{Name->getUUID(),Emission}});
    ddisasm::repairPeNativeCode(C,*M);
    EXPECT_FALSE(Name->hasReferent());
    EXPECT_EQ(Name->getAddress(),gtirb::Addr(Start+0x71));
    EXPECT_EQ(M->getAuxData<gtirb::schema::MasmPCRelativeOffsets>()->at(Name->getUUID()),Emission);
}

TEST_F(PeControlEntryRecovery, OffsetAliasWithOverlappingCodeOwnerIsNotPromoted)
{
    code(0x70,4); code(0x71,1);
    auto *Name=M->addSymbol(C,gtirb::Addr(Start+0x71),"ambiguous_alias");
    M->addAuxData<gtirb::schema::MasmPCRelativeOffsets>(
        {{Name->getUUID(),gtirb::Offset(BI->getUUID(),0x71)}});
    ddisasm::repairPeNativeCode(C,*M);
    EXPECT_FALSE(Name->hasReferent());
    EXPECT_TRUE(M->getAuxData<gtirb::schema::MasmPCRelativeOffsets>()->count(Name->getUUID()));
}

TEST_F(PeControlEntryRecovery, OffsetAliasWithDataOwnerIsNotPromoted)
{
    code(0x70,1); BI->addBlock<gtirb::DataBlock>(C,0x70,1);
    auto *Name=M->addSymbol(C,gtirb::Addr(Start+0x70),"data_code_alias");
    M->addAuxData<gtirb::schema::MasmPCRelativeOffsets>(
        {{Name->getUUID(),gtirb::Offset(BI->getUUID(),0x70)}});
    ddisasm::repairPeNativeCode(C,*M);
    EXPECT_FALSE(Name->hasReferent());
    EXPECT_TRUE(M->getAuxData<gtirb::schema::MasmPCRelativeOffsets>()->count(Name->getUUID()));
}

TEST_F(PeControlEntryRecovery, CompleteRelocatedDataCallIsNotRepartitioned)
{
    BI->removeBlock(False);
    auto Owners=BI->findDataBlocksOn(gtirb::Addr(Start+0x30));
    ASSERT_EQ(std::distance(Owners.begin(),Owners.end()),1);
    auto *Source=&*Owners.begin(); Source->setSize(6);
    BI->addBlock<gtirb::DataBlock>(C,0x35,4);
    auto TargetOwners=BI->findDataBlocksOn(gtirb::Addr(Start+0x60));
    auto *Target=&*TargetOwners.begin();
    auto *From=M->addSymbol(C,Source,"retained_source");
    auto *To=M->addSymbol(C,Target,"retained_target");
    BI->addSymbolicExpression<gtirb::SymAddrAddr>(0x31,1,0,To,From,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(BI->getUUID(),0x31),4}});
    const auto R=ddisasm::repairPeNativeCode(C,*M);
    EXPECT_EQ(R.Entries.PreservedDataEncodings,1);
    EXPECT_EQ(R.Entries.Groups,0);
    EXPECT_EQ(exact(0x30),nullptr); EXPECT_EQ(exact(0x60),nullptr);
    EXPECT_EQ(Source->getSize(),6); EXPECT_EQ(From->getReferent<gtirb::DataBlock>(),Source);
    EXPECT_TRUE(std::holds_alternative<gtirb::SymAddrAddr>(*BI->getSymbolicExpression(0x31)));
}

TEST_F(PeControlEntryRecovery, ExistingRelativeDifferenceIsReconciledBeforeTargetPartition)
{
    raw(0x10,{0xe8,0,0,0,0}); dword(0x11,0x60-0x15);
    auto *Caller=code(0x10,5);
    auto TrapOwner=BI->findDataBlocksOn(gtirb::Addr(Start+0x60));
    ASSERT_FALSE(TrapOwner.empty());
    auto *TargetBase=M->addSymbol(C,&*TrapOwner.begin(),"trap_data_base");
    auto *SourceBase=M->addSymbol(C,Caller,"caller_base");
    // (T-6)-S+(6+S-N) == T-N. This is a valid old representation,
    // not an invalid address merely because it uses two symbols.
    BI->addSymbolicExpression<gtirb::SymAddrAddr>(0x11,1,1,TargetBase,SourceBase,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(BI->getUUID(),0x11),4}});
    // Calling the geometry pass first leaves this target unrecovered.
    const auto Before=recover();
    EXPECT_EQ(Before.Traps,0); EXPECT_GT(Before.RejectedSymbols,0);
    const auto R=ddisasm::repairPeNativeCode(C,*M);
    EXPECT_EQ(R.Operands.ConvertedDifferences,1);
    EXPECT_EQ(R.Entries.Traps,1); EXPECT_EQ(R.Entries.RejectedSymbols,0);
    ASSERT_NE(exact(0x60),nullptr);
    const auto *E=BI->getSymbolicExpression(0x11);
    ASSERT_NE(E,nullptr); ASSERT_TRUE(std::holds_alternative<gtirb::SymAddrConst>(*E));
    const auto &SC=std::get<gtirb::SymAddrConst>(*E);
    ASSERT_TRUE(SC.Sym->getAddress());
    EXPECT_EQ(static_cast<uint64_t>(*SC.Sym->getAddress())+SC.Offset,Start+0x60);
    const auto &CFG=IR->getCFG();
    const auto V=gtirb::getVertex(Caller,CFG); ASSERT_TRUE(V);
    ASSERT_EQ(boost::out_degree(*V,CFG),1);
    const auto Edge=*boost::out_edges(*V,CFG).first;
    EXPECT_EQ(CFG[boost::target(Edge,CFG)],exact(0x60));
    ASSERT_TRUE(CFG[Edge]); EXPECT_EQ(std::get<2>(*CFG[Edge]),gtirb::EdgeType::Call);
    const auto Again=ddisasm::repairPeNativeCode(C,*M);
    EXPECT_EQ(Again.Entries.Groups,0); EXPECT_EQ(Again.Operands.CfgEdges,0);
}

TEST_F(PeControlEntryRecovery, ReconciliationDoesNotEraseAnIncorrectRelativeDifference)
{
    raw(0x10,{0xe8,0,0,0,0}); dword(0x11,0x60-0x15);
    auto *Caller=code(0x10,5);
    auto TrapOwner=BI->findDataBlocksOn(gtirb::Addr(Start+0x60));
    auto *TargetBase=M->addSymbol(C,&*TrapOwner.begin(),"trap_data_base");
    auto *SourceBase=M->addSymbol(C,Caller,"caller_base");
    BI->addSymbolicExpression<gtirb::SymAddrAddr>(0x11,1,2,TargetBase,SourceBase,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
        {{gtirb::Offset(BI->getUUID(),0x11),4}});
    const auto R=ddisasm::repairPeNativeCode(C,*M);
    EXPECT_GT(R.Operands.Conflicts,0); EXPECT_EQ(R.Entries.Traps,0);
    ASSERT_NE(BI->getSymbolicExpression(0x11),nullptr);
    EXPECT_TRUE(std::holds_alternative<gtirb::SymAddrAddr>(*BI->getSymbolicExpression(0x11)));
    EXPECT_EQ(TargetBase->getReferent<gtirb::DataBlock>(),&*TrapOwner.begin());
}

TEST_F(PeControlEntryRecovery, InteriorSymbolRetainsExactAddressAndRelocatesWithInstruction)
{
    auto *S=M->addSymbol(C,False,"interior");
    const auto R=recover(); ASSERT_EQ(R.Calls,1);
    EXPECT_EQ(S->getAddress(),gtirb::Addr(Start+0x34));
    EXPECT_FALSE(S->hasReferent());
    const auto *Offsets=M->getAuxData<gtirb::schema::MasmPCRelativeOffsets>();
    ASSERT_NE(Offsets,nullptr);
    EXPECT_EQ(Offsets->at(S->getUUID()),gtirb::Offset(BI->getUUID(),0x30));
    auto Indexed=M->findSymbols(gtirb::Addr(Start+0x34));
    EXPECT_EQ(std::distance(Indexed.begin(),Indexed.end()),1);
}

TEST_F(PeControlEntryRecovery, AdjacentCallsReanchorUseToIndependentSecondInstruction)
{
    BI->removeBlock(False);
    False=code(0x34,7); // owns part of both calls
    raw(0x35,{0x90,0xe8,0,0,0,0}); dword(0x37,0x60-0x3b);
    raw(2,{0x75,0x32}); code(2,2); // second native incoming branch
    auto *S=M->addSymbol(C,False,"coarse_base");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(3,2,S,
        gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>({{gtirb::Offset(BI->getUUID(),3),1}});
    const auto R=recover();
    ASSERT_EQ(R.Calls,2); EXPECT_EQ(R.ReanchoredExpressions,1);
    ASSERT_NE(exact(0x36),nullptr);
    auto *E=BI->getSymbolicExpression(3); ASSERT_NE(E,nullptr);
    const auto &SC=std::get<gtirb::SymAddrConst>(*E);
    EXPECT_EQ(SC.Sym->getReferent<gtirb::CodeBlock>(),exact(0x36)); EXPECT_EQ(SC.Offset,0);
    // Move only the second instruction, not the first/coarse symbol.
    auto *Second=exact(0x36); BI->removeBlock(Second); BI->addBlock(0x46,Second);
    EXPECT_EQ(static_cast<uint64_t>(*SC.Sym->getAddress())+SC.Offset,Start+0x46);
    EXPECT_EQ(S->getAddress(),gtirb::Addr(Start+0x34));
}

TEST_F(PeControlEntryRecovery, InteriorNativeEntryVetoesGeometry)
{
    raw(2,{0x75,0x30}); code(2,2); // targets the last immediate byte
    const auto R=recover(); EXPECT_EQ(R.Calls,0); EXPECT_GT(R.RejectedEntries,0);
    EXPECT_EQ(False->getAddress(),gtirb::Addr(Start+0x34)); EXPECT_EQ(False->getSize(),5);
}

TEST_F(PeControlEntryRecovery, NonPaddingRemainderIsNotDiscarded)
{
    raw(0x35,{0x48,0x31,0xc0,0xc3});
    EXPECT_EQ(recover().Calls,0); EXPECT_EQ(False->getSize(),5);
}

TEST_F(PeControlEntryRecovery, OverlappingFieldRejectsBeforeAnySymbolOrOwnerChange)
{
    auto *S=M->addSymbol(C,False,"retained");
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x32,0,S);
    M->addAuxData<gtirb::schema::SymbolicExpressionSizes>({{gtirb::Offset(BI->getUUID(),0x32),4}});
    const auto R=recover(); EXPECT_EQ(R.Calls,0); EXPECT_GT(R.RejectedFields,0);
    EXPECT_EQ(S->getReferent<gtirb::CodeBlock>(),False);
    EXPECT_NE(BI->getSymbolicExpression(0x32),nullptr);
}

TEST_F(PeControlEntryRecovery, ExistingExternalCfgEntryCannotBeDiscarded)
{
    auto E=gtirb::addEdge(M->addProxyBlock(C),False,IR->getCFG());
    IR->getCFG()[*E]=std::make_tuple(gtirb::ConditionalEdge::OnFalse,gtirb::DirectEdge::IsIndirect,gtirb::EdgeType::Branch);
    EXPECT_EQ(recover().Calls,0);
    EXPECT_EQ(boost::in_degree(*gtirb::getVertex(False,IR->getCFG()),IR->getCFG()),1);
}

TEST_F(PeControlEntryRecovery, NoNativeControlEvidenceLeavesCcAsData)
{
    BI->removeBlock(exact(0));
    EXPECT_EQ(recover().Groups,0); EXPECT_EQ(exact(0x60),nullptr);
}

TEST_F(PeControlEntryRecovery, IntegralAliasInsideImmediateMovesToInstructionStart)
{
    auto *S=M->addSymbol(C,gtirb::Addr(Start+0x34),"exact_integral");
    M->addAuxData<gtirb::schema::MasmPCRelativeOffsets>(
        {{S->getUUID(),gtirb::Offset(BI->getUUID(),0x34)}});
    ASSERT_EQ(recover().Calls,1);
    EXPECT_EQ(S->getAddress(),gtirb::Addr(Start+0x34));
    EXPECT_EQ(M->getAuxData<gtirb::schema::MasmPCRelativeOffsets>()->at(S->getUUID()),
              gtirb::Offset(BI->getUUID(),0x30));
}

TEST_F(PeControlEntryRecovery, EndBindingAndBlockLocalCommentKeepExactPositions)
{
    auto TrapOwner=BI->findDataBlocksOn(gtirb::Addr(Start+0x60));
    ASSERT_FALSE(TrapOwner.empty());
    auto *S=M->addSymbol(C,&*TrapOwner.begin(),"trap_padding_end");
    M->removeSymbol(S); S->setAtEnd(true); M->addSymbol(S);
    M->addAuxData<gtirb::schema::Comments>({{gtirb::Offset(False->getUUID(),1),"after-call"}});
    ASSERT_EQ(recover().Calls,1);
    EXPECT_TRUE(S->getAtEnd()); EXPECT_EQ(S->getAddress(),gtirb::Addr(Start+0x70));
    auto Indexed=M->findSymbols(gtirb::Addr(Start+0x70));
    EXPECT_NE(std::find_if(Indexed.begin(),Indexed.end(),[&](const auto &V) { return &V==S; }),Indexed.end());
    EXPECT_EQ(M->getAuxData<gtirb::schema::Comments>()->at(gtirb::Offset(BI->getUUID(),0x35)),"after-call");
}

TEST_F(PeControlEntryRecovery, UnsupportedAliasGraphVetoesWholeGroup)
{
    auto *S=M->addSymbol(C,False,"interior");
    auto *A=M->addSymbol(C,gtirb::Addr(Start+0x34),"another_alias");
    M->addAuxData<gtirb::schema::MasmAddressAliases>({{A->getUUID(),S->getUUID()}});
    EXPECT_EQ(recover().Calls,0); EXPECT_EQ(S->getReferent<gtirb::CodeBlock>(),False);
}

TEST_F(PeControlEntryRecovery, ExplicitFixedLayoutDirectiveIsNotLost)
{
    M->addAuxData<gtirb::schema::MasmFixedNops>({{False->getUUID(),1}});
    EXPECT_EQ(recover().Calls,0);
    EXPECT_EQ(M->getAuxData<gtirb::schema::MasmFixedNops>()->at(False->getUUID()),1);
}

TEST_F(PeControlEntryRecovery, InferredEntryInsideImmediateFollowsReconstructedInstruction)
{
    const auto Function=False->getUUID();
    auto *S=M->addSymbol(C,False,"old_inferred_entry");
    M->addAuxData<gtirb::schema::FunctionEntries>({{Function,{False->getUUID()}}});
    M->addAuxData<gtirb::schema::FunctionBlocks>({{Function,{False->getUUID()}}});
    M->addAuxData<gtirb::schema::FunctionNames>({{Function,S->getUUID()}});
    const auto R=recover(); ASSERT_EQ(R.Calls,1); EXPECT_EQ(R.RecoveredFunctionEntries,1);
    auto *B=exact(0x30); ASSERT_NE(B,nullptr);
    EXPECT_EQ(M->getAuxData<gtirb::schema::FunctionEntries>()->at(Function),std::set<gtirb::UUID>{B->getUUID()});
    EXPECT_EQ(M->getAuxData<gtirb::schema::FunctionBlocks>()->at(Function),std::set<gtirb::UUID>{B->getUUID()});
    auto Id=M->getAuxData<gtirb::schema::FunctionNames>()->at(Function);
    auto *Name=gtirb::cast<gtirb::Symbol>(gtirb::Node::getByUUID(C,Id));
    EXPECT_EQ(Name->getReferent<gtirb::CodeBlock>(),B);
    EXPECT_EQ(S->getAddress(),gtirb::Addr(Start+0x34));
}

TEST_F(PeControlEntryRecovery, NativeAbsolutePointerToInteriorVetoesEntryRemapping)
{
    uint64_t Address=Start+0x34; std::memcpy(BI->rawBytes<uint8_t>()+0x78,&Address,8);
    M->addAuxData<gtirb::schema::Relocations>({{Start+0x78,"DIR64","",0,0,".text",""}});
    EXPECT_EQ(recover().Calls,0); EXPECT_EQ(False->getSize(),5);
}
}
