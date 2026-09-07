#include <gtest/gtest.h>
#include "../passes/PeRel32DataEncoding.h"
#include "../passes/SymbolicExpressionIntervals.h"
#include "../AuxDataSchema.h"
#include <cstring>

namespace
{
class PeRel32DataEncoding : public testing::Test
{
protected:
    static constexpr uint64_t Base=0x140001000;
    gtirb::Context C;
    gtirb::IR *IR=gtirb::IR::Create(C);
    gtirb::Module *M=IR->addModule(C,"relocated-data-encoding");
    gtirb::ByteInterval *BI;
    gtirb::DataBlock *Source,*Target,*Other;
    gtirb::Symbol *From,*To;
    void SetUp() override
    {
        gtirb::AuxDataContainer::registerAuxDataType<gtirb::schema::SymbolicExpressionSizes>();
        M->setFileFormat(gtirb::FileFormat::PE); M->setISA(gtirb::ISA::X64);
        auto *S=M->addSection(C,".text"); S->addFlag(gtirb::SectionFlag::Executable);
        std::vector<uint8_t> Bytes(0x80,0xcc);
        Bytes[0x11]=0xe8;
        const int32_t Disp=0x46-0x16;
        std::memcpy(Bytes.data()+0x12,&Disp,4);
        BI=S->addByteInterval(C,gtirb::Addr(Base),Bytes.begin(),Bytes.end());
        Source=BI->addBlock<gtirb::DataBlock>(C,0x10,7);
        Target=BI->addBlock<gtirb::DataBlock>(C,0x40,16);
        Other=BI->addBlock<gtirb::DataBlock>(C,0x60,8);
        From=M->addSymbol(C,Source,"source"); To=M->addSymbol(C,Target,"target");
        M->addAuxData<gtirb::schema::SymbolicExpressionSizes>(
            {{gtirb::Offset(BI->getUUID(),0x12),4}});
    }
    void expression(gtirb::Symbol *A,gtirb::Symbol *B,int64_t Addend)
    {
        BI->addSymbolicExpression<gtirb::SymAddrAddr>(0x12,1,Addend,A,B,
            gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
    }
    bool preserve(bool Pending=false,const std::map<uint64_t,ddisasm::PeDeferredRel32> *D=nullptr)
    {
        ddisasm::SymbolicExpressionIntervals Fields(*M);
        return ddisasm::canPreservePeRel32DataEncoding(*M,Fields,Base+0x11,5,Pending,D);
    }
};

TEST_F(PeRel32DataEncoding, PreservesValidTargetSourceEncodingAndIndependentMovement)
{
    expression(To,From,0); // (T-6)-S+(6+S-N) == T-N
    ASSERT_TRUE(preserve());
    const auto &E=std::get<gtirb::SymAddrAddr>(*BI->getSymbolicExpression(0x12));
    ASSERT_EQ(BI->removeBlock(Target),gtirb::ChangeStatus::Accepted);
    ASSERT_EQ(BI->addBlock(0x50,Target),gtirb::ChangeStatus::Accepted);
    const int64_t Moved=static_cast<int64_t>(static_cast<uint64_t>(*E.Sym1->getAddress()))
                       -static_cast<int64_t>(static_cast<uint64_t>(*E.Sym2->getAddress()))+E.Offset;
    EXPECT_EQ(Moved,0x56-0x16);
    ASSERT_EQ(BI->removeBlock(Source),gtirb::ChangeStatus::Accepted);
    ASSERT_EQ(BI->addBlock(0x20,Source),gtirb::ChangeStatus::Accepted);
    EXPECT_EQ(static_cast<int64_t>(static_cast<uint64_t>(*E.Sym1->getAddress()))
              -static_cast<int64_t>(static_cast<uint64_t>(*E.Sym2->getAddress()))+E.Offset,0x56-0x26);
}

TEST_F(PeRel32DataEncoding, SameNumberWithForeignTargetOwnerIsNotProof)
{
    auto *Wrong=M->addSymbol(C,Other,"wrong_target");
    expression(Wrong,From,-0x20);
    EXPECT_FALSE(preserve());
}

TEST_F(PeRel32DataEncoding, SameNumberWithForeignSourceOwnerIsNotProof)
{
    auto *Wrong=M->addSymbol(C,Other,"wrong_source");
    expression(To,Wrong,0x50);
    EXPECT_FALSE(preserve());
}

TEST_F(PeRel32DataEncoding, WrongAddendIsNotPreserved)
{
    expression(To,From,1);
    EXPECT_FALSE(preserve());
}

TEST_F(PeRel32DataEncoding, PendingExactSymbolsAreResolvedByUniqueOwner)
{
    auto *A=M->addSymbol(C,gtirb::Addr(Base+0x40),"unbound_target");
    auto *B=M->addSymbol(C,gtirb::Addr(Base+0x10),"unbound_source");
    expression(A,B,0);
    EXPECT_FALSE(preserve()); EXPECT_TRUE(preserve(true));
    BI->addBlock<gtirb::DataBlock>(C,0x3f,3);
    EXPECT_FALSE(preserve(true));
}

TEST_F(PeRel32DataEncoding, PendingInteriorNumericSymbolIsNotOwnerProof)
{
    auto *A=M->addSymbol(C,gtirb::Addr(Base+0x46),"absolute_target");
    expression(A,From,-6);
    EXPECT_FALSE(preserve()); EXPECT_FALSE(preserve(true));
}

TEST_F(PeRel32DataEncoding, DeferredNativeOperandKeepsWholeDataOwner)
{
    const std::map<uint64_t,ddisasm::PeDeferredRel32> Plan{{Base+0x11,{Base+0x46,true}}};
    EXPECT_FALSE(preserve());
    EXPECT_TRUE(preserve(true,&Plan));
    EXPECT_EQ(Source->getAddress(),gtirb::Addr(Base+0x10)); EXPECT_EQ(Source->getSize(),7);
    EXPECT_EQ(BI->getSymbolicExpression(0x12),nullptr);
    EXPECT_TRUE(BI->code_blocks().empty());
}

TEST_F(PeRel32DataEncoding, DeferredOperandMustMatchOpcodeTargetAndOwner)
{
    std::map<uint64_t,ddisasm::PeDeferredRel32> Plan{{Base+0x11,{Base+0x46,false}}};
    EXPECT_FALSE(preserve(true,&Plan));
    Plan.begin()->second={Base+0x47,true};
    EXPECT_FALSE(preserve(true,&Plan));
    Plan.begin()->second.Target=Base+0x46;
    Source->setSize(5); BI->addBlock<gtirb::DataBlock>(C,0x15,2);
    EXPECT_FALSE(preserve(true,&Plan));
}

TEST_F(PeRel32DataEncoding, DeferredOperandCannotCrossOutputSections)
{
    auto *S=M->addSection(C,".other"); S->addFlag(gtirb::SectionFlag::Executable);
    auto *TBI=S->addByteInterval(C,gtirb::Addr(Base+0x40),16);
    BI->removeBlock(Target); TBI->addBlock(0,Target);
    const std::map<uint64_t,ddisasm::PeDeferredRel32> Plan{{Base+0x11,{Base+0x46,true}}};
    EXPECT_FALSE(preserve(true,&Plan));
}

TEST_F(PeRel32DataEncoding, OverlappingExpressionRejectsWholeEncoding)
{
    expression(To,From,0);
    BI->addSymbolicExpression<gtirb::SymAddrConst>(0x15,0,To);
    (*M->getAuxData<gtirb::schema::SymbolicExpressionSizes>())[
        gtirb::Offset(BI->getUUID(),0x15)]=4;
    EXPECT_FALSE(preserve());
    const std::map<uint64_t,ddisasm::PeDeferredRel32> Plan{{Base+0x11,{Base+0x46,true}}};
    BI->removeSymbolicExpression(0x12);
    EXPECT_FALSE(preserve(true,&Plan));
}
}
