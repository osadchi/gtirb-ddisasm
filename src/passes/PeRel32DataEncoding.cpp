#include "PeRel32DataEncoding.h"
#include "BlockIntervalQuery.h"
#include "SymbolicExpressionIntervals.h"
#include "../AuxDataSchema.h"
#include <capstone/capstone.h>
#include <cstring>
#include <limits>
#include <optional>

namespace ddisasm
{
namespace
{
using VA=uint64_t;
struct Owner
{
    const gtirb::Node *Node=nullptr;
    VA Begin=0,Size=0;
    bool Data=false;
    bool contains(VA A,VA N=1) const
    {
        return Node && A>=Begin && A-Begin<Size && N<=Size-(A-Begin);
    }
};
Owner owner(const gtirb::Module &M,VA A)
{
    Owner Result;
    for(const auto &B:M.findCodeBlocksOn(gtirb::Addr(A)))
        if(B.getSize())
        {
            if(Result.Node) return {};
            Result={&B,static_cast<VA>(*B.getAddress()),B.getSize(),false};
        }
    for(const auto &B:M.findDataBlocksOn(gtirb::Addr(A)))
        if(B.getSize())
        {
            if(Result.Node) return {};
            Result={&B,static_cast<VA>(*B.getAddress()),B.getSize(),true};
        }
    return Result;
}
bool tracks(const gtirb::Module &M,const gtirb::Symbol *S,const Owner &O,
            bool PendingSymbols)
{
    if(!S || !O.Node || S->getModule()!=&M || !S->getAddress()) return false;
    if(S->hasReferent())
        return S->getReferent<gtirb::CodeBlock>()==O.Node
            || S->getReferent<gtirb::DataBlock>()==O.Node;
    // At this stage inferred symbols still carry addresses. Only an exact
    // unique owner start can be guaranteed to bind to O in connectSymbols.
    return PendingSymbols && !S->getAtEnd()
        && static_cast<VA>(*S->getAddress())==O.Begin
        && owner(M,O.Begin).Node==O.Node;
}
std::optional<int64_t> sum(int64_t A,int64_t B)
{
    if((B>0 && A>INT64_MAX-B) || (B<0 && A<INT64_MIN-B)) return {};
    return A+B;
}
struct Decoder
{
    csh Handle=0;
    cs_insn *Instruction=nullptr;
    Decoder()
    {
        if(cs_open(CS_ARCH_X86,CS_MODE_64,&Handle)==CS_ERR_OK)
        {
            cs_option(Handle,CS_OPT_DETAIL,CS_OPT_ON);
            Instruction=cs_malloc(Handle);
        }
    }
    ~Decoder() { if(Instruction) cs_free(Instruction,1); if(Handle) cs_close(&Handle); }
};
}

bool canPreservePeRel32DataEncoding(gtirb::Module &M,SymbolicExpressionIntervals &Fields,
                                  VA Begin,VA Size,bool PendingSymbols,
                                  const std::map<VA,PeDeferredRel32> *Deferred)
{
    if(M.getFileFormat()!=gtirb::FileFormat::PE || M.getISA()!=gtirb::ISA::X64
       || !Size || Begin>static_cast<VA>(INT64_MAX)
       || Size>static_cast<VA>(INT64_MAX)-Begin) return false;
    auto Intervals=M.findByteIntervalsOn(gtirb::Addr(Begin));
    if(Intervals.empty()) return false;
    auto *BI=&*Intervals.begin();
    if(std::next(Intervals.begin())!=Intervals.end() || !BI->getAddress()
       || !BI->getSection()->isFlagSet(gtirb::SectionFlag::Executable)) return false;
    const VA Offset=Begin-static_cast<VA>(*BI->getAddress());
    if(Offset>BI->getInitializedSize() || Size>BI->getInitializedSize()-Offset) return false;
    for(auto *B:findBlocksIntersectingRange<gtirb::CodeBlock>(
            *BI,gtirb::Addr(Begin),gtirb::Addr(Begin+Size)))
        if(B->getSize()) return false;
    Decoder D;
    if(!D.Instruction) return false;
    const auto *Sizes=M.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    const uint8_t *Bytes=BI->rawBytes<uint8_t>()+Offset;
    size_t Left=Size;
    VA PC=Begin;
    bool Relocated=false;
    while(Left)
    {
        if(!cs_disasm_iter(D.Handle,&Bytes,&Left,&PC,D.Instruction)) return false;
        const auto &I=*D.Instruction;
        const auto &X=I.detail->x86;
        const auto Source=owner(M,I.address);
        if(!Source.Data || !Source.contains(I.address,I.size)) return false;
        if(I.id==X86_INS_NOP || I.id==X86_INS_INT3)
        {
            if(Fields.overlaps(*BI,I.address-static_cast<VA>(*BI->getAddress()),I.size))
                return false;
            continue;
        }
        if(!(cs_insn_group(D.Handle,&I,CS_GRP_CALL) || cs_insn_group(D.Handle,&I,CS_GRP_JUMP))
           || X.op_count!=1 || X.operands[0].type!=X86_OP_IMM
           || (X.encoding.imm_size!=1 && X.encoding.imm_size!=4)
           || !X.encoding.imm_offset
           || X.encoding.imm_offset+X.encoding.imm_size!=I.size) return false;
        const VA Target=static_cast<VA>(X.operands[0].imm);
        if(Target>static_cast<VA>(INT64_MAX)) return false;
        const auto Destination=owner(M,Target);
        if(!Destination.Node) return false;
        const auto *TB=gtirb::dyn_cast<gtirb::DataBlock>(Destination.Node);
        const auto *TC=gtirb::dyn_cast<gtirb::CodeBlock>(Destination.Node);
        const auto *TargetBI=TB?TB->getByteInterval():TC->getByteInterval();
        if(!TargetBI || TargetBI->getSection()!=BI->getSection()) return false;
        const VA Field=I.address-static_cast<VA>(*BI->getAddress())+X.encoding.imm_offset;
        const auto *Expression=BI->getSymbolicExpression(Field);
        if(Sizes)
            if(auto It=Sizes->find(gtirb::Offset(BI->getUUID(),Field));
               It!=Sizes->end() && It->second!=X.encoding.imm_size) return false;
        bool Planned=false;
        if(PendingSymbols && Deferred && I.size==5 && X.encoding.imm_offset==1
           && (I.bytes[0]==0xe8 || I.bytes[0]==0xe9))
        {
            const auto It=Deferred->find(I.address);
            if(It!=Deferred->end() && It->second.Target==Target
               && It->second.Call==(I.bytes[0]==0xe8)) Planned=true;
        }
        // The late materializer first creates/validates an absolute target
        // expression, then emits target-source+addend for a data-owned E8/E9.
        // Do not accept any pre-existing expression it would refuse to repair.
        if(Planned && (!Expression || std::holds_alternative<gtirb::SymAddrConst>(*Expression)))
        {
            if(Expression)
            {
                const auto &SC=std::get<gtirb::SymAddrConst>(*Expression);
                if(!SC.Sym || !SC.Sym->getAddress()
                   || static_cast<VA>(*SC.Sym->getAddress())>static_cast<VA>(INT64_MAX)) return false;
                const auto Actual=sum(static_cast<int64_t>(static_cast<VA>(*SC.Sym->getAddress())),SC.Offset);
                if(!Actual || *Actual!=static_cast<int64_t>(Target)) return false;
            }
            if(Fields.overlaps(*BI,Field,4,Expression!=nullptr)
               || Fields.overlaps(*BI,I.address-static_cast<VA>(*BI->getAddress()),1)) return false;
            Relocated=true;
            continue;
        }
        const auto *Value=Expression?std::get_if<gtirb::SymAddrAddr>(Expression):nullptr;
        if(!Value || Value->Scale!=1 || !Value->Attributes.count(gtirb::SymAttribute::PCREL)
           || !tracks(M,Value->Sym1,Destination,PendingSymbols)
           || !tracks(M,Value->Sym2,Source,PendingSymbols)) return false;
        const VA A=static_cast<VA>(*Value->Sym1->getAddress());
        const VA B=static_cast<VA>(*Value->Sym2->getAddress());
        if(A>static_cast<VA>(INT64_MAX) || B>static_cast<VA>(INT64_MAX)) return false;
        const auto Actual=sum(static_cast<int64_t>(A)-static_cast<int64_t>(B),Value->Offset);
        const int64_t Expected=static_cast<int64_t>(Target)-static_cast<int64_t>(PC);
        if(!Actual || *Actual!=Expected) return false;
        if(Fields.overlaps(*BI,Field,X.encoding.imm_size,true)) return false;
        // No unaccounted symbolic prefix or opcode may be silently retained.
        if(Fields.overlaps(*BI,I.address-static_cast<VA>(*BI->getAddress()),X.encoding.imm_offset))
            return false;
        Relocated=true;
    }
    return Relocated;
}
}
