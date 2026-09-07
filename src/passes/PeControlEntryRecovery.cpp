#include "PeControlEntryRecovery.h"
#include "PeRel32DataEncoding.h"
#include "PeNativeControlTargets.h"
#include "PeEhMetadata.h"
#include "SymbolicExpressionIntervals.h"
#include "../AuxDataSchema.h"
#include <algorithm>
#include <cstring>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>

namespace ddisasm
{
namespace
{
using VA=uint64_t;
struct Owner
{
    VA Begin,End;
    gtirb::CodeBlock *Code=nullptr;
    gtirb::DataBlock *Data=nullptr;
    gtirb::Node *node() const { return Code?static_cast<gtirb::Node*>(Code):Data; }
};
struct Piece
{
    VA Begin,End;
    bool Code,Call;
    gtirb::Node *Node=nullptr;
    gtirb::Symbol *Anchor=nullptr;
};
struct Binding { gtirb::Symbol *Symbol; VA Address; bool AtEnd; size_t Piece; };
struct Rewrite
{
    gtirb::ByteInterval *BI;
    VA Offset,Target;
    size_t Piece;
    gtirb::SymbolicExpression Expression;
};
struct Group
{
    gtirb::ByteInterval *BI;
    VA Begin,End;
    std::vector<Piece> Entries,Pieces;
    std::vector<Owner> Owners;
    std::vector<Binding> Bindings;
    std::vector<Rewrite> Rewrites;
    std::map<VA,uint64_t> Alignments;
    bool Valid=true;
};

gtirb::ByteInterval *interval(gtirb::Module &M,VA A,VA Size)
{
    if(!Size || A>UINT64_MAX-Size) return nullptr;
    gtirb::ByteInterval *Found=nullptr;
    for(auto &BI:M.findByteIntervalsOn(gtirb::Addr(A)))
    {
        if(!BI.getAddress() || !BI.getSection()
           || !BI.getSection()->isFlagSet(gtirb::SectionFlag::Executable)) continue;
        VA Start=static_cast<VA>(*BI.getAddress());
        if(A<Start || A-Start>BI.getInitializedSize() || Size>BI.getInitializedSize()-(A-Start)) continue;
        if(Found) return nullptr;
        Found=&BI;
    }
    return Found;
}
std::vector<Owner> owners(gtirb::ByteInterval &BI,VA Begin,VA End)
{
    std::vector<Owner> R;
    for(auto *B:findBlocksIntersectingRange<gtirb::CodeBlock>(BI,gtirb::Addr(Begin),gtirb::Addr(End)))
        if(B->getSize() && B->getAddress()) R.push_back({static_cast<VA>(*B->getAddress()),
            static_cast<VA>(*B->getAddress())+B->getSize(),B,nullptr});
    for(auto *B:findBlocksIntersectingRange<gtirb::DataBlock>(BI,gtirb::Addr(Begin),gtirb::Addr(End)))
        if(B->getSize() && B->getAddress()) R.push_back({static_cast<VA>(*B->getAddress()),
            static_cast<VA>(*B->getAddress())+B->getSize(),nullptr,B});
    std::sort(R.begin(),R.end(),[](const auto &A,const auto &B) { return std::tie(A.Begin,A.End)<std::tie(B.Begin,B.End); });
    return R;
}
bool tiles(const std::vector<Owner> &O,VA Begin,VA End)
{
    VA At=Begin;
    for(const auto &B:O) { if(B.Begin!=At || B.End<=B.Begin) return false; At=B.End; }
    return At==End;
}
std::optional<size_t> containing(const std::vector<Piece> &P,VA A)
{
    for(size_t I=0;I<P.size();++I) if(P[I].Begin<=A && A<P[I].End) return I;
    return {};
}
std::optional<VA> add(VA A,int64_t D)
{
    if(A>static_cast<VA>(INT64_MAX) || (D>0 && A>static_cast<VA>(INT64_MAX-D))) return {};
    if(D<0 && A<static_cast<VA>(-(D+1))+1) return {};
    return static_cast<VA>(static_cast<int64_t>(A)+D);
}
bool padding(gtirb::ByteInterval &BI,VA Begin,VA End,csh D,cs_insn *I)
{
    const uint8_t *Bytes=BI.rawBytes<uint8_t>()+Begin-static_cast<VA>(*BI.getAddress());
    size_t Left=End-Begin; VA PC=Begin;
    while(Left)
        if(!cs_disasm_iter(D,&Bytes,&Left,&PC,I) || (I->id!=X86_INS_NOP && I->id!=X86_INS_INT3)) return false;
    return true;
}
gtirb::Symbol *anchor(gtirb::Context &C,gtirb::Module &M,Piece &P)
{
    if(P.Anchor) return P.Anchor;
    for(auto &S:M.findSymbols(*P.Node))
        if(!S.getAtEnd() && S.getName().rfind(".L_",0)!=0
           && (!P.Anchor || S.getName()<P.Anchor->getName())) P.Anchor=&S;
    if(!P.Anchor)
    {
        std::ostringstream Base; Base<<"L_"<<std::hex<<P.Begin<<"_native_entry";
        std::string Name=Base.str();
        for(unsigned N=1;M.findSymbols(Name);++N) Name=Base.str()+"_"+std::to_string(N);
        if(P.Code) P.Anchor=M.addSymbol(C,gtirb::cast<gtirb::CodeBlock>(P.Node),Name);
        else P.Anchor=M.addSymbol(C,gtirb::cast<gtirb::DataBlock>(P.Node),Name);
    }
    return P.Anchor;
}

// An offset alias is needed while a code target has only a data owner. If
// recovery subsequently supplies an exact CodeBlock, keeping that alias as a
// function name produces LABEL PROC / ENDP rather than a matched PROC / ENDP.
// Rebind the SAME symbol, preserving all uses and FunctionNames UUIDs. An
// equal numeric address alone is not sufficient: the emission offset, symbol
// value, and unique positive code owner must all identify the same entry.
uint64_t promoteExactCodeOffsetAliases(gtirb::Context &C,gtirb::Module &M)
{
    if(M.getFileFormat()!=gtirb::FileFormat::PE || M.getISA()!=gtirb::ISA::X64)
        return 0;
    auto *Offsets=M.getAuxData<gtirb::schema::MasmPCRelativeOffsets>();
    if(!Offsets) return 0;
    struct Candidate { gtirb::UUID Id; gtirb::Symbol *Symbol; gtirb::CodeBlock *Block; };
    std::vector<Candidate> Candidates;
    for(const auto &[Id,O]:*Offsets)
    {
        auto *S=gtirb::dyn_cast_or_null<gtirb::Symbol>(gtirb::Node::getByUUID(C,Id));
        auto *BI=gtirb::dyn_cast_or_null<gtirb::ByteInterval>(gtirb::Node::getByUUID(C,O.ElementId));
        if(!S || S->getModule()!=&M || S->hasReferent() || !S->getAddress()
           || !BI || !BI->getAddress() || !BI->getSection()
           || BI->getSection()->getModule()!=&M
           || !BI->getSection()->isFlagSet(gtirb::SectionFlag::Executable)
           || O.Displacement>=BI->getInitializedSize()) continue;
        const VA Start=static_cast<VA>(*BI->getAddress());
        if(Start>UINT64_MAX-O.Displacement) continue;
        const VA Address=Start+O.Displacement;
        if(static_cast<VA>(*S->getAddress())!=Address) continue;
        gtirb::CodeBlock *Code=nullptr;
        bool Ambiguous=false;
        // Inspect containing owners as well as exact starts. A second block
        // starting earlier must not be mistaken for a unique exact target.
        for(auto &B:M.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(!B.getSize()) continue;
            if(Code || B.getByteInterval()!=BI || B.getOffset()!=O.Displacement)
                { Ambiguous=true; break; }
            Code=&B;
        }
        if(!Code || Ambiguous) continue;
        for(auto &B:M.findDataBlocksOn(gtirb::Addr(Address)))
            if(B.getSize()) { Ambiguous=true; break; }
        if(Ambiguous) continue;
        Candidates.push_back({Id,S,Code});
    }
    for(const auto &V:Candidates)
    {
        if(!M.removeSymbol(V.Symbol))
            throw std::runtime_error("native entry: detach exact code alias");
        V.Symbol->setReferent(V.Block);
        V.Symbol->setAtEnd(false);
        M.addSymbol(V.Symbol);
        Offsets->erase(V.Id);
    }
    return Candidates.size();
}
} // namespace

PeControlEntryRecoveryStats recoverPeNativeControlEntries(gtirb::Context &C,gtirb::Module &M)
{
    PeControlEntryRecoveryStats Stats;
    if(M.getFileFormat()!=gtirb::FileFormat::PE || M.getISA()!=gtirb::ISA::X64 || !M.getIR()) return Stats;
    // One native scan supplies both candidates and independent entry vetoes.
    std::map<VA,std::vector<PeNativeDirectControl>> Incoming;
    visitPeNativeDirectControls(M,[&](const auto &Use) { Incoming[Use.Target].push_back(Use); });
    std::set<VA> Work;
    for(const auto &[T,Uses]:Incoming) Work.insert(T);
    std::vector<Group> Groups;
    SymbolicExpressionIntervals PreservedFields(M);
    while(!Work.empty())
    {
        VA A=*Work.begin(); Work.erase(Work.begin());
        auto *BI=interval(M,A,1); if(!BI) continue;
        const VA Offset=A-static_cast<VA>(*BI->getAddress());
        const auto *Bytes=BI->rawBytes<uint8_t>()+Offset;
        VA Size=0,Target=0;
        if(Bytes[0]==0xcc) Size=1;
        else if(Bytes[0]==0xe8 && interval(M,A,5)==BI && A<=static_cast<VA>(INT64_MAX)-5)
        {
            int32_t Disp=0; std::memcpy(&Disp,Bytes+1,4);
            auto T=add(A+5,Disp); if(!T) continue;
            auto *TB=interval(M,*T,1);
            if(!TB || TB->rawBytes<uint8_t>()[*T-static_cast<VA>(*TB->getAddress())]!=0xcc) continue;
            Size=5; Target=*T;
        }
        else continue;
        if(canPreservePeRel32DataEncoding(M,PreservedFields,A,Size))
        {
            ++Stats.PreservedDataEncodings;
            continue;
        }
        auto O=owners(*BI,A,A+Size);
        if(O.size()==1 && O[0].Code && O[0].Begin==A && O[0].End>=A+Size) continue;
        if(O.empty()) continue;
        ++Stats.Candidates;
        const VA Begin=O.front().Begin,End=O.back().End;
        if(!tiles(O,Begin,End) || Begin>A || End<A+Size || End-Begin>65536
           || interval(M,Begin,End-Begin)!=BI) { ++Stats.RejectedGeometry; continue; }
        Groups.push_back({BI,Begin,End,{{A,A+Size,true,Size==5}}, {},std::move(O)});
        if(Size==5 && !Incoming.count(Target)) Work.insert(Target);
    }
    if(Groups.empty()) return Stats;
    std::sort(Groups.begin(),Groups.end(),[](const auto &A,const auto &B) { return std::tie(A.Begin,A.End)<std::tie(B.Begin,B.End); });
    std::vector<Group> Merged;
    for(auto &G:Groups)
        if(!Merged.empty() && G.BI==Merged.back().BI && G.Begin<Merged.back().End)
        {
            auto &P=Merged.back(); P.End=std::max(P.End,G.End);
            P.Entries.insert(P.Entries.end(),G.Entries.begin(),G.Entries.end());
            P.Owners=owners(*P.BI,P.Begin,P.End);
        }
        else Merged.push_back(std::move(G));
    Groups=std::move(Merged);
    csh D=0; if(cs_open(CS_ARCH_X86,CS_MODE_64,&D)!=CS_ERR_OK) throw std::runtime_error("native entry decoder");
    cs_insn *I=cs_malloc(D); if(!I) { cs_close(&D); throw std::bad_alloc(); }
    SymbolicExpressionIntervals Spans(M);
    std::set<VA> Relocations;
    if(auto *R=M.getAuxData<gtirb::schema::Relocations>()) for(const auto &V:*R) Relocations.insert(static_cast<VA>(std::get<0>(V)));
    auto *FunctionEntries=M.getAuxData<gtirb::schema::FunctionEntries>();
    std::set<gtirb::UUID> EntryIds;
    if(FunctionEntries) for(const auto &[F,Ids]:*FunctionEntries) EntryIds.insert(Ids.begin(),Ids.end());
    // A selected function entry is not independent evidence: it may have been
    // inferred at an immediate byte. Validated native unwind fragment entries
    // are independent and must not be swallowed by a recovered instruction.
    std::set<VA> AbiEntries;
    const auto Runtime=recoverPeRuntimeScopes(M);
    for(const auto &F:Runtime.Scopes) for(const auto &R:F.Fragments) AbiEntries.insert(R.first);
    if(auto *R=M.getAuxData<gtirb::schema::Relocations>()) for(const auto &V:*R)
    {
        if(std::get<1>(V).find("DIR64")==std::string::npos) continue;
        const VA A=static_cast<VA>(std::get<0>(V));
        for(const auto &BI:M.findByteIntervalsOn(gtirb::Addr(A))) if(BI.getAddress())
        {
            const VA Start=static_cast<VA>(*BI.getAddress());
            if(A<Start || A-Start>BI.getInitializedSize() || 8>BI.getInitializedSize()-(A-Start)) continue;
            uint64_t Target=0; std::memcpy(&Target,BI.rawBytes<uint8_t>()+A-Start,8);
            if(interval(M,Target,1)) AbiEntries.insert(Target);
        }
    }
    auto *Alignments=M.getAuxData<gtirb::schema::Alignment>();
    const auto *Encodings=M.getAuxData<gtirb::schema::Encodings>();
    const auto *Cfi=M.getAuxData<gtirb::schema::CfiDirectives>();
    const auto *FixedPadding=M.getAuxData<gtirb::schema::MasmFixedPadding>();
    const auto *FixedNops=M.getAuxData<gtirb::schema::MasmFixedNops>();
    auto &CFG=M.getIR()->getCFG();
    std::map<const gtirb::Symbol*,std::pair<size_t,size_t>> Bindings;
    for(size_t GI=0;GI<Groups.size();++GI)
    {
        auto &G=Groups[GI]; auto reject=[&](uint64_t &N) { G.Valid=false; ++N; };
        std::sort(G.Entries.begin(),G.Entries.end(),[](const auto &A,const auto &B) { return A.Begin<B.Begin; });
        G.Entries.erase(std::unique(G.Entries.begin(),G.Entries.end(),[](const auto &A,const auto &B) { return A.Begin==B.Begin; }),G.Entries.end());
        VA PC=G.Begin;
        for(const auto &E:G.Entries)
        {
            if(E.Begin<PC || !padding(*G.BI,PC,E.Begin,D,I)) { reject(Stats.RejectedGeometry); break; }
            if(PC<E.Begin) G.Pieces.push_back({PC,E.Begin,false,false});
            G.Pieces.push_back(E); PC=E.End;
        }
        if(!G.Valid) continue;
        if(!tiles(G.Owners,G.Begin,G.End) || !padding(*G.BI,PC,G.End,D,I)) { reject(Stats.RejectedGeometry); continue; }
        if(PC<G.End) G.Pieces.push_back({PC,G.End,false,false});
        const VA BIStart=static_cast<VA>(*G.BI->getAddress());
        auto R=Relocations.lower_bound(G.Begin>=7?G.Begin-7:0);
        if((R!=Relocations.end() && *R<G.End) || Spans.overlaps(*G.BI,G.Begin-BIStart,G.End-G.Begin))
        { reject(Stats.RejectedFields); continue; }
        std::set<gtirb::UUID> Ids;
        for(const auto &O:G.Owners) Ids.insert(O.node()->getUUID());
        for(auto It=Incoming.lower_bound(G.Begin);It!=Incoming.end() && It->first<G.End;++It)
            for(const auto &Use:It->second) if(!Ids.count(Use.Owner->getUUID()))
            {
                auto P=containing(G.Pieces,It->first);
                if(!P || !G.Pieces[*P].Code || G.Pieces[*P].Begin!=It->first) G.Valid=false;
            }
        for(auto A=AbiEntries.lower_bound(G.Begin);A!=AbiEntries.end() && *A<G.End;++A)
        {
            auto P=containing(G.Pieces,*A);
            if(!P || !G.Pieces[*P].Code || G.Pieces[*P].Begin!=*A) G.Valid=false;
        }
        // Existing external CFG evidence is never discarded based on padding.
        for(const auto &O:G.Owners) if(O.Code)
        {
            if(O.Code->getDecodeMode()!=gtirb::DecodeMode::Default) G.Valid=false;
            if(auto V=gtirb::getVertex(O.Code,CFG))
                for(auto [E,Last]=boost::in_edges(*V,CFG);E!=Last;++E)
                    if(!Ids.count(CFG[boost::source(*E,CFG)]->getUUID())) G.Valid=false;
            if(M.getEntryPoint()==O.Code) G.Valid=false;
            if(EntryIds.count(O.node()->getUUID()))
            {
                auto P=containing(G.Pieces,O.Begin);
                // Only an entry swallowed by this independently proved complete
                // instruction can be remapped. Never move one from padding.
                if(!P || !G.Pieces[*P].Code) G.Valid=false;
            }
        }
        if(!G.Valid) { ++Stats.RejectedEntries; continue; }
        for(const auto &O:G.Owners)
        {
            const auto Id=O.node()->getUUID();
            if(Encodings && Encodings->count(Id)) G.Valid=false;
            if((FixedPadding && FixedPadding->count(Id)) || (FixedNops && FixedNops->count(Id))) G.Valid=false;
            if(Cfi) for(auto At=Cfi->lower_bound(gtirb::Offset(Id,0));At!=Cfi->end() && At->first.ElementId==Id;++At) G.Valid=false;
            if(Alignments) if(auto A=Alignments->find(Id);A!=Alignments->end())
            {
                auto P=containing(G.Pieces,O.Begin);
                if(!P || (A->second>1 && G.Pieces[*P].Begin!=O.Begin)) G.Valid=false;
                else if(G.Pieces[*P].Begin==O.Begin) G.Alignments[O.Begin]=A->second;
            }
            for(auto &S:M.findSymbols(*O.node()))
            {
                if(!S.getAddress()) { G.Valid=false; continue; }
                const VA A=static_cast<VA>(*S.getAddress()); std::optional<size_t> P;
                if(S.getAtEnd()) { for(size_t N=0;N<G.Pieces.size();++N) if(G.Pieces[N].End==A) P=N; }
                else P=containing(G.Pieces,A);
                if(!P) { G.Valid=false; continue; }
                Bindings[&S]={GI,G.Bindings.size()}; G.Bindings.push_back({&S,A,S.getAtEnd(),*P});
            }
        }
        if(!G.Valid) ++Stats.RejectedSymbols;
    }
    cs_free(I,1); cs_close(&D);
    // Alias graphs need their own dependency plan. Never silently override one
    // of their participants with a new offset alias during this bounded repair.
    auto rejectAlias=[&](const gtirb::UUID &Id) {
        auto *S=gtirb::dyn_cast_or_null<gtirb::Symbol>(gtirb::Node::getByUUID(C,Id));
        if(auto B=Bindings.find(S);B!=Bindings.end())
            if(auto &G=Groups[B->second.first];G.Valid) { G.Valid=false; ++Stats.RejectedSymbols; }
    };
    if(auto *A=M.getAuxData<gtirb::schema::MasmPCRelativeAliases>())
        for(const auto &[S,T]:*A) { rejectAlias(S); rejectAlias(T); }
    if(auto *A=M.getAuxData<gtirb::schema::MasmAddressAliases>())
        for(const auto &[S,T]:*A) { rejectAlias(S); rejectAlias(T); }
    // One reverse-use scan, not symbols * all expressions. A use whose target
    // belongs to a different new piece is rewritten to that piece, with an
    // exact addend. Merely preserving the old numerical value is insufficient.
    for(auto &BI:M.byte_intervals()) for(const auto &E:BI.symbolic_expressions())
    {
        const auto &Expr=E.getSymbolicExpression();
        const auto *SC=std::get_if<gtirb::SymAddrConst>(&Expr);
        const auto *SA=std::get_if<gtirb::SymAddrAddr>(&Expr);
        const gtirb::Symbol *S=SC?SC->Sym:SA->Sym1;
        if(SA && Bindings.count(SA->Sym2)) Groups[Bindings.at(SA->Sym2).first].Valid=false;
        auto B=Bindings.find(S); if(B==Bindings.end()) continue;
        auto &G=Groups[B->second.first]; if(!G.Valid) continue;
        const auto &Binding=G.Bindings[B->second.second];
        if(SA && (SA->Scale!=1 || !SA->Sym2 || SA->Sym2->getName()!="__ImageBase"
                  || SA->Sym2->getModule()!=&M
                  || (!SA->Sym2->getReferent<gtirb::ProxyBlock>()
                      && SA->Sym2->getAddress()!=std::optional<gtirb::Addr>(M.getPreferredAddr()))))
        { G.Valid=false; ++Stats.RejectedSymbols; continue; }
        const int64_t Delta=SC?SC->Offset:SA->Offset;
        if(Binding.AtEnd)
        { if(Delta!=0) { G.Valid=false; ++Stats.RejectedSymbols; } continue; }
        auto Target=add(Binding.Address,Delta);
        auto P=Target?containing(G.Pieces,*Target):std::nullopt;
        if(!P) { G.Valid=false; ++Stats.RejectedSymbols; continue; }
        if(*P!=Binding.Piece) G.Rewrites.push_back({&BI,E.getOffset(),*Target,*P,Expr});
    }
    auto *Offsets=M.getAuxData<gtirb::schema::MasmPCRelativeOffsets>();
    auto owningGroup=[&](VA A)->std::optional<size_t> {
        auto G=std::upper_bound(Groups.begin(),Groups.end(),A,[](VA V,const auto &X) { return V<X.Begin; });
        if(G==Groups.begin()) return {};
        --G; return A<G->End?std::optional<size_t>(G-Groups.begin()):std::nullopt;
    };
    struct OffsetRewrite { size_t Group; gtirb::UUID Symbol; gtirb::Offset New; };
    std::vector<OffsetRewrite> AliasOffsets;
    if(Offsets) for(const auto &[Id,O]:*Offsets)
    {
        auto *BI=gtirb::dyn_cast_or_null<gtirb::ByteInterval>(gtirb::Node::getByUUID(C,O.ElementId));
        if(!BI || !BI->getAddress()) continue;
        VA Start=static_cast<VA>(*BI->getAddress());
        if(Start>UINT64_MAX-O.Displacement) continue;
        auto GI=owningGroup(Start+O.Displacement); if(!GI || !Groups[*GI].Valid) continue;
        auto &G=Groups[*GI];
        auto *S=gtirb::dyn_cast_or_null<gtirb::Symbol>(gtirb::Node::getByUUID(C,Id));
        auto P=S && S->getAddress()?containing(G.Pieces,static_cast<VA>(*S->getAddress())):std::nullopt;
        if(!P) { G.Valid=false; ++Stats.RejectedSymbols; continue; }
        // Existing integral aliases must also be emitted at an instruction
        // start, not left stranded inside the newly reconstructed immediate.
        if(G.Pieces[*P].Code)
            AliasOffsets.push_back({*GI,Id,gtirb::Offset(BI->getUUID(),G.Pieces[*P].Begin-Start)});
    }
    if(auto *Labels=M.getAuxData<gtirb::schema::MasmDataLabelOffsets>())
        for(const auto &[Id,Description]:*Labels)
        {
            const auto &[O,Width]=Description;
            auto *BI=gtirb::dyn_cast_or_null<gtirb::ByteInterval>(gtirb::Node::getByUUID(C,O.ElementId));
            if(!BI || !BI->getAddress()) continue;
            const VA Start=static_cast<VA>(*BI->getAddress());
            if(Start>UINT64_MAX-O.Displacement) continue;
            if(auto GI=owningGroup(Start+O.Displacement);GI && Groups[*GI].Valid)
            { Groups[*GI].Valid=false; ++Stats.RejectedSymbols; }
        }
    std::map<gtirb::UUID,std::set<gtirb::UUID>> Replacements;
    std::map<gtirb::UUID,gtirb::CodeBlock*> EntryReplacements;
    std::map<gtirb::UUID,gtirb::Offset> OldPositions;
    std::vector<std::pair<VA,VA>> CodeRanges;
    for(auto &G:Groups) if(G.Valid)
    {
        const VA BIStart=static_cast<VA>(*G.BI->getAddress());
        // Detach indexed symbols before changing referents/AtEnd.
        for(const auto &B:G.Bindings)
        {
            if(!M.removeSymbol(B.Symbol)) throw std::runtime_error("native entry: detach symbol");
            B.Symbol->setAtEnd(false); B.Symbol->setAddress(gtirb::Addr(B.Address));
            M.addSymbol(B.Symbol);
        }
        for(const auto &O:G.Owners)
        {
            OldPositions.emplace(O.node()->getUUID(),gtirb::Offset(G.BI->getUUID(),O.Begin-BIStart));
            if(Alignments) Alignments->erase(O.node()->getUUID());
            if((O.Code?G.BI->removeBlock(O.Code):G.BI->removeBlock(O.Data))!=gtirb::ChangeStatus::Accepted)
                throw std::runtime_error("native entry: detach owner");
            if(O.Code) gtirb::removeVertex(O.Code,CFG);
        }
        for(auto &P:G.Pieces)
        {
            if(P.Code)
            {
                P.Node=G.BI->addBlock<gtirb::CodeBlock>(C,P.Begin-BIStart,P.End-P.Begin);
                CodeRanges.emplace_back(P.Begin,P.End);
                if(P.Call) ++Stats.Calls; else ++Stats.Traps;
            }
            else P.Node=G.BI->addBlock<gtirb::DataBlock>(C,P.Begin-BIStart,P.End-P.Begin);
            if(Alignments) if(auto A=G.Alignments.find(P.Begin);A!=G.Alignments.end()) (*Alignments)[P.Node->getUUID()]=A->second;
        }
        for(const auto &O:G.Owners) if(O.Code)
        {
            auto &Ids=Replacements[O.Code->getUUID()];
            for(const auto &P:G.Pieces) if(P.Code && P.Begin<O.End && O.Begin<P.End) Ids.insert(P.Node->getUUID());
            if(EntryIds.count(O.Code->getUUID()))
                EntryReplacements.emplace(O.Code->getUUID(),gtirb::cast<gtirb::CodeBlock>(G.Pieces[*containing(G.Pieces,O.Begin)].Node));
        }
        for(const auto &B:G.Bindings)
        {
            auto &P=G.Pieces[B.Piece];
            if(!M.removeSymbol(B.Symbol)) throw std::runtime_error("native entry: rebind symbol");
            if(B.AtEnd || B.Address==P.Begin)
            {
                if(P.Code) B.Symbol->setReferent(gtirb::cast<gtirb::CodeBlock>(P.Node));
                else B.Symbol->setReferent(gtirb::cast<gtirb::DataBlock>(P.Node));
                B.Symbol->setAtEnd(B.AtEnd);
            }
            else
            {
                // The unchanged printer emits this exact interior identity as
                // $ + constant at the new owner's start, never inside an opcode.
                if(!Offsets) { M.addAuxData<gtirb::schema::MasmPCRelativeOffsets>({}); Offsets=M.getAuxData<gtirb::schema::MasmPCRelativeOffsets>(); }
                (*Offsets)[B.Symbol->getUUID()]=gtirb::Offset(G.BI->getUUID(),P.Begin-BIStart);
            }
            M.addSymbol(B.Symbol); ++Stats.ReboundSymbols;
        }
        for(const auto &R:G.Rewrites)
        {
            auto &P=G.Pieces[R.Piece]; auto *A=anchor(C,M,P);
            const int64_t Delta=static_cast<int64_t>(R.Target-P.Begin);
            if(auto *SC=std::get_if<gtirb::SymAddrConst>(&R.Expression))
                R.BI->addSymbolicExpression<gtirb::SymAddrConst>(R.Offset,Delta,A,SC->Attributes);
            else { const auto &SA=std::get<gtirb::SymAddrAddr>(R.Expression);
                R.BI->addSymbolicExpression<gtirb::SymAddrAddr>(R.Offset,SA.Scale,Delta,A,SA.Sym2,SA.Attributes); }
            ++Stats.ReanchoredExpressions;
        }
        ++Stats.Groups;
    }
    for(const auto &R:AliasOffsets) if(Groups[R.Group].Valid) (*Offsets)[R.Symbol]=R.New;
    if(FunctionEntries) for(auto &[F,Ids]:*FunctionEntries)
    {
        std::vector<gtirb::CodeBlock*> Added;
        for(auto It=Ids.begin();It!=Ids.end();)
            if(auto R=EntryReplacements.find(*It);R!=EntryReplacements.end())
            { Added.push_back(R->second); It=Ids.erase(It); ++Stats.RecoveredFunctionEntries; }
            else ++It;
        for(auto *B:Added) Ids.insert(B->getUUID());
        if(!Added.empty()) if(auto *Names=M.getAuxData<gtirb::schema::FunctionNames>())
        {
            auto N=Names->find(F);
            auto *S=N==Names->end()?nullptr:gtirb::dyn_cast_or_null<gtirb::Symbol>(gtirb::Node::getByUUID(C,N->second));
            if(!S || !S->getReferent<gtirb::CodeBlock>() || !Ids.count(S->getReferent<gtirb::CodeBlock>()->getUUID()))
            {
                auto *B=Added.front();
                Piece P{static_cast<VA>(*B->getAddress()),static_cast<VA>(*B->getAddress())+B->getSize(),true,false,B};
                (*Names)[F]=anchor(C,M,P)->getUUID();
            }
        }
    }
    // Offset-keyed metadata remains attached to the same physical byte even
    // when its old CodeBlock UUID is retired. BI-keyed entries need no change.
    auto rebaseOffsets=[&](auto *Map) {
        if(!Map) return;
        using T=std::decay_t<decltype(*Map)>;
        T Rebased;
        for(const auto &[O,V]:*Map)
        {
            auto P=OldPositions.find(O.ElementId);
            if(P==OldPositions.end()) Rebased.emplace(O,V);
            else
            {
                if(P->second.Displacement>UINT64_MAX-O.Displacement) throw std::runtime_error("native entry: invalid aux offset");
                Rebased.emplace(gtirb::Offset(P->second.ElementId,P->second.Displacement+O.Displacement),V);
            }
        }
        *Map=std::move(Rebased);
    };
    if(!OldPositions.empty())
    {
        rebaseOffsets(M.getAuxData<gtirb::schema::Comments>());
        rebaseOffsets(M.getAuxData<gtirb::schema::Padding>());
    }
    if(auto *Functions=M.getAuxData<gtirb::schema::FunctionBlocks>())
        for(auto &[F,Ids]:*Functions)
        {
            std::set<gtirb::UUID> Add;
            for(auto It=Ids.begin();It!=Ids.end();)
                if(auto R=Replacements.find(*It);R!=Replacements.end())
                { Add.insert(R->second.begin(),R->second.end()); It=Ids.erase(It); }
                else ++It;
            Ids.insert(Add.begin(),Add.end());
        }
    // Native instructions must no longer be hidden by old padding AuxData.
    // Keep every remaining padding byte; do not declare INT3 non-returning.
    if(auto *Pads=M.getAuxData<gtirb::schema::Padding>(); Pads && !CodeRanges.empty())
    {
        std::sort(CodeRanges.begin(),CodeRanges.end());
        std::map<gtirb::Offset,uint64_t> New;
        for(const auto &[O,N]:*Pads)
        {
            auto *BI=gtirb::dyn_cast_or_null<gtirb::ByteInterval>(gtirb::Node::getByUUID(C,O.ElementId));
            if(!BI || !BI->getAddress()) { New.emplace(O,N); continue; }
            const VA Start=static_cast<VA>(*BI->getAddress());
            if(Start>UINT64_MAX-O.Displacement || Start+O.Displacement>UINT64_MAX-N) { New.emplace(O,N); continue; }
            const VA Begin=Start+O.Displacement,End=Begin+N; VA At=Begin;
            auto R=std::lower_bound(CodeRanges.begin(),CodeRanges.end(),Begin,[](const auto &P,VA A) { return P.second<=A; });
            for(;R!=CodeRanges.end() && R->first<End;++R)
            {
                if(At<R->first) New.emplace(gtirb::Offset(O.ElementId,At-Start),R->first-At);
                At=std::max(At,std::min(End,R->second));
            }
            if(At<End) New.emplace(gtirb::Offset(O.ElementId,At-Start),End-At);
        }
        *Pads=std::move(New);
    }
    return Stats;
}

PeNativeCodeRecoveryStats repairPeNativeCode(gtirb::Context &C,gtirb::Module &M)
{
    PeNativeCodeRecoveryStats Result;
    Result.PromotedCodeAliases+=promoteExactCodeOffsetAliases(C,M);
    Result.Operands=repairPeX64CodeOperands(C,M);
    Result.Entries=recoverPeNativeControlEntries(C,M);
    Result.PromotedCodeAliases+=promoteExactCodeOffsetAliases(C,M);
    if(Result.Entries.Groups || Result.PromotedCodeAliases)
        Result.FinalOperands=repairPeX64CodeOperands(C,M);
    return Result;
}
}
