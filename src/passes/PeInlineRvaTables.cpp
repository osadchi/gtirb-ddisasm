#include "PeInlineRvaTables.h"
#include "BlockIntervalQuery.h"
#include "SymbolicExpressionIntervals.h"
#include "PeNativeControlTargets.h"
#include "../AuxDataSchema.h"

#include <capstone/capstone.h>
#include <algorithm>
#include <cstring>
#include <stdexcept>

namespace ddisasm
{
namespace
{
using VA = uint64_t;
using Range = std::pair<VA, VA>;

// Prefix maxima retain ambiguity, including nested ranges. No O(ranges*queries)
// scan, and no optimistic choice of an arbitrary owning RUNTIME_FUNCTION.
class Ranges
{
    std::vector<Range> Items;
    std::vector<VA> MaxEnd;
    std::set<VA> Ends;
public:
    explicit Ranges(std::vector<Range> Values) : Items(std::move(Values))
    {
        std::sort(Items.begin(), Items.end());
        Items.erase(std::unique(Items.begin(), Items.end()), Items.end());
        VA End = 0;
        for(auto R : Items)
        { End = std::max(End, R.second); MaxEnd.push_back(End); Ends.insert(R.second); }
    }
    std::optional<Range> owner(VA A) const
    {
        auto It = std::upper_bound(Items.begin(), Items.end(), A,
            [](VA V, Range R) { return V < R.first; });
        std::optional<Range> Found;
        while(It != Items.begin())
        {
            --It;
            if(MaxEnd[It - Items.begin()] <= A) break;
            if(It->first <= A && A < It->second)
            {
                if(Found) return {};
                Found = *It;
            }
        }
        return Found;
    }
    bool covers(VA Begin, VA End) const
    {
        if(Begin == End) return true;
        auto It = std::upper_bound(Items.begin(), Items.end(), Begin,
            [](VA V, Range R) { return V < R.first; });
        VA Through = Begin;
        if(It != Items.begin()) Through = std::max(Through, MaxEnd[It - Items.begin() - 1]);
        if(Through >= End) return true;
        for(; It != Items.end() && It->first <= Through; ++It)
        {
            Through = std::max(Through, It->second);
            if(Through >= End) return true;
        }
        return false;
    }
    bool endsAt(VA Address) const { return Ends.count(Address) != 0; }
};

gtirb::ByteInterval *source(gtirb::Module &M, VA A, VA Size)
{
    gtirb::ByteInterval *Found = nullptr;
    if(!Size || A > UINT64_MAX - Size) return nullptr;
    for(auto &BI : M.findByteIntervalsOn(gtirb::Addr(A)))
    {
        if(!BI.getAddress() || !BI.getSection()
           || !BI.getSection()->isFlagSet(gtirb::SectionFlag::Executable)) continue;
        const VA Begin = static_cast<VA>(*BI.getAddress());
        if(A < Begin || A - Begin > BI.getInitializedSize()
           || Size > BI.getInitializedSize() - (A - Begin)) continue;
        if(Found) return nullptr;
        Found = &BI;
    }
    return Found;
}

uint32_t dword(const gtirb::ByteInterval &BI, VA A)
{
    const auto *P = BI.rawBytes<const uint8_t>() + (A - static_cast<VA>(*BI.getAddress()));
    return uint32_t(P[0]) | (uint32_t(P[1]) << 8) | (uint32_t(P[2]) << 16) | (uint32_t(P[3]) << 24);
}

gtirb::CodeBlock *exactCode(gtirb::Module &M, VA A)
{
    gtirb::CodeBlock *Found = nullptr;
    for(auto &B : M.findCodeBlocksOn(gtirb::Addr(A)))
        if(B.getSize())
        {
            if(Found || !B.getAddress() || static_cast<VA>(*B.getAddress()) != A
               || B.getDecodeMode() != gtirb::DecodeMode::Default) return nullptr;
            Found = &B;
        }
    for(const auto &B : M.findDataBlocksOn(gtirb::Addr(A))) if(B.getSize()) return nullptr;
    return Found && source(M, A, Found->getSize()) == Found->getByteInterval() ? Found : nullptr;
}

bool fullLeafSuffix(gtirb::ByteInterval &BI, VA Begin, VA End)
{
    if(Begin >= End || !BI.getAddress()) return false;
    csh D = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_64, &D) != CS_ERR_OK) return false;
    cs_option(D, CS_OPT_DETAIL, CS_OPT_ON);
    cs_insn *I = cs_malloc(D);
    if(!I) { cs_close(&D); throw std::bad_alloc(); }
    const uint8_t *Bytes = BI.rawBytes<uint8_t>() + (Begin - static_cast<VA>(*BI.getAddress()));
    size_t Remaining = static_cast<size_t>(End - Begin);
    VA PC = Begin;
    bool Valid = false;
    while(Remaining && cs_disasm_iter(D, &Bytes, &Remaining, &PC, I))
    {
        if(cs_insn_group(D, I, CS_GRP_JUMP) || cs_insn_group(D, I, CS_GRP_CALL)
           || I->id == X86_INS_UD2 || I->id == X86_INS_INT3) break;
        if(cs_insn_group(D, I, CS_GRP_RET)) { Valid = Remaining == 0; break; }
    }
    cs_free(I, 1); cs_close(&D);
    return Valid;
}

struct Table
{
    PeInlineRvaConsumer Consumer;
    Range Scope;
    VA End;
    std::vector<PeInlineRvaField> Fields;
};

using NativeEntries=std::map<VA,std::set<gtirb::UUID>>;
using NativeFields=std::map<gtirb::UUID,std::vector<PeNativeDirectControl>>;
bool hasNativeIncoming(const NativeEntries &Entries, VA Begin, VA End,
                       const std::set<gtirb::UUID> &Owners)
{
    for(auto I=Entries.lower_bound(Begin); I!=Entries.end() && I->first<End; ++I)
        for(const auto &Source:I->second) if(!Owners.count(Source)) return true;
    return false;
}

// The rare repair changes a complete proven data record, not individual
// RVA-looking DWORDs. Reject executable incoming edges, bound symbols, partial
// source fields, and unproved prefix/suffix ownership before changing anything.
bool singleDataOwnership(gtirb::Context &C, gtirb::Module &M, VA Begin, VA End,
                   const Ranges &Runtime, const Ranges &ByteRows,
                   SymbolicExpressionIntervals &Spans, const NativeEntries &Entries,
                   PeInlineRvaTablesResult &Result)
{
    auto *BI = source(M, Begin, End - Begin);
    if(!BI) return false;
    std::vector<gtirb::CodeBlock *> Code;
    for(auto *B : findBlocksIntersectingRange<gtirb::CodeBlock>(*BI, gtirb::Addr(Begin), gtirb::Addr(End)))
        if(B->getSize()) Code.push_back(B);
    if(Code.empty())
    {
        if(hasNativeIncoming(Entries,Begin,End,{})) return false;
        // Every full field must have an existing unambiguous positive data owner.
        for(VA A = Begin; A < End; A += 4)
        {
            size_t Owners = 0;
            for(const auto &B : BI->findDataBlocksOn(gtirb::Addr(A)))
                if(B.getSize() && B.getAddress())
                {
                    VA Offset = A - static_cast<VA>(*B.getAddress());
                    if(Offset <= B.getSize() && 4 <= B.getSize() - Offset) ++Owners;
                }
            if(Owners != 1) return false;
        }
        return true;
    }
    if(Code.size() != 1 || !M.getIR()) return false;
    auto *B = Code.front();
    const VA OldBegin = static_cast<VA>(*B->getAddress()), OldEnd = OldBegin + B->getSize();
    if(hasNativeIncoming(Entries,OldBegin,End,{B->getUUID()})) return false;
    if(OldBegin > Begin || OldEnd < End || !ByteRows.covers(OldBegin, Begin)
       || !M.findSymbols(*B).empty() || M.getEntryPoint() == B
       || !source(M, OldBegin, OldEnd - OldBegin)) return false;
    for(auto *Other : findBlocksIntersectingRange<gtirb::CodeBlock>(*BI, gtirb::Addr(OldBegin), gtirb::Addr(OldEnd)))
        if(Other != B && Other->getSize()) return false;
    for(auto *Data : findBlocksIntersectingRange<gtirb::DataBlock>(*BI, gtirb::Addr(OldBegin), gtirb::Addr(OldEnd)))
        if(Data->getSize()) return false;
    auto &CFG = M.getIR()->getCFG();
    auto V = gtirb::getVertex(B, CFG);
    std::vector<std::pair<gtirb::CfgNode *, gtirb::EdgeLabel>> ReturnEdges;
    if(V && boost::in_degree(*V, CFG)) return false;
    if(V)
        for(auto [I, Last] = boost::out_edges(*V, CFG); I != Last; ++I)
        {
            if(!CFG[*I] || std::get<2>(*CFG[*I]) != gtirb::EdgeType::Return) return false;
            ReturnEdges.emplace_back(CFG[boost::target(*I, CFG)], CFG[*I]);
        }
    // A swallowed following leaf function may keep this positive CodeBlock's
    // UUID and return edge. Never leave an undecodable two-byte code fragment.
    if(End < OldEnd)
    {
        // A leaf need not have its own .pdata entry. The preceding runtime end
        // and complete table establish its start; its entire native suffix must
        // decode as a leaf ending in RET. No arbitrary interior split is allowed.
        if(!Runtime.endsAt(End) || !fullLeafSuffix(*BI, End, OldEnd)) return false;
    }
    const VA Offset = OldBegin - static_cast<VA>(*BI->getAddress());
    if(Spans.overlaps(*BI, Offset, End - OldBegin)) return false;

    if(auto *Functions = M.getAuxData<gtirb::schema::FunctionEntries>())
        for(const auto &[Function, Blocks] : *Functions)
            if(Blocks.count(B->getUUID())) return false;
    if(auto *Blocks = M.getAuxData<gtirb::schema::FunctionBlocks>())
        for(auto &[Function, Members] : *Blocks) Members.erase(B->getUUID());
    std::optional<uint64_t> Alignment;
    auto *Alignments = M.getAuxData<gtirb::schema::Alignment>();
    if(Alignments)
        if(auto A = Alignments->find(B->getUUID()); A != Alignments->end())
        { Alignment = A->second; Alignments->erase(A); }
    if(BI->removeBlock(B) != gtirb::ChangeStatus::Accepted)
        throw std::runtime_error("PE inline table: cannot detach proven data owner");
    if(End < OldEnd)
    {
        B->setSize(OldEnd - End);
        if(BI->addBlock(End - static_cast<VA>(*BI->getAddress()), B) != gtirb::ChangeStatus::Accepted)
            throw std::runtime_error("PE inline table: cannot preserve following leaf function");
        // Detaching a block also removes its incident CFG edges in GTIRB.
        for(const auto &[Target, Label] : ReturnEdges)
        {
            auto Edge = gtirb::addEdge(B, Target, CFG);
            CFG[*Edge] = Label;
        }
        ++Result.PreservedSuffixes;
    }
    else gtirb::removeVertex(B, CFG);
    auto *Data = BI->addBlock<gtirb::DataBlock>(C, Offset, End - OldBegin);
    if(Alignment) (*Alignments)[Data->getUUID()] = *Alignment;
    Result.RetypedBytes += End - OldBegin;
    return true;
}

// Repair a whole proven record even when bogus decoding partitioned its
// DWORDs among several Code/Data owners. Validation is completed before any
// mutation. Outgoing edges decoded from those data bytes are not independent
// evidence of executable ownership; incoming execution from outside is.
bool dataOwnership(gtirb::Context &C, gtirb::Module &M, VA Begin, VA End,
                   const Ranges &Runtime, const Ranges &ByteRows,
                   SymbolicExpressionIntervals &Spans, const NativeEntries &Native,
                   const NativeFields &ControlFields,
                   PeInlineRvaTablesResult &Result)
{
    if(singleDataOwnership(C,M,Begin,End,Runtime,ByteRows,Spans,Native,Result)) return true;
    auto *BI=source(M,Begin,End-Begin);
    if(!BI || !M.getIR()) return false;
    struct Owner { VA Begin,End; gtirb::CodeBlock *Code; gtirb::DataBlock *Data;
        gtirb::Node *node() const { return Code?static_cast<gtirb::Node*>(Code):Data; } };
    std::vector<Owner> Owners;
    for(auto *B:findBlocksIntersectingRange<gtirb::CodeBlock>(*BI,gtirb::Addr(Begin),gtirb::Addr(End)))
        if(B->getSize() && B->getAddress()) Owners.push_back(
            {static_cast<VA>(*B->getAddress()),static_cast<VA>(*B->getAddress())+B->getSize(),B,nullptr});
    for(auto *B:findBlocksIntersectingRange<gtirb::DataBlock>(*BI,gtirb::Addr(Begin),gtirb::Addr(End)))
        if(B->getSize() && B->getAddress()) Owners.push_back(
            {static_cast<VA>(*B->getAddress()),static_cast<VA>(*B->getAddress())+B->getSize(),nullptr,B});
    if(Owners.empty()) return false;
    std::sort(Owners.begin(),Owners.end(),[](const auto &A,const auto &B) {
        return std::tie(A.Begin,A.End)<std::tie(B.Begin,B.End);
    });
    const VA First=Owners.front().Begin, Last=Owners.back().End;
    if(First>Begin || Last<End || !source(M,First,Last-First)) return false;
    if(Owners.front().Code && !ByteRows.covers(First,Begin)) return false;
    if(Owners.back().Code && Last>End
       && (!Runtime.endsAt(End) || !fullLeafSuffix(*BI,End,Last))) return false;
    const VA Offset=First-static_cast<VA>(*BI->getAddress());
    // A bogus instruction decoded from a proven table can already have a
    // branch expression (PCREL can be implicit in the opcode). Plan removal
    // only for its exact native encoded field with the matching raw target;
    // unrelated expressions (including overlaps) still veto the entire repair.
    // Nothing is erased until all byte ownership and incoming-entry checks pass.
    std::set<VA> FalseFields;
    for(const auto &O:Owners) if(O.Code)
        if(auto F=ControlFields.find(O.Code->getUUID()); F!=ControlFields.end())
            for(const auto &Use:F->second)
            {
                if(Use.Instruction<First || Use.Next>End || Use.Field<Begin || Use.Field>=End
                   || Use.Width>End-Use.Field) continue;
                const VA At=Use.Field-static_cast<VA>(*BI->getAddress());
                const auto *E=BI->getSymbolicExpression(At);
                const auto *SC=E?std::get_if<gtirb::SymAddrConst>(E):nullptr;
                if(!SC || !SC->Sym || !SC->Sym->getAddress()
                   || (!SC->Attributes.empty()
                       && SC->Attributes!=gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL})) continue;
                const VA Value=static_cast<VA>(*SC->Sym->getAddress());
                if(Value>static_cast<VA>(INT64_MAX) || Use.Target>static_cast<VA>(INT64_MAX)) continue;
                const int64_t Delta=static_cast<int64_t>(Use.Target)-static_cast<int64_t>(Value);
                if(Delta==SC->Offset) FalseFields.insert(At);
            }
    if(Spans.overlaps(*BI,Offset,End-First,false,
        [](VA) { return std::optional<VA>{}; },
        [&](VA At) { return FalseFields.count(At)!=0; })) return false;
    auto &CFG=M.getIR()->getCFG();
    std::set<gtirb::UUID> Ids;
    VA Cursor=First;
    for(const auto &O:Owners)
    {
        if(O.Begin!=Cursor || O.End<=O.Begin) return false;
        Cursor=O.End; Ids.insert(O.node()->getUUID());
        // Bound symbols need an explicit relocation-preserving rebind plan.
        // This path deliberately does not discard them to force a match.
        if(O.Code && (!M.findSymbols(*O.Code).empty() || M.getEntryPoint()==O.Code)) return false;
        if(O.Data && !M.findSymbols(*O.Data).empty()) return false;
    }
    if(hasNativeIncoming(Native,First,End,Ids)) return false;
    for(auto *B:findBlocksIntersectingRange<gtirb::CodeBlock>(*BI,gtirb::Addr(First),gtirb::Addr(Last)))
        if(B->getSize() && !Ids.count(B->getUUID())) return false;
    for(auto *B:findBlocksIntersectingRange<gtirb::DataBlock>(*BI,gtirb::Addr(First),gtirb::Addr(Last)))
        if(B->getSize() && !Ids.count(B->getUUID())) return false;
    if(auto *Entries=M.getAuxData<gtirb::schema::FunctionEntries>())
        for(const auto &[F,Blocks]:*Entries) for(const auto &Id:Blocks) if(Ids.count(Id)) return false;
    auto *Alignments=M.getAuxData<gtirb::schema::Alignment>();
    const auto *Encodings=M.getAuxData<gtirb::schema::Encodings>();
    std::optional<uint64_t> Alignment;
    std::vector<std::pair<gtirb::CfgNode*,gtirb::EdgeLabel>> SuffixReturns;
    for(const auto &O:Owners)
    {
        const auto Id=O.node()->getUUID();
        if(Encodings && Encodings->count(Id)) return false;
        if(Alignments) if(auto A=Alignments->find(Id); A!=Alignments->end())
        {
            if(O.Begin!=First && A->second>1) return false;
            if(O.Begin==First) Alignment=A->second;
        }
        if(!O.Code) continue;
        if(auto V=gtirb::getVertex(O.Code,CFG))
        {
            for(auto [I,E]=boost::in_edges(*V,CFG); I!=E; ++I)
                if(!Ids.count(CFG[boost::source(*I,CFG)]->getUUID())) return false;
            if(O.End>End) for(auto [I,E]=boost::out_edges(*V,CFG); I!=E; ++I)
            {
                if(!CFG[*I] || std::get<2>(*CFG[*I])!=gtirb::EdgeType::Return) return false;
                SuffixReturns.emplace_back(CFG[boost::target(*I,CFG)],CFG[*I]);
            }
        }
    }
    // Commit: retain a fully decoded following leaf (including its UUID and
    // return edges), or the existing data suffix. No positive block becomes 0.
    for(VA At:FalseFields)
    {
        BI->removeSymbolicExpression(At);
        if(auto *Sizes=M.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            Sizes->erase(gtirb::Offset(BI->getUUID(),At));
        Spans.erased(*BI,At);
        ++Result.RemovedFalseCodeExpressions;
    }
    for(const auto &O:Owners)
    {
        if(Alignments) Alignments->erase(O.node()->getUUID());
        if(auto *Functions=M.getAuxData<gtirb::schema::FunctionBlocks>(); O.Code && Functions)
            for(auto &[F,Members]:*Functions) Members.erase(O.Code->getUUID());
        const auto Removed=O.Code?BI->removeBlock(O.Code):BI->removeBlock(O.Data);
        if(Removed!=gtirb::ChangeStatus::Accepted) throw std::runtime_error("PE table: cannot detach validated owner");
        if(O.End>End)
        {
            gtirb::ChangeStatus Added;
            if(O.Code) { O.Code->setSize(O.End-End); Added=BI->addBlock(End-static_cast<VA>(*BI->getAddress()),O.Code); }
            else { O.Data->setSize(O.End-End); Added=BI->addBlock(End-static_cast<VA>(*BI->getAddress()),O.Data); }
            if(Added!=gtirb::ChangeStatus::Accepted) throw std::runtime_error("PE table: cannot preserve suffix");
            if(O.Code) for(const auto &[T,L]:SuffixReturns) { auto E=gtirb::addEdge(O.Code,T,CFG); CFG[*E]=L; }
            if(O.Code) ++Result.PreservedSuffixes;
        }
        else if(O.Code) gtirb::removeVertex(O.Code,CFG);
    }
    auto *Data=BI->addBlock<gtirb::DataBlock>(C,Offset,End-First);
    if(Alignment) (*Alignments)[Data->getUUID()]=*Alignment;
    Result.RetypedBytes+=End-First;
    return true;
}
} // namespace

PeInlineRvaTablesResult recoverPeInlineRvaTables(
    gtirb::Context &Context, gtirb::Module &Module, const std::vector<Range> &RuntimeRanges,
    const std::set<VA> &DeclaredOffsetDwords, const std::vector<Range> &DeclaredByteRanges,
    const std::vector<PeRuntimeScope> *ValidatedScopes)
{
    PeInlineRvaTablesResult Result;
    if(DeclaredOffsetDwords.empty()) return Result;
    auto Consumers = findPeInlineRvaConsumers(Module);
    const Ranges Runtime(RuntimeRanges), ByteRows(DeclaredByteRanges);
    std::vector<PeRuntimeScope> LegacyScopes;
    if(!ValidatedScopes)
    {
        auto Ranges=RuntimeRanges;
        std::sort(Ranges.begin(),Ranges.end());
        Ranges.erase(std::unique(Ranges.begin(),Ranges.end()),Ranges.end());
        for(auto R:Ranges) if(R.first<R.second) LegacyScopes.push_back({R.first,{R}});
    }
    const auto &Scopes=ValidatedScopes?*ValidatedScopes:LegacyScopes;
    const PeRuntimeScopeIndex ScopeIndex(Scopes);
    std::vector<VA> Queries;
    for(const auto &C : Consumers)
        if(DeclaredOffsetDwords.count(C.LogicalBase))
        { Queries.push_back(C.Load); Queries.push_back(C.Add); }
    Result.Flow = analyzePeImageBaseFlowScopes(Module, Scopes, Queries);
    auto baseIsImage = [&](const PeInlineRvaConsumer &C) {
        auto L = Result.Flow.Before.find(C.Load), A = Result.Flow.Before.find(C.Add);
        return L != Result.Flow.Before.end() && A != Result.Flow.Before.end()
            && L->second.value(C.BaseRegister) == 0 && A->second.value(C.BaseRegister) == 0;
    };
    std::set<VA> Relocations;
    if(auto *Rs = Module.getAuxData<gtirb::schema::Relocations>())
        for(const auto &R : *Rs) Relocations.insert(static_cast<VA>(std::get<0>(R)));
    auto relocated = [&](VA A, VA Size) {
        // Any overlapping PE pointer slot vetoes an image-relative DWORD.
        auto It = Relocations.lower_bound(A >= 7 ? A - 7 : 0);
        return It != Relocations.end() && *It < A + Size;
    };
    std::map<size_t, std::set<VA>> Bases;
    for(const auto &C : Consumers)
        if(auto R = ScopeIndex.owner(C.Load); R && C.Jump < C.LogicalBase
           && ScopeIndex.owner(C.LogicalBase)==R)
            Bases[*R].insert(C.LogicalBase);
    std::vector<Table> Tables;
    for(const auto &C : Consumers)
    {
        if(!DeclaredOffsetDwords.count(C.LogicalBase)) continue;
        ++Result.Candidates;
        if(!baseIsImage(C)) continue;
        ++Result.ProvenBases;
        auto Family = ScopeIndex.owner(C.Load);
        auto R = Runtime.owner(C.LogicalBase);
        if(!Family || !R || C.Jump >= C.LogicalBase || ScopeIndex.owner(C.Add)!=Family
           || ScopeIndex.owner(C.Jump)!=Family || ScopeIndex.owner(C.LogicalBase)!=Family)
        { ++Result.RejectedBounds; continue; }
        VA End = R->second;
        if(auto Next = Bases[*Family].upper_bound(C.LogicalBase); Next != Bases[*Family].end())
            End=std::min(End,*Next);
        if(End - C.LogicalBase < 8 || (End - C.LogicalBase) % 4 || End - C.LogicalBase > 65536)
        { ++Result.RejectedBounds; continue; }
        auto *BI = source(Module, C.LogicalBase, End - C.LogicalBase);
        auto *Operand = source(Module, C.Field, 4);
        const VA Image = static_cast<VA>(Module.getPreferredAddr());
        if(!BI || !Operand || relocated(C.LogicalBase, End - C.LogicalBase) || relocated(C.Field, 4)
           || C.LogicalBase < Image || C.LogicalBase - Image != dword(*Operand, C.Field))
        { ++Result.RejectedBounds; continue; }
        Table T{C, *R, End, {}};
        for(VA A = C.LogicalBase; A < End; A += 4)
        {
            if(!DeclaredOffsetDwords.count(A)) break;
            const VA Target = Image + dword(*BI, A);
            if(!Scopes[*Family].contains(Target) || (C.LogicalBase<=Target && Target<End)
               || !exactCode(Module, Target)) break;
            T.Fields.push_back({A, Target, false});
        }
        if(T.Fields.size() != (End - C.LogicalBase) / 4)
        { ++Result.RejectedTargets; continue; }
        Tables.push_back(std::move(T));
    }
    std::sort(Tables.begin(), Tables.end(), [](const Table &A, const Table &B) {
        return std::tie(A.Consumer.LogicalBase, A.End, A.Consumer.Jump)
            < std::tie(B.Consumer.LogicalBase, B.End, B.Consumer.Jump);
    });
    // One native scan for all proposed repairs, not a whole-module scan per
    // table. Retain only entries into the possibly retyped owners/prefixes.
    std::vector<Range> ProposedData;
    for(const auto &T:Tables)
    {
        VA Begin=T.Consumer.LogicalBase;
        for(const auto &B:Module.findCodeBlocksOn(gtirb::Addr(Begin)))
            if(B.getSize() && B.getAddress()) Begin=std::min(Begin,static_cast<VA>(*B.getAddress()));
        ProposedData.emplace_back(Begin,T.End);
    }
    const Ranges IncomingFilter(std::move(ProposedData));
    NativeEntries Native;
    NativeFields ControlFields;
    if(!Tables.empty()) visitPeNativeDirectControls(Module,[&](const auto &Use) {
        if(Use.Target!=UINT64_MAX && IncomingFilter.covers(Use.Target,Use.Target+1))
            Native[Use.Target].insert(Use.Owner->getUUID());
        if(IncomingFilter.covers(Use.Instruction,Use.Next))
            ControlFields[Use.Owner->getUUID()].push_back(Use);
    });
    SymbolicExpressionIntervals Spans(Module);
    std::vector<PeInlineRvaConsumer> Accepted;
    for(size_t First = 0; First < Tables.size();)
    {
        size_t Last = First + 1;
        VA Begin = Tables[First].Consumer.LogicalBase, End = Tables[First].End;
        while(Last < Tables.size() && Tables[Last].Consumer.LogicalBase <= End)
        {
            // Adjacent consumers do not require rewriting already-correct data
            // owners. Join adjacent tables only when a false CodeBlock crosses
            // their boundary; overlapping consumers still form one repair.
            if(Tables[Last].Consumer.LogicalBase==End)
            {
                bool CrossingCode=false;
                for(const auto &B:Module.findCodeBlocksOn(gtirb::Addr(End)))
                    if(B.getSize() && B.getAddress() && static_cast<VA>(*B.getAddress())<End)
                        CrossingCode=true;
                if(!CrossingCode) break;
            }
            End = std::max(End, Tables[Last].End);
            ++Last;
        }
        if(!dataOwnership(Context, Module, Begin, End, Runtime, ByteRows, Spans, Native, ControlFields, Result))
        { Result.RejectedGeometry += Last - First; First = Last; continue; }
        for(size_t I = First; I < Last; ++I)
        {
            auto &T = Tables[I];
            Result.Fields.push_back({T.Consumer.Field, T.Consumer.LogicalBase, true});
            Result.Fields.insert(Result.Fields.end(), T.Fields.begin(), T.Fields.end());
            Accepted.push_back(T.Consumer);
            ++Result.Tables;
            Result.Entries += T.Fields.size();
        }
        First = Last;
    }
    if(Result.RetypedBytes)
    {
        Result.Flow = analyzePeImageBaseFlowScopes(Module, Scopes, Queries);
        for(const auto &C : Accepted)
            if(!baseIsImage(C))
                throw std::runtime_error("PE inline table: native base proof changed after data recovery");
    }
    return Result;
}
} // namespace ddisasm
