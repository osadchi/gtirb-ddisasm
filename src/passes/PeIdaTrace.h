// This file is licensed under the GNU Affero General Public License,
// version 3 or later. See LICENSE.txt for license terms.
#ifndef DDISASM_PE_IDA_TRACE_H
#define DDISASM_PE_IDA_TRACE_H

#include "../AuxDataSchema.h"
#include "BlockIntervalQuery.h"
#include <gtirb/gtirb.hpp>
#include <boost/uuid/uuid_io.hpp>
#include <algorithm>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace ddisasm
{
// Optional write-only diagnostics. This object neither changes IR nor reads
// reference data. Range queries use GTIRB's indices; there is no module-wide
// scan for each event. Only actually transformed ranges are retained for the
// final snapshot, not the millions of listing instructions.
class PeIdaTrace
{
    std::ofstream File;
    std::ostream *Out = nullptr;
    std::vector<std::pair<uint64_t, uint64_t>> ChangedRanges;
    uint64_t Rows = 0;

    void header()
    {
        *Out << "record\tstage\trule\tstate\trange_va\trange_size\tva\tsize\tkind\tdetail\n";
    }

    void row(const char *Record, const std::string &Stage,
             const std::string &Rule, const char *State, uint64_t Begin,
             uint64_t Size, uint64_t Address, uint64_t Width,
             const char *Kind, const std::string &Detail)
    {
        *Out << Record << '\t' << Stage << '\t' << Rule << '\t' << State
             << "\t0x" << std::hex << Begin << '\t' << std::dec << Size
             << "\t0x" << std::hex << Address << '\t' << std::dec << Width
             << '\t' << Kind << '\t' << Detail << '\n';
        ++Rows;
    }

    static void symbol(std::ostream &S, const gtirb::Symbol *Sym)
    {
        if(!Sym) { S << "null"; return; }
        S << Sym->getUUID() << ":va=";
        if(auto A = Sym->getAddress()) S << "0x" << std::hex << uint64_t(*A);
        else S << "none";
        S << ":at_end=" << Sym->getAtEnd();
        if(auto *B = Sym->getReferent<gtirb::CodeBlock>())
            S << ":code=" << B->getUUID();
        else if(auto *B = Sym->getReferent<gtirb::DataBlock>())
            S << ":data=" << B->getUUID();
        else S << ":no_block";
        S << std::dec;
    }

public:
    PeIdaTrace()
    {
        const char *Path = std::getenv("DDISASM_IDA_TRACE");
        if(!Path || !*Path) return;
        File.open(Path, std::ios::out | std::ios::trunc);
        if(!File) throw std::runtime_error("Cannot open DDISASM_IDA_TRACE output");
        Out = &File;
        header();
    }

    explicit PeIdaTrace(std::ostream &Stream) : Out(&Stream) { header(); }
    bool enabled() const { return Out != nullptr; }

    void range(gtirb::Module &M, const std::string &Stage,
               const std::string &Rule, const char *State,
               uint64_t Begin, uint64_t Size, bool Snapshot = true)
    {
        if(!Out || M.getFileFormat() != gtirb::FileFormat::PE
           || M.getISA() != gtirb::ISA::X64) return;
        row("event", Stage, Rule, State, Begin, Size, Begin, Size, "range", "");
        if(std::string_view(State) == "before" && Size)
            ChangedRanges.emplace_back(Begin, Size);
        if(!Snapshot || !Size || Size > UINT64_MAX - Begin) return;
        const uint64_t End = Begin + Size;
        const auto *Sizes = M.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        for(auto &BI : M.findByteIntervalsOn(gtirb::Addr(Begin)))
        {
            if(!BI.getAddress()) continue;
            const uint64_t Base = uint64_t(*BI.getAddress());
            for(auto *B : findBlocksIntersectingRange<gtirb::CodeBlock>(
                    BI, gtirb::Addr(Begin), gtirb::Addr(End)))
            {
                std::ostringstream D;
                D << B->getUUID() << ":decode=" << unsigned(B->getDecodeMode());
                row("owner", Stage, Rule, State, Begin, Size,
                    uint64_t(*B->getAddress()), B->getSize(), "code", D.str());
            }
            for(auto *B : findBlocksIntersectingRange<gtirb::DataBlock>(
                    BI, gtirb::Addr(Begin), gtirb::Addr(End)))
            {
                std::ostringstream D;
                D << B->getUUID();
                row("owner", Stage, Rule, State, Begin, Size,
                    uint64_t(*B->getAddress()), B->getSize(), "data", D.str());
            }
            const uint64_t Low = Begin - Base;
            const uint64_t High = std::min(End - Base, BI.getSize());
            for(auto E : BI.findSymbolicExpressionsAtOffset(Low, High))
            {
                const auto &Expr = E.getSymbolicExpression();
                std::ostringstream D;
                const char *Kind = "unknown";
                if(const auto *V = std::get_if<gtirb::SymAddrConst>(&Expr))
                {
                    Kind = "SymAddrConst";
                    symbol(D, V->Sym);
                    D << ":addend=" << V->Offset << ":attrs=";
                    for(auto A : V->Attributes) D << unsigned(A) << ',';
                }
                else if(const auto *V = std::get_if<gtirb::SymAddrAddr>(&Expr))
                {
                    Kind = "SymAddrAddr";
                    symbol(D, V->Sym1); D << " - "; symbol(D, V->Sym2);
                    D << ":scale=" << V->Scale << ":addend=" << V->Offset << ":attrs=";
                    for(auto A : V->Attributes) D << unsigned(A) << ',';
                }
                uint64_t Width = 0;
                if(Sizes)
                    if(auto I = Sizes->find(gtirb::Offset(BI.getUUID(), E.getOffset()));
                       I != Sizes->end()) Width = I->second;
                // Width is the reported aux width (zero = unavailable), not
                // an assertion about the native displacement encoding.
                row("field", Stage, Rule, State, Begin, Size,
                    Base + E.getOffset(), Width, Kind, D.str());
            }
        }
    }

    void finish(gtirb::Module &M)
    {
        if(!Out) return;
        std::sort(ChangedRanges.begin(), ChangedRanges.end());
        ChangedRanges.erase(std::unique(ChangedRanges.begin(), ChangedRanges.end()),
                            ChangedRanges.end());
        for(auto [Begin, Size] : ChangedRanges)
            range(M, "final", "changed-range", "final", Begin, Size);
        Out->flush();
        if(!*Out) throw std::runtime_error("DDISASM_IDA_TRACE write failed");
        std::cerr << "IDA geometry trace: rows=" << Rows
                  << ", transformed ranges=" << ChangedRanges.size() << '\n';
        ChangedRanges.clear();
    }
};

inline PeIdaTrace &peIdaTrace()
{
    static PeIdaTrace Trace;
    return Trace;
}
}
#endif
