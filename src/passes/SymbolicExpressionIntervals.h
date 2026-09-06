#pragma once

#include "../AuxDataSchema.h"
#include <capstone/capstone.h>
#include <algorithm>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace ddisasm
{
// Read an interval once; queries are O(log N + overlapping candidates), not
// one scan of all symbolic expressions for every recovered field. Keep a
// conservative prefix maximum so stale narrow AuxData cannot hide a native
// disp32. Unknown widths are conflicts, never evidence of an empty slot.
class SymbolicExpressionIntervals
{
    struct Span { uint64_t Begin, Width, MaxEnd; };
    struct Index
    {
        std::vector<Span> Original;
        std::map<uint64_t, uint64_t> Added;
        std::set<uint64_t> Erased;
    };
    gtirb::Module &Module;
    std::unordered_map<const gtirb::ByteInterval *, Index> Intervals;
    struct NativeFields
    {
        bool Complete = false;
        std::map<uint64_t, uint64_t> Widths;
    };
    std::unordered_map<const gtirb::CodeBlock *, NativeFields> CodeFields;
    csh Decoder = 0;

    std::optional<uint64_t> nativeWidth(const gtirb::ByteInterval &BI, uint64_t Offset)
    {
        if(!BI.getAddress() || (Module.getISA() != gtirb::ISA::X64
                               && Module.getISA() != gtirb::ISA::IA32)) return {};
        const gtirb::CodeBlock *Owner = nullptr;
        for(const auto &B : BI.findCodeBlocksOn(*BI.getAddress() + Offset))
            if(B.getSize())
            {
                if(Owner) return uint64_t{0};
                Owner = &B;
            }
        if(!Owner) return {};
        auto [It, New] = CodeFields.try_emplace(Owner);
        auto &Fields = It->second;
        if(New && Owner->getDecodeMode() == gtirb::DecodeMode::Default
           && Owner->getOffset() <= BI.getInitializedSize()
           && Owner->getSize() <= BI.getInitializedSize() - Owner->getOffset())
        {
            if(!Decoder && cs_open(CS_ARCH_X86,
                Module.getISA() == gtirb::ISA::X64 ? CS_MODE_64 : CS_MODE_32, &Decoder) != CS_ERR_OK)
                throw std::runtime_error("symbolic-field decoder initialization failed");
            cs_option(Decoder, CS_OPT_DETAIL, CS_OPT_ON);
            cs_insn *Insn = cs_malloc(Decoder);
            if(!Insn) throw std::bad_alloc();
            const uint8_t *Bytes = BI.rawBytes<uint8_t>() + Owner->getOffset();
            size_t Remaining = Owner->getSize();
            uint64_t Address = static_cast<uint64_t>(*Owner->getAddress());
            while(Remaining && cs_disasm_iter(Decoder, &Bytes, &Remaining, &Address, Insn))
            {
                const auto &X = Insn->detail->x86;
                const uint64_t Begin = Insn->address - static_cast<uint64_t>(*BI.getAddress());
                if(X.encoding.imm_size && X.encoding.imm_offset)
                    Fields.Widths.emplace(Begin + X.encoding.imm_offset, X.encoding.imm_size);
                unsigned Width = X.encoding.disp_size;
                if(X.encoding.disp_offset && X.encoding.modrm_offset
                   && X.encoding.modrm_offset < Insn->size && (X.addr_size == 4 || X.addr_size == 8))
                {
                    const unsigned ModRM = Insn->bytes[X.encoding.modrm_offset];
                    const unsigned Mod = ModRM >> 6, RM = ModRM & 7;
                    if(Mod == 2 || (Mod == 0 && RM == 5)) Width = 4;
                    else if(Mod == 1) Width = 1;
                    else if(Mod == 0 && RM == 4 && X.encoding.modrm_offset + 1 < Insn->size
                            && (Insn->bytes[X.encoding.modrm_offset + 1] & 7) == 5) Width = 4;
                }
                if(Width && X.encoding.disp_offset)
                    Fields.Widths.emplace(Begin + X.encoding.disp_offset, Width);
            }
            Fields.Complete = Remaining == 0;
            cs_free(Insn, 1);
        }
        if(!Fields.Complete) return uint64_t{0};
        const auto F = Fields.Widths.find(Offset);
        return F == Fields.Widths.end() ? std::nullopt : std::optional<uint64_t>(F->second);
    }

    static uint64_t end(uint64_t Begin, uint64_t Width)
    {
        return Width > UINT64_MAX - Begin ? UINT64_MAX : Begin + Width;
    }

    Index &index(const gtirb::ByteInterval &BI)
    {
        auto [It, Inserted] = Intervals.try_emplace(&BI);
        auto &Result = It->second;
        if(!Inserted) return Result;
        const auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        uint64_t MaxEnd = 0;
        for(const auto &E : BI.symbolic_expressions())
        {
            const uint64_t Offset = E.getOffset();
            uint64_t Width = 0;
            if(Sizes)
                if(auto I = Sizes->find(gtirb::Offset(BI.getUUID(), Offset)); I != Sizes->end())
                    Width = I->second;
            if(!Width && BI.getAddress())
                for(const auto &B : BI.findDataBlocksAt(*BI.getAddress() + Offset))
                    if(B.getSize() == 1 || B.getSize() == 2 || B.getSize() == 4 || B.getSize() == 8)
                        Width = (std::max)(Width, B.getSize());
            // A native instruction field may be wider than its stale aux size.
            const uint64_t PossibleEnd = Width ? end(Offset, (std::max)(Width, uint64_t{8}))
                                               : UINT64_MAX;
            MaxEnd = (std::max)(MaxEnd, PossibleEnd);
            Result.Original.push_back({Offset, Width, MaxEnd});
        }
        return Result;
    }

public:
    explicit SymbolicExpressionIntervals(gtirb::Module &M) : Module(M) {}
    ~SymbolicExpressionIntervals() { if(Decoder) cs_close(&Decoder); }
    SymbolicExpressionIntervals(const SymbolicExpressionIntervals &) = delete;
    SymbolicExpressionIntervals &operator=(const SymbolicExpressionIntervals &) = delete;

    template<class NativeWidth, class Ignore>
    bool overlaps(const gtirb::ByteInterval &BI, uint64_t Offset, uint64_t Width,
                  bool AllowExact, NativeWidth ResolveNativeWidth, Ignore IgnoreOriginal)
    {
        if(!Width || Width > UINT64_MAX - Offset) return true;
        const uint64_t End = Offset + Width;
        auto &I = index(BI);
        auto It = std::lower_bound(I.Original.begin(), I.Original.end(), End,
                                  [](const Span &S, uint64_t V) { return S.Begin < V; });
        while(It != I.Original.begin())
        {
            --It;
            if(It->MaxEnd <= Offset) break;
            if(I.Erased.count(It->Begin) || IgnoreOriginal(It->Begin)) continue;
            if(I.Added.count(It->Begin)) continue; // Width replaced by this pass.
            if(AllowExact && It->Begin == Offset) continue;
            auto Native = ResolveNativeWidth(It->Begin);
            if(!Native) Native = nativeWidth(BI, It->Begin);
            const uint64_t ExistingWidth = Native ? *Native : It->Width;
            if(!ExistingWidth || end(It->Begin, ExistingWidth) > Offset) return true;
        }
        // Added intervals are disjoint because every insertion passed this
        // check; only the last one starting before End can overlap.
        auto Added = I.Added.lower_bound(End);
        while(Added != I.Added.begin())
        {
            --Added;
            if(AllowExact && Added->first == Offset) continue;
            return end(Added->first, Added->second) > Offset;
        }
        return false;
    }

    template<class NativeWidth>
    bool overlaps(const gtirb::ByteInterval &BI, uint64_t Offset, uint64_t Width,
                  bool AllowExact, NativeWidth ResolveNativeWidth)
    {
        return overlaps(BI,Offset,Width,AllowExact,ResolveNativeWidth,
                        [](uint64_t) { return false; });
    }

    bool overlaps(const gtirb::ByteInterval &BI, uint64_t Offset, uint64_t Width,
                  bool AllowExact = false)
    {
        return overlaps(BI, Offset, Width, AllowExact,
                        [](uint64_t) { return std::optional<uint64_t>{}; });
    }

    void inserted(const gtirb::ByteInterval &BI, uint64_t Offset, uint64_t Width)
    {
        auto &I=index(BI);
        I.Erased.erase(Offset);
        I.Added.insert_or_assign(Offset, Width);
    }

    void erased(const gtirb::ByteInterval &BI, uint64_t Offset)
    {
        auto &I=index(BI);
        I.Added.erase(Offset);
        I.Erased.insert(Offset);
    }
};
}
