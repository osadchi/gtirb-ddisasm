#pragma once

#include <algorithm>
#include <cstdint>
#include <iterator>
#include <optional>
#include <utility>
#include <vector>

namespace ddisasm
{
using PeAddressRange = std::pair<uint64_t, uint64_t>;

// A CHAININFO family is a set of validated fragments, never its convex hull.
struct PeRuntimeScope
{
    uint64_t Entry{0};
    std::vector<PeAddressRange> Fragments;
    bool contains(uint64_t Address) const
    {
        auto I = std::upper_bound(Fragments.begin(), Fragments.end(), Address,
            [](uint64_t A, PeAddressRange R) { return A < R.first; });
        return I != Fragments.begin() && Address < std::prev(I)->second;
    }
    bool covers(uint64_t Begin, uint64_t End) const
    {
        if(Begin >= End) return false;
        auto I=std::upper_bound(Fragments.begin(),Fragments.end(),Begin,
            [](uint64_t A,PeAddressRange R) { return A<R.first; });
        if(I==Fragments.begin()) return false;
        --I;
        if(I->second<=Begin) return false;
        uint64_t Through=I->second;
        while(Through<End && ++I!=Fragments.end() && I->first==Through) Through=I->second;
        return Through>=End;
    }
};

// Keep overlaps ambiguous even when a nested fragment ends before its owner.
class PeRuntimeScopeIndex
{
    struct Item { uint64_t Begin, End, MaxEnd; size_t Scope; };
    std::vector<Item> Items;
public:
    explicit PeRuntimeScopeIndex(const std::vector<PeRuntimeScope> &Scopes)
    {
        for(size_t I = 0; I < Scopes.size(); ++I)
            for(auto [B,E] : Scopes[I].Fragments) if(B < E) Items.push_back({B,E,0,I});
        std::sort(Items.begin(), Items.end(), [](auto A, auto B) {
            return std::make_pair(A.Begin,A.End) < std::make_pair(B.Begin,B.End);
        });
        uint64_t End = 0;
        for(auto &I : Items) { End = std::max(End,I.End); I.MaxEnd = End; }
    }
    std::optional<size_t> owner(uint64_t Address) const
    {
        auto I = std::upper_bound(Items.begin(), Items.end(), Address,
            [](uint64_t A, const Item &B) { return A < B.Begin; });
        std::optional<size_t> Found;
        while(I != Items.begin())
        {
            --I;
            if(I->MaxEnd <= Address) break;
            if(I->Begin <= Address && Address < I->End)
            {
                if(Found && *Found != I->Scope) return {};
                Found = I->Scope;
            }
        }
        return Found;
    }
};
} // namespace ddisasm
