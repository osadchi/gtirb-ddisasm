#pragma once

#include <gtirb/gtirb.hpp>
#include <type_traits>
#include <vector>

namespace ddisasm
{
// Preserve the range predicate used by the recovery passes:
//     BlockBegin < End && Begin < BlockEnd.
// In particular, a zero-sized anchor strictly inside the query is included,
// but an anchor exactly at either endpoint is not.  This is deliberately the
// existing recovery behavior, not a new policy for zero-sized blocks.
template <typename BlockType>
std::vector<BlockType *> findBlocksIntersectingRange(gtirb::ByteInterval &Interval,
                                                    gtirb::Addr Begin, gtirb::Addr End)
{
    static_assert(std::is_same_v<BlockType, gtirb::CodeBlock>
                  || std::is_same_v<BlockType, gtirb::DataBlock>);
    std::vector<BlockType *> Result;
    if(!Interval.getAddress() || End <= Begin)
    {
        return Result;
    }

    // Both native indexes use the same block ordering as code_blocks() and
    // data_blocks().  These two disjoint sets therefore also preserve the
    // old stable, address-ordered scan (including equal-start blocks).
    auto CoveringBegin = [&]() {
        if constexpr(std::is_same_v<BlockType, gtirb::CodeBlock>)
            return Interval.findCodeBlocksOn(Begin);
        else
            return Interval.findDataBlocksOn(Begin);
    }();
    for(BlockType &Block : CoveringBegin)
    {
        if(*Block.getAddress() < Begin && Begin < *Block.getAddress() + Block.getSize())
        {
            Result.push_back(&Block);
        }
    }

    auto StartingInside = [&]() {
        if constexpr(std::is_same_v<BlockType, gtirb::CodeBlock>)
            return Interval.findCodeBlocksAt(Begin, End);
        else
            return Interval.findDataBlocksAt(Begin, End);
    }();
    for(BlockType &Block : StartingInside)
    {
        if(Begin < *Block.getAddress() + Block.getSize())
        {
            Result.push_back(&Block);
        }
    }
    return Result;
}
} // namespace ddisasm
