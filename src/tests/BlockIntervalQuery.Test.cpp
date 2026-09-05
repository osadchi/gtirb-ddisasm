#include <gtest/gtest.h>

#include "../passes/BlockIntervalQuery.h"

namespace
{
template <typename BlockType>
std::vector<BlockType *> scanOverlaps(gtirb::ByteInterval &Interval, gtirb::Addr Begin,
                                     gtirb::Addr End)
{
    std::vector<BlockType *> Result;
    if(!Interval.getAddress() || End <= Begin)
        return Result;
    auto Blocks = [&]() {
        if constexpr(std::is_same_v<BlockType, gtirb::CodeBlock>)
            return Interval.code_blocks();
        else
            return Interval.data_blocks();
    }();
    for(BlockType &Block : Blocks)
    {
        if(*Block.getAddress() < End && Begin < *Block.getAddress() + Block.getSize())
            Result.push_back(&Block);
    }
    return Result;
}

template <typename BlockType>
void checkAllQueries(gtirb::ByteInterval &Interval, gtirb::Addr Base, unsigned Length)
{
    for(unsigned Begin = 0; Begin <= Length; ++Begin)
    {
        for(unsigned End = Begin; End <= Length; ++End)
        {
            ASSERT_EQ(ddisasm::findBlocksIntersectingRange<BlockType>(
                          Interval, Base + Begin, Base + End),
                      scanOverlaps<BlockType>(Interval, Base + Begin, Base + End))
                << "query offsets " << Begin << ":" << End;
        }
    }
}

template <typename BlockType>
class BlockIntervalQuery : public testing::Test
{
};
using BlockTypes = testing::Types<gtirb::CodeBlock, gtirb::DataBlock>;
TYPED_TEST_SUITE(BlockIntervalQuery, BlockTypes);

TYPED_TEST(BlockIntervalQuery, MatchesFullScanForNestedAndEqualStartBlocks)
{
    for(const uint64_t BaseValue : {UINT64_C(0), UINT64_C(0x401000), UINT64_C(0x140001000)})
    {
        gtirb::Context Context;
        const gtirb::Addr Base(BaseValue);
        auto *Interval = gtirb::ByteInterval::Create(Context, Base, 64);
        // Deliberately non-monotone ends, equal starts, duplicates and zero
        // anchors.  Full vector equality also checks stable iteration order.
        for(unsigned Begin = 0; Begin < 16; ++Begin)
        {
            for(unsigned Size = 0; Size < 17; ++Size)
                Interval->template addBlock<TypeParam>(Context, Begin, Size);
            Interval->template addBlock<TypeParam>(Context, Begin, 3);
        }
        checkAllQueries<TypeParam>(*Interval, Base, 36);
    }
}

TYPED_TEST(BlockIntervalQuery, PreservesLegacyZeroAnchorEndpoints)
{
    gtirb::Context Context;
    const gtirb::Addr Base(0x140001000);
    auto *Interval = gtirb::ByteInterval::Create(Context, Base, 32);
    Interval->template addBlock<TypeParam>(Context, 4, 0);
    auto *Inside = Interval->template addBlock<TypeParam>(Context, 5, 0);
    Interval->template addBlock<TypeParam>(Context, 6, 0);
    EXPECT_EQ(ddisasm::findBlocksIntersectingRange<TypeParam>(*Interval, Base + 4, Base + 6),
              (std::vector<TypeParam *>{Inside}));
    EXPECT_TRUE(ddisasm::findBlocksIntersectingRange<TypeParam>(*Interval, Base + 5, Base + 5)
                    .empty());
}

TYPED_TEST(BlockIntervalQuery, TracksRemovalResizeMoveAndInsertionWithoutRebuild)
{
    gtirb::Context Context;
    const gtirb::Addr Base(0x401000);
    auto *Interval = gtirb::ByteInterval::Create(Context, Base, 64);
    auto *Outer = Interval->template addBlock<TypeParam>(Context, 1, 30);
    auto *Inner = Interval->template addBlock<TypeParam>(Context, 4, 8);
    Interval->template addBlock<TypeParam>(Context, 6, 3);
    checkAllQueries<TypeParam>(*Interval, Base, 36);
    Outer->setSize(5);
    checkAllQueries<TypeParam>(*Interval, Base, 36);
    Interval->removeBlock(Inner);
    checkAllQueries<TypeParam>(*Interval, Base, 36);
    Interval->addBlock(18, Inner);
    checkAllQueries<TypeParam>(*Interval, Base, 36);
    Inner->setSize(0);
    Interval->template addBlock<TypeParam>(Context, 5, 20);
    checkAllQueries<TypeParam>(*Interval, Base, 36);
    Interval->setAddress(Base + 0x100000000);
    checkAllQueries<TypeParam>(*Interval, Base + 0x100000000, 36);
}

TYPED_TEST(BlockIntervalQuery, HandlesUnaddressedAndOutsideIntervalQueries)
{
    gtirb::Context Context;
    auto *Interval = gtirb::ByteInterval::Create(Context, 32);
    Interval->template addBlock<TypeParam>(Context, 0, 16);
    EXPECT_TRUE(ddisasm::findBlocksIntersectingRange<TypeParam>(
                    *Interval, gtirb::Addr(0), gtirb::Addr(32)).empty());
    const gtirb::Addr Base(0x140001000);
    Interval->setAddress(Base);
    EXPECT_EQ(ddisasm::findBlocksIntersectingRange<TypeParam>(*Interval, Base - 4, Base + 4),
              scanOverlaps<TypeParam>(*Interval, Base - 4, Base + 4));
    EXPECT_TRUE(ddisasm::findBlocksIntersectingRange<TypeParam>(*Interval, Base - 8, Base - 4)
                    .empty());
    EXPECT_TRUE(ddisasm::findBlocksIntersectingRange<TypeParam>(*Interval, Base + 32, Base + 64)
                    .empty());
}
} // namespace
