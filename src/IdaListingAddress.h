// This file is licensed under the GNU Affero General Public License,
// version 3 or later. See LICENSE.txt for license terms.
#ifndef DDISASM_IDA_LISTING_ADDRESS_H
#define DDISASM_IDA_LISTING_ADDRESS_H

#include <charconv>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string_view>

struct IdaListingAddress
{
    uint64_t Va;
    size_t SectionEnd;
    size_t ContentBegin;
};

// An IDA address is the entire hexadecimal token following the section colon,
// not a fixed-width prefix of that token. Retain the content boundary as well:
// otherwise the low half of a PE32+ address becomes a spurious listing token.
inline std::optional<IdaListingAddress>
parseIdaListingAddress(std::string_view Line)
{
    const size_t Colon = Line.find(':');
    if(Colon == std::string_view::npos || Colon == 0)
    {
        return std::nullopt;
    }
    const size_t Begin = Colon + 1;
    const size_t Delimiter = Line.find_first_of(" \t\r\n", Begin);
    const size_t End = Delimiter == std::string_view::npos ? Line.size() : Delimiter;
    const size_t Digits = End - Begin;
    if(Digits < 8 || Digits > 16)
    {
        return std::nullopt;
    }

    uint64_t Va = 0;
    const auto Parsed = std::from_chars(Line.data() + Begin, Line.data() + End, Va, 16);
    if(Parsed.ec != std::errc{} || Parsed.ptr != Line.data() + End)
    {
        return std::nullopt;
    }
    return IdaListingAddress{Va, Colon, End};
}

#endif // DDISASM_IDA_LISTING_ADDRESS_H
