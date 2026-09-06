#ifndef DDISASM_ANALYZER_INDEXED_READ_H
#define DDISASM_ANALYZER_INDEXED_READ_H

#include <array>
#include <cstdint>
#include <string_view>

// A cheap, deliberately narrow prefilter for x64 MOV r32,[base+index*4+disp32].
// This does not establish an address or a table: the PE rules must independently
// decode the image bytes and prove ImageBase, register flow and every target.
inline bool isX64IndexedDwordRead(std::string_view Hex, uint64_t Size)
{
    if((Size != 7 && Size != 8) || Hex.size() != Size * 2)
        return false;
    std::array<unsigned, 8> Bytes{};
    for(size_t I = 0; I < Hex.size(); ++I)
    {
        const unsigned char C = Hex[I];
        const unsigned Digit = C >= '0' && C <= '9' ? C - '0'
                               : C >= 'a' && C <= 'f' ? C - 'a' + 10
                               : C >= 'A' && C <= 'F' ? C - 'A' + 10 : 16;
        if(Digit == 16)
            return false;
        Bytes[I / 2] = (Bytes[I / 2] << 4) | Digit;
    }
    const unsigned Rex = Size == 8 ? Bytes[0] : 0;
    const size_t Opcode = Size == 8 ? 1 : 0;
    if(Size == 8 && (Rex & 0xf8) != 0x40) // No REX.W / legacy prefixes.
        return false;
    const unsigned ModRm = Bytes[Opcode + 1];
    const unsigned Sib = Bytes[Opcode + 2];
    return Bytes[Opcode] == 0x8b && (ModRm & 0xc7) == 0x84
           && (Sib & 0xc0) == 0x80
           && (((Sib >> 3) & 7) != 4 || (Rex & 2) != 0);
}

#endif
