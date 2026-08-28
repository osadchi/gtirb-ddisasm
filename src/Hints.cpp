//===- Hints.cpp ------------------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2023 GrammaTech, Inc.
//
//  This code is licensed under the GNU Affero General Public License
//  as published by the Free Software Foundation, either version 3 of
//  the License, or (at your option) any later version. See the
//  LICENSE.txt file in the project root for license terms or visit
//  https://www.gnu.org/licenses/agpl.txt.
//
//  This program is distributed in the hope that it will be useful,
//  but WITHOUT ANY WARRANTY; without even the implied warranty of
//  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
//  GNU Affero General Public License for more details.
//
//  This project is sponsored by the Office of Naval Research, One Liberty
//  Center, 875 N. Randolph Street, Arlington, VA 22203 under contract #
//  N68335-17-C-0700.  The content of the information does not necessarily
//  reflect the position or policy of the Government and no official
//  endorsement should be inferred.
//
//===----------------------------------------------------------------------===//
#include "Hints.h"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <utility>
#include <vector>

namespace
{
const std::string AnalyzerNamespace = "disassembly";

struct IdaPointerRecord
{
    uint64_t Va = 0;
    uint64_t Size = 0;
    uint32_t Line = 0;
    std::string Target;
};

struct IdaDataDirective
{
    uint64_t Va = 0;
    uint64_t Size = 0;
    uint32_t Line = 0;
    bool IsDword = false;
    bool IsOffset = false;
    std::string Target;
};

enum class IdaListingKind
{
    Data,
    Code,
    Label,
    Barrier
};

struct IdaListingItem
{
    uint64_t Va = 0;
    uint32_t Line = 0;
    IdaListingKind Kind = IdaListingKind::Barrier;
    bool IsOffsetDword = false;
    bool IsStructure = false;
    bool IsAlignment = false;
    bool IsFloat = false;
    uint64_t Size = 0;
};

struct IdaProcedureInstruction
{
    uint64_t Va = 0;
    uint64_t Procedure = 0;
    uint32_t Line = 0;
    uint64_t RunBegin = 0;
};

constexpr uint64_t MaxIdaInlineRvaJumpTableEntries = 4096;

struct IdaInlineRvaJumpTableEntry
{
    uint64_t Destination = 0;
    uint64_t Reference = 0;
    uint32_t Line = 0;
};

struct IdaInlineRvaJumpTableDefinition
{
    std::vector<IdaInlineRvaJumpTableEntry> Entries;
    uint64_t EntryCount = 0;
    uint32_t Line = 0;
    bool Malformed = false;
};

std::vector<std::string> splitTab(const std::string &Line)
{
    std::vector<std::string> Fields;
    std::stringstream Stream(Line);
    std::string Field;
    while(std::getline(Stream, Field, '\t'))
    {
        Fields.push_back(Field);
    }
    if(!Line.empty() && Line.back() == '\t')
    {
        Fields.emplace_back();
    }
    return Fields;
}

std::string trimHeaderPrefix(std::string Header)
{
    if(!Header.empty() && Header[0] == '#')
    {
        Header.erase(Header.begin());
    }
    while(!Header.empty() && std::isspace(static_cast<unsigned char>(Header.front())))
    {
        Header.erase(Header.begin());
    }
    return Header;
}

std::unordered_map<std::string, size_t> parseHeader(const std::string &Line)
{
    std::unordered_map<std::string, size_t> Result;
    auto Fields = splitTab(trimHeaderPrefix(Line));
    for(size_t I = 0; I < Fields.size(); ++I)
    {
        Result[Fields[I]] = I;
    }
    return Result;
}

bool getField(const std::unordered_map<std::string, size_t> &Header,
              const std::vector<std::string> &Row, const std::string &Name, std::string &Out)
{
    auto It = Header.find(Name);
    if(It == Header.end() || It->second >= Row.size())
    {
        return false;
    }
    Out = Row[It->second];
    return true;
}

bool parseUnsigned(const std::string &Text, uint64_t &Out)
{
    if(Text.empty())
    {
        return false;
    }
    try
    {
        size_t Pos = 0;
        Out = std::stoull(Text, &Pos, 0);
        return Pos == Text.size();
    }
    catch(const std::exception &)
    {
        return false;
    }
}

bool parseHexUnsigned(const std::string &Text, uint64_t &Out)
{
    if(Text.empty())
    {
        return false;
    }
    try
    {
        size_t Pos = 0;
        Out = std::stoull(Text, &Pos, 16);
        return Pos == Text.size();
    }
    catch(const std::exception &)
    {
        return false;
    }
}

std::string trimWhitespace(std::string Text)
{
    auto NotSpace = [](unsigned char C) { return !std::isspace(C); };
    Text.erase(Text.begin(), std::find_if(Text.begin(), Text.end(), NotSpace));
    Text.erase(std::find_if(Text.rbegin(), Text.rend(), NotSpace).base(), Text.end());
    return Text;
}

bool parseIdaUnsigned(std::string Text, uint64_t &Out)
{
    Text = trimWhitespace(std::move(Text));
    if(Text.empty())
    {
        return false;
    }

    int Base = 0;
    if(Text.back() == 'h' || Text.back() == 'H')
    {
        Text.pop_back();
        Base = 16;
    }
    if(Text.empty()
       || !std::all_of(Text.begin(), Text.end(), [Base](unsigned char C) {
              return Base == 16 ? std::isxdigit(C) : std::isdigit(C);
          }))
    {
        return false;
    }

    try
    {
        size_t Pos = 0;
        Out = std::stoull(Text, &Pos, Base);
        return Pos == Text.size();
    }
    catch(const std::exception &)
    {
        return false;
    }
}

uint64_t countIdaDwordOperands(const std::string &Operands)
{
    std::stringstream OperandStream(Operands);
    std::string Operand;
    uint64_t Count = 0;
    while(std::getline(OperandStream, Operand, ','))
    {
        Operand = trimWhitespace(std::move(Operand));
        if(Operand.empty())
        {
            return 0;
        }

        std::string UpperOperand = Operand;
        std::transform(UpperOperand.begin(), UpperOperand.end(), UpperOperand.begin(),
                       [](unsigned char C) { return std::toupper(C); });
        if(UpperOperand.rfind("OFFSET ", 0) == 0)
        {
            ++Count;
            continue;
        }

        const auto Dup = UpperOperand.find("DUP(");
        if(Dup != std::string::npos)
        {
            uint64_t DupCount = 0;
            if(!parseIdaUnsigned(UpperOperand.substr(0, Dup), DupCount) || DupCount == 0)
            {
                return 0;
            }
            Count += DupCount;
            continue;
        }

        uint64_t Value = 0;
        if(!parseIdaUnsigned(Operand, Value))
        {
            return 0;
        }
        ++Count;
    }
    return Count;
}

bool parseIdaFloatOperands(const std::string &Operands, uint64_t &Count)
{
    std::stringstream OperandStream(Operands);
    std::string Operand;
    Count = 0;
    while(std::getline(OperandStream, Operand, ','))
    {
        Operand = trimWhitespace(std::move(Operand));
        if(Operand.empty()
           || Operand.find_first_of(".eE") == std::string::npos)
        {
            Count = 0;
            return false;
        }
        try
        {
            size_t Pos = 0;
            const double Parsed = std::stod(Operand, &Pos);
            (void)Parsed;
            if(Pos != Operand.size())
            {
                Count = 0;
                return false;
            }
        }
        catch(const std::exception &)
        {
            Count = 0;
            return false;
        }
        ++Count;
    }
    return Count != 0;
}

// Return the byte length of a self-contained, NUL-terminated ASCII DB
// directive such as `db 'name',0` or `db 'Load ',27h,'%s',27h,0`.
// Commas inside quoted literals and IDA's doubled-quote escaping are handled
// here so that short strings omitted by another analyzer can still provide an
// exact target boundary.  Symbolic operands and DUP expressions deliberately
// do not qualify.
bool parseIdaTerminatedAsciiSize(const std::string &Operands, uint64_t &Size)
{
    std::vector<std::string> Parts;
    std::string Part;
    char Quote = 0;
    for(size_t I = 0; I < Operands.size(); ++I)
    {
        const char C = Operands[I];
        if(Quote != 0)
        {
            Part.push_back(C);
            if(C == Quote)
            {
                if(I + 1 < Operands.size() && Operands[I + 1] == Quote)
                {
                    Part.push_back(Operands[++I]);
                }
                else
                {
                    Quote = 0;
                }
            }
        }
        else if(C == '\'' || C == '"')
        {
            Quote = C;
            Part.push_back(C);
        }
        else if(C == ',')
        {
            Parts.push_back(trimWhitespace(std::move(Part)));
            Part.clear();
        }
        else
        {
            Part.push_back(C);
        }
    }
    if(Quote != 0)
    {
        return false;
    }
    Parts.push_back(trimWhitespace(std::move(Part)));

    uint64_t Count = 0;
    bool SawLiteral = false;
    bool LastWasNul = false;
    for(const std::string &Item : Parts)
    {
        if(Item.size() >= 2 && (Item.front() == '\'' || Item.front() == '"')
           && Item.back() == Item.front())
        {
            SawLiteral = true;
            LastWasNul = false;
            const char Delimiter = Item.front();
            for(size_t I = 1; I + 1 < Item.size(); ++I)
            {
                ++Count;
                if(Item[I] == Delimiter && I + 1 < Item.size() - 1
                   && Item[I + 1] == Delimiter)
                {
                    ++I;
                }
            }
            continue;
        }

        uint64_t Value = 0;
        if(!parseIdaUnsigned(Item, Value) || Value > 0xff)
        {
            return false;
        }
        ++Count;
        LastWasNul = Value == 0;
    }

    if(!SawLiteral || !LastWasNul || Count < 2)
    {
        return false;
    }
    Size = Count;
    return true;
}

bool parseLittleEndianHexValue(const std::string &Text, uint64_t Width, uint64_t &Out)
{
    if(Width == 0 || Width > sizeof(uint64_t) || Text.size() < Width * 2)
    {
        return false;
    }

    Out = 0;
    for(uint64_t I = 0; I < Width; ++I)
    {
        const char High = Text[I * 2];
        const char Low = Text[I * 2 + 1];
        auto HexDigit = [](char C) -> int {
            if(C >= '0' && C <= '9')
            {
                return C - '0';
            }
            C = static_cast<char>(std::tolower(static_cast<unsigned char>(C)));
            return C >= 'a' && C <= 'f' ? C - 'a' + 10 : -1;
        };
        const int Hi = HexDigit(High);
        const int Lo = HexDigit(Low);
        if(Hi < 0 || Lo < 0)
        {
            return false;
        }
        Out |= static_cast<uint64_t>((Hi << 4) | Lo) << (I * 8);
    }
    return true;
}

bool containsCaseInsensitive(std::string Text, std::string Needle)
{
    std::transform(Text.begin(), Text.end(), Text.begin(),
                   [](unsigned char C) { return std::tolower(C); });
    std::transform(Needle.begin(), Needle.end(), Needle.begin(),
                   [](unsigned char C) { return std::tolower(C); });
    return Text.find(Needle) != std::string::npos;
}

bool endsWith(const std::string &Text, const std::string &Suffix)
{
    return Text.size() >= Suffix.size()
           && Text.compare(Text.size() - Suffix.size(), Suffix.size(), Suffix) == 0;
}

std::string upperCopy(std::string Text)
{
    std::transform(Text.begin(), Text.end(), Text.begin(),
                   [](unsigned char C) { return std::toupper(C); });
    return Text;
}

bool containsIdaJumpTableMarker(const std::string &Text)
{
    constexpr std::string_view Marker = "JPT_";
    if(Text.size() < Marker.size())
    {
        return false;
    }
    for(size_t I = 0; I + Marker.size() <= Text.size(); ++I)
    {
        bool Match = true;
        for(size_t J = 0; J < Marker.size(); ++J)
        {
            if(std::toupper(static_cast<unsigned char>(Text[I + J])) != Marker[J])
            {
                Match = false;
                break;
            }
        }
        if(Match)
        {
            return true;
        }
    }
    return false;
}

bool parseIdaRequiredHex(std::string Text, uint64_t &Out)
{
    Text = trimWhitespace(std::move(Text));
    if(Text.size() < 2 || Text.back() != 'H')
    {
        return false;
    }
    Text.pop_back();
    if(Text.empty()
       || !std::all_of(Text.begin(), Text.end(),
                       [](unsigned char C) { return std::isxdigit(C); }))
    {
        return false;
    }
    try
    {
        size_t Parsed = 0;
        Out = std::stoull(Text, &Parsed, 16);
        return Parsed == Text.size();
    }
    catch(const std::exception &)
    {
        return false;
    }
}

bool parseIdaJumpTableName(const std::string &Upper, uint64_t &Jump, size_t &MarkerPos,
                           size_t &JumpEnd)
{
    constexpr std::string_view Marker = "JPT_";
    MarkerPos = Upper.find(Marker);
    if(MarkerPos == std::string::npos
       || (MarkerPos != 0
           && (std::isalnum(static_cast<unsigned char>(Upper[MarkerPos - 1]))
               || Upper[MarkerPos - 1] == '_')))
    {
        return false;
    }

    const size_t JumpBegin = MarkerPos + Marker.size();
    JumpEnd = JumpBegin;
    while(JumpEnd < Upper.size()
          && std::isxdigit(static_cast<unsigned char>(Upper[JumpEnd])))
    {
        ++JumpEnd;
    }
    if(JumpEnd == JumpBegin
       || (JumpEnd < Upper.size()
           && (std::isalnum(static_cast<unsigned char>(Upper[JumpEnd]))
               || Upper[JumpEnd] == '_')))
    {
        return false;
    }

    try
    {
        size_t Parsed = 0;
        Jump = std::stoull(Upper.substr(JumpBegin, JumpEnd - JumpBegin), &Parsed, 16);
        return Parsed == JumpEnd - JumpBegin;
    }
    catch(const std::exception &)
    {
        return false;
    }
}

bool isX64DwordRegister(const std::string &Register)
{
    if(Register == "EAX" || Register == "EBX" || Register == "ECX"
       || Register == "EDX" || Register == "ESI" || Register == "EDI"
       || Register == "EBP" || Register == "ESP")
    {
        return true;
    }
    if(Register.size() < 3 || Register.size() > 4 || Register.front() != 'R'
       || Register.back() != 'D')
    {
        return false;
    }
    uint64_t Number = 0;
    return parseUnsigned(Register.substr(1, Register.size() - 2), Number) && Number >= 8
           && Number <= 15;
}

bool isX64AddressRegister(const std::string &Register)
{
    if(Register == "RAX" || Register == "RBX" || Register == "RCX"
       || Register == "RDX" || Register == "RSI" || Register == "RDI"
       || Register == "RBP" || Register == "RSP")
    {
        return true;
    }
    if(Register.size() < 2 || Register.size() > 3 || Register.front() != 'R')
    {
        return false;
    }
    uint64_t Number = 0;
    return parseUnsigned(Register.substr(1), Number) && Number >= 8 && Number <= 15;
}

bool parseIdaInlineRvaJumpTableLoad(const std::string &Upper, uint64_t &Jump,
                                    uint64_t &EntryCount, uint64_t &Reference)
{
    const size_t First = Upper.find_first_not_of(" \t");
    if(First == std::string::npos || Upper.compare(First, 3, "MOV") != 0
       || First + 3 >= Upper.size()
       || !std::isspace(static_cast<unsigned char>(Upper[First + 3])))
    {
        return false;
    }

    const size_t Comment = Upper.find(';', First + 3);
    if(Comment == std::string::npos || Upper.find(';', Comment + 1) != std::string::npos)
    {
        return false;
    }
    const size_t Comma = Upper.find(',', First + 3);
    if(Comma == std::string::npos || Comma >= Comment
       || Upper.find(',', Comma + 1) != std::string::npos)
    {
        return false;
    }
    const std::string Destination =
        trimWhitespace(Upper.substr(First + 3, Comma - First - 3));
    if(!isX64DwordRegister(Destination))
    {
        return false;
    }

    const std::string Source =
        trimWhitespace(Upper.substr(Comma + 1, Comment - Comma - 1));
    if(Source.size() < 12
       || (Source.compare(0, 4, "DS:(") != 0 && Source.compare(0, 4, "SS:(") != 0))
    {
        return false;
    }
    size_t MarkerPos = 0;
    size_t JumpEnd = 0;
    if(!parseIdaJumpTableName(Source, Jump, MarkerPos, JumpEnd) || MarkerPos != 4
       || Source.compare(JumpEnd, 3, " - ") != 0)
    {
        return false;
    }
    const size_t CloseParen = Source.find(')', JumpEnd + 3);
    if(CloseParen == std::string::npos
       || !parseIdaRequiredHex(Source.substr(JumpEnd + 3, CloseParen - JumpEnd - 3),
                               Reference)
       || CloseParen + 2 >= Source.size() || Source[CloseParen + 1] != '['
       || Source.back() != ']')
    {
        return false;
    }
    const std::string IndexExpression =
        Source.substr(CloseParen + 2, Source.size() - CloseParen - 3);
    const size_t Plus = IndexExpression.find('+');
    if(Plus == std::string::npos || IndexExpression.find('+', Plus + 1) != std::string::npos
       || IndexExpression.size() <= Plus + 3
       || IndexExpression.compare(IndexExpression.size() - 2, 2, "*4") != 0)
    {
        return false;
    }
    const std::string BaseRegister = IndexExpression.substr(0, Plus);
    const std::string IndexRegister =
        IndexExpression.substr(Plus + 1, IndexExpression.size() - Plus - 3);
    if(!isX64AddressRegister(BaseRegister) || !isX64AddressRegister(IndexRegister))
    {
        return false;
    }

    constexpr std::string_view SwitchPrefix = "SWITCH ";
    constexpr std::string_view CasesSuffix = " CASES";
    const std::string SwitchComment = trimWhitespace(Upper.substr(Comment + 1));
    if(SwitchComment.size() <= SwitchPrefix.size() + CasesSuffix.size()
       || SwitchComment.compare(0, SwitchPrefix.size(), SwitchPrefix) != 0
       || SwitchComment.compare(SwitchComment.size() - CasesSuffix.size(),
                                CasesSuffix.size(), CasesSuffix)
              != 0)
    {
        return false;
    }
    const std::string CountText = SwitchComment.substr(
        SwitchPrefix.size(), SwitchComment.size() - SwitchPrefix.size() - CasesSuffix.size());
    if(CountText.empty()
       || !std::all_of(CountText.begin(), CountText.end(),
                       [](unsigned char C) { return std::isdigit(C); }))
    {
        return false;
    }
    try
    {
        size_t Parsed = 0;
        EntryCount = std::stoull(CountText, &Parsed, 10);
        return Parsed == CountText.size() && EntryCount != 0;
    }
    catch(const std::exception &)
    {
        return false;
    }
}

bool looksLikeIdaInlineRvaJumpTableLoad(const std::string &Upper, uint64_t &Jump)
{
    const size_t First = Upper.find_first_not_of(" \t");
    size_t MarkerPos = 0;
    size_t JumpEnd = 0;
    if(First == std::string::npos || Upper.compare(First, 3, "MOV") != 0
       || !parseIdaJumpTableName(Upper, Jump, MarkerPos, JumpEnd))
    {
        return false;
    }
    const size_t Comment = Upper.find(';', JumpEnd);
    return Comment != std::string::npos
           && trimWhitespace(Upper.substr(Comment + 1)).rfind("SWITCH ", 0) == 0;
}

bool parseIdaInlineRvaJumpTableEntry(const std::string &Upper, size_t Directive,
                                     uint64_t &Destination, uint64_t &Reference)
{
    if(Directive == std::string::npos || Upper.compare(Directive, 2, "DD") != 0
       || Directive + 2 >= Upper.size()
       || !std::isspace(static_cast<unsigned char>(Upper[Directive + 2])))
    {
        return false;
    }
    size_t Offset = Upper.find_first_not_of(" \t", Directive + 2);
    if(Offset == std::string::npos || Upper.compare(Offset, 6, "OFFSET") != 0
       || Offset + 6 >= Upper.size()
       || !std::isspace(static_cast<unsigned char>(Upper[Offset + 6])))
    {
        return false;
    }
    const size_t OperandBegin = Upper.find_first_not_of(" \t", Offset + 6);
    if(OperandBegin == std::string::npos)
    {
        return false;
    }
    const size_t Comment = Upper.find(';', OperandBegin);
    const size_t OperandEnd = Comment == std::string::npos ? Upper.size() : Comment;
    const std::string Operand =
        trimWhitespace(Upper.substr(OperandBegin, OperandEnd - OperandBegin));
    const size_t Minus = Operand.find(" - ");
    if(Minus == std::string::npos || Operand.find(" - ", Minus + 3) != std::string::npos)
    {
        return false;
    }
    const std::string Target = trimWhitespace(Operand.substr(0, Minus));
    size_t HexBegin = std::string::npos;
    if(Target.rfind("LOC_", 0) == 0)
    {
        HexBegin = 4;
    }
    else if(Target.rfind("LOCRET_", 0) == 0)
    {
        HexBegin = 7;
    }
    if(HexBegin == std::string::npos || HexBegin == Target.size()
       || !std::all_of(Target.begin() + static_cast<std::ptrdiff_t>(HexBegin), Target.end(),
                       [](unsigned char C) { return std::isxdigit(C); }))
    {
        return false;
    }
    try
    {
        size_t Parsed = 0;
        Destination = std::stoull(Target.substr(HexBegin), &Parsed, 16);
        if(Parsed != Target.size() - HexBegin)
        {
            return false;
        }
    }
    catch(const std::exception &)
    {
        return false;
    }
    return parseIdaRequiredHex(Operand.substr(Minus + 3), Reference);
}

bool parseIdaInlineRvaJumpTableDefinition(
    const std::string &Upper, uint64_t &Jump, IdaInlineRvaJumpTableEntry &Entry)
{
    size_t MarkerPos = 0;
    size_t JumpEnd = 0;
    if(!parseIdaJumpTableName(Upper, Jump, MarkerPos, JumpEnd)
       || MarkerPos != Upper.find_first_not_of(" \t"))
    {
        return false;
    }
    const size_t Directive = Upper.find_first_not_of(" \t", JumpEnd);
    const size_t Comment = Upper.find(';', Directive);
    constexpr std::string_view TableComment = "; JUMP TABLE FOR SWITCH STATEMENT";
    return Comment != std::string::npos
           && Upper.find(';', Comment + 1) == std::string::npos
           && trimWhitespace(Upper.substr(Comment)) == TableComment
           && parseIdaInlineRvaJumpTableEntry(
               Upper.substr(0, Comment), Directive, Entry.Destination, Entry.Reference);
}

bool looksLikeIdaInlineRvaJumpTableDefinition(const std::string &Upper, uint64_t &Jump)
{
    size_t MarkerPos = 0;
    size_t JumpEnd = 0;
    return parseIdaJumpTableName(Upper, Jump, MarkerPos, JumpEnd)
           && MarkerPos == Upper.find_first_not_of(" \t");
}

bool looksLikeIdaOffsetDword(const std::string &Upper)
{
    const size_t Directive = Upper.find_first_not_of(" \t");
    if(Directive == std::string::npos || Upper.compare(Directive, 2, "DD") != 0
       || Directive + 2 >= Upper.size()
       || !std::isspace(static_cast<unsigned char>(Upper[Directive + 2])))
    {
        return false;
    }
    const size_t Offset = Upper.find_first_not_of(" \t", Directive + 2);
    return Offset != std::string::npos && Upper.compare(Offset, 6, "OFFSET") == 0
           && Offset + 6 < Upper.size()
           && std::isspace(static_cast<unsigned char>(Upper[Offset + 6]));
}

bool parseIdaInlineRvaJumpTableContinuation(const std::string &Upper,
                                             IdaInlineRvaJumpTableEntry &Entry)
{
    if(Upper.find(';') != std::string::npos)
    {
        return false;
    }
    return parseIdaInlineRvaJumpTableEntry(
        Upper, Upper.find_first_not_of(" \t"), Entry.Destination, Entry.Reference);
}

bool isPointerLikeType(const std::string &Type)
{
    return Type.find('*') != std::string::npos || containsCaseInsensitive(Type, "pointer");
}

bool isAnalyzerStringType(const std::string &Type)
{
    // Ghidra's `unicode` objects are UTF-16 strings.  Four consecutive
    // character bytes can numerically resemble an in-image address; keeping
    // the complete typed range prevents those character pairs from becoming
    // spurious relocatable pointers.
    return containsCaseInsensitive(Type, "string")
           || containsCaseInsensitive(Type, "unicode")
           || containsCaseInsensitive(Type, "utf-16")
           || containsCaseInsensitive(Type, "utf16")
           || containsCaseInsensitive(Type, "wstring");
}

bool isAnalyzerWideStringType(const std::string &Type)
{
    return containsCaseInsensitive(Type, "unicode")
           || containsCaseInsensitive(Type, "utf-16")
           || containsCaseInsensitive(Type, "utf16")
           || containsCaseInsensitive(Type, "wstring");
}

bool isScalarAntiSymbolType(const std::string &Type)
{
    if(Type.empty() || Type == "Alignment" || isPointerLikeType(Type))
    {
        return false;
    }
    return true;
}

bool isCodeFlowRefType(const std::string &RefType)
{
    return RefType != "DATA" && !RefType.empty()
           && (containsCaseInsensitive(RefType, "JUMP")
               || containsCaseInsensitive(RefType, "CALL")
               || containsCaseInsensitive(RefType, "FALL_THROUGH")
               || containsCaseInsensitive(RefType, "FLOW"));
}

bool isStrongCodeFlowRefType(const std::string &RefType)
{
    return RefType != "DATA" && !RefType.empty()
           && !containsCaseInsensitive(RefType, "FALL_THROUGH")
           && (containsCaseInsensitive(RefType, "JUMP")
               || containsCaseInsensitive(RefType, "CALL"));
}
} // namespace

void HintsLoader::addTuple(const std::string &Namespace, const std::string &RelationName,
                           uint32_t LineNumber, const std::string &Tuple)
{
    HintsTable[Namespace][RelationName].emplace_back(LineNumber, Tuple);
}

const HintsLoader::AnalyzerInstruction*
HintsLoader::findAnalyzerInstruction(uint64_t Va) const
{
    const auto It = std::lower_bound(
        AnalyzerInstructions.begin(), AnalyzerInstructions.end(), Va,
        [](const AnalyzerInstruction &Instruction, uint64_t Address) {
            return Instruction.Va < Address;
        });
    return It != AnalyzerInstructions.end() && It->Va == Va ? &*It : nullptr;
}

void HintsLoader::read(const std::string &FileName, const std::set<std::string> &Namespaces)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find hints file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    int LineNumber = 0;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        std::stringstream Row(Line);
        std::string Namespace;
        std::string RelationName;
        if(!std::getline(Row, Namespace, '.') || !std::getline(Row, RelationName, '\t'))
        {
            std::cerr << "WARNING: ignoring hint in line " << LineNumber << ": '" << Line << "'\n";
            continue;
        }

        if(!Namespaces.count(Namespace))
        {
            std::cerr << "WARNING: ignoring hint in line " << LineNumber << ": unknown pass "
                      << Namespace << std::endl;
            continue;
        }

        std::string Remainder;
        std::getline(Row, Remainder);
        addTuple(Namespace, RelationName, LineNumber, Remainder);
    }
}

void HintsLoader::readAnalyzerCodeBlocks(const std::string &FileName)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find analyzer code blocks file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    if(!std::getline(Stream, Line))
    {
        return;
    }
    auto Header = parseHeader(Line);

    uint32_t LineNumber = 1;
    uint64_t Count = 0;
    uint64_t OwnerCount = 0;
    uint64_t FunctionFallthroughCount = 0;
    uint64_t IntraCodeEdgeCount = 0;
    std::unordered_map<std::string, uint64_t> CodeSectionBytes;
    uint64_t PreviousFallthrough = 0;
    std::string PreviousFunctionEntry;
    bool HavePreviousFallthrough = false;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        if(Line.empty())
        {
            continue;
        }
        auto Row = splitTab(Line);
        std::string StartText;
        std::string SizeText;
        std::string FunctionEntry;
        std::string Section;
        std::string FallthroughText;
        std::string FlowDestinations;
        uint64_t Start = 0;
        uint64_t Size = 0;
        if(!getField(Header, Row, "start_va", StartText) || !getField(Header, Row, "size", SizeText)
           || !parseUnsigned(StartText, Start) || !parseUnsigned(SizeText, Size) || Size == 0)
        {
            continue;
        }
        addTuple(AnalyzerNamespace, "analyzer_code_block", LineNumber,
                 std::to_string(Start) + "\t" + std::to_string(Size));
        ++Count;

        if(getField(Header, Row, "flow_dests", FlowDestinations))
        {
            std::stringstream Destinations(FlowDestinations);
            std::string Destination;
            while(std::getline(Destinations, Destination, ';'))
            {
                const size_t Separator = Destination.find(':');
                if(Separator == std::string::npos)
                {
                    continue;
                }
                const std::string TargetText = Destination.substr(0, Separator);
                const std::string FlowType = Destination.substr(Separator + 1);
                uint64_t Target = 0;
                if((containsCaseInsensitive(FlowType, "JUMP")
                    || containsCaseInsensitive(FlowType, "FALL_THROUGH"))
                   && !containsCaseInsensitive(FlowType, "CALL")
                   && parseUnsigned(TargetText, Target))
                {
                    addTuple(AnalyzerNamespace, "analyzer_intra_code_edge", LineNumber,
                             std::to_string(Start) + "\t" + std::to_string(Target));
                    ++IntraCodeEdgeCount;
                }
            }
        }

        if(getField(Header, Row, "section", Section) && !Section.empty())
        {
            AnalyzerCodeSections.insert(Section);
            CodeSectionBytes[Section] += Size;
        }

        getField(Header, Row, "function_entry", FunctionEntry);
        uint64_t FunctionAddress = 0;
        if(parseUnsigned(FunctionEntry, FunctionAddress))
        {
            addTuple(AnalyzerNamespace, "analyzer_code_block_owner", LineNumber,
                     std::to_string(Start) + "\t" + std::to_string(Size)
                         + "\t" + std::to_string(FunctionAddress));
            ++OwnerCount;
        }
        getField(Header, Row, "fallthrough", FallthroughText);
        if(HavePreviousFallthrough && PreviousFallthrough == Start
           && !FunctionEntry.empty() && FunctionEntry == PreviousFunctionEntry)
        {
            addTuple(AnalyzerNamespace, "analyzer_function_fallthrough_block",
                     LineNumber,
                     std::to_string(Start) + "\t" + std::to_string(Size));
            ++FunctionFallthroughCount;
        }
        HavePreviousFallthrough = parseUnsigned(FallthroughText, PreviousFallthrough);
        PreviousFunctionEntry = FunctionEntry;
    }
    std::cerr << "Loaded analyzer code blocks: " << Count << "\n";
    if(!CodeSectionBytes.empty())
    {
        AnalyzerPrimaryCodeSection =
            std::max_element(CodeSectionBytes.begin(), CodeSectionBytes.end(),
                             [](const auto &Lhs, const auto &Rhs) {
                                 return Lhs.second < Rhs.second;
                             })
                ->first;
    }
    std::cerr << "Loaded analyzer intra-function fallthrough blocks: "
              << FunctionFallthroughCount << "\n";
    std::cerr << "Loaded analyzer code block owners: " << OwnerCount << "\n";
    std::cerr << "Loaded analyzer intra-code edges: " << IntraCodeEdgeCount << "\n";
}

void HintsLoader::readAnalyzerInstructions(const std::string &FileName)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find analyzer instructions file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    if(!std::getline(Stream, Line))
    {
        return;
    }
    auto Header = parseHeader(Line);

    uint32_t LineNumber = 1;
    uint64_t Count = 0;
    uint64_t FunctionInstructionCount = 0;
    uint64_t InstructionExtentCount = 0;
    uint64_t InstructionOwnerCount = 0;
    uint64_t FunctionEntryCount = 0;
    uint64_t ComputedJumpTableBaseCount = 0;
    std::set<uint64_t> FunctionEntries;
    if(const auto RowsBegin = Stream.tellg(); RowsBegin != std::streampos(-1))
    {
        Stream.seekg(0, std::ios::end);
        if(const auto End = Stream.tellg(); End > RowsBegin)
        {
            // Analyzer instruction rows average substantially more than 64
            // bytes.  A conservative estimate avoids repeated large vector
            // reallocations without reserving the full input byte size.
            AnalyzerInstructions.reserve(
                static_cast<size_t>((End - RowsBegin) / std::streamoff(64)));
        }
        Stream.seekg(RowsBegin);
    }
    bool InstructionsSorted = true;
    uint64_t PreviousInstructionVa = 0;
    bool HavePreviousInstruction = false;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        if(Line.empty())
        {
            continue;
        }
        auto Row = splitTab(Line);
        std::string FlowType, FallthroughText, Section, VaText, SizeText, Mnemonic,
            FunctionEntry, InstructionBytes;
        uint64_t Fallthrough = 0;
        uint64_t Va = 0, Size = 0;
        if(!getField(Header, Row, "flow_type", FlowType)
           || !getField(Header, Row, "fallthrough", FallthroughText)
           || !getField(Header, Row, "section", Section)
           || !getField(Header, Row, "va", VaText) || !getField(Header, Row, "size", SizeText)
           || !getField(Header, Row, "mnemonic", Mnemonic)
           || !getField(Header, Row, "function_entry", FunctionEntry) || Section != ".text")
        {
            continue;
        }

        if(parseUnsigned(VaText, Va) && parseUnsigned(SizeText, Size) && Size != 0
           && !Mnemonic.empty())
        {
            const std::string UpperMnemonic = upperCopy(Mnemonic);
            const uint32_t NextMnemonicId =
                static_cast<uint32_t>(AnalyzerMnemonicIds.size());
            const auto [MnemonicIt, Inserted] =
                AnalyzerMnemonicIds.emplace(UpperMnemonic, NextMnemonicId);
            uint64_t ParsedFunctionEntry = 0;
            const bool HasFunctionEntry =
                parseUnsigned(FunctionEntry, ParsedFunctionEntry);
            AnalyzerInstructions.push_back(
                {Va, Size, MnemonicIt->second, HasFunctionEntry,
                 HasFunctionEntry ? ParsedFunctionEntry : 0});
            addTuple(AnalyzerNamespace, "analyzer_instruction_extent",
                     LineNumber,
                     std::to_string(Va) + "\t" + std::to_string(Size));
            ++InstructionExtentCount;

            // IA-32 absolute indexed indirect jump:
            //   FF /4, mod=00 r/m=SIB, scale=4, base=disp32.
            // Export the encoded table base as an analyzer fact.  Datalog
            // still requires IDA offset directives and independently resolved
            // computed-jump targets before treating any slot as data.
            if(UpperMnemonic == "JMP" && containsCaseInsensitive(FlowType, "COMPUTED_JUMP")
               && Size == 7 && getField(Header, Row, "bytes", InstructionBytes)
               && InstructionBytes.size() == 14)
            {
                uint64_t Opcode = 0;
                uint64_t ModRm = 0;
                uint64_t Sib = 0;
                uint64_t Table = 0;
                if(parseLittleEndianHexValue(InstructionBytes.substr(0, 2), 1, Opcode)
                   && parseLittleEndianHexValue(InstructionBytes.substr(2, 2), 1, ModRm)
                   && parseLittleEndianHexValue(InstructionBytes.substr(4, 2), 1, Sib)
                   && parseLittleEndianHexValue(InstructionBytes.substr(6, 8), 4, Table)
                   && Opcode == 0xff && ModRm == 0x24 && (Sib & 0xc7) == 0x85
                   && ((Sib >> 3) & 7) != 4)
                {
                    addTuple(AnalyzerNamespace, "analyzer_computed_jump_table_base",
                             LineNumber,
                             std::to_string(Va) + "\t" + std::to_string(Table));
                    ++ComputedJumpTableBaseCount;
                }
            }
            if(HavePreviousInstruction && Va < PreviousInstructionVa)
            {
                InstructionsSorted = false;
            }
            PreviousInstructionVa = Va;
            HavePreviousInstruction = true;
            if(!FunctionEntry.empty())
            {
                ++FunctionInstructionCount;
                uint64_t Entry = 0;
                if(parseUnsigned(FunctionEntry, Entry))
                {
                    addTuple(AnalyzerNamespace, "analyzer_instruction_owner", LineNumber,
                             std::to_string(Va) + "\t" + std::to_string(Size)
                                 + "\t" + std::to_string(Entry));
                    ++InstructionOwnerCount;
                    if(FunctionEntries.insert(Entry).second)
                    {
                        addTuple(AnalyzerNamespace, "analyzer_function_entry", LineNumber,
                                 std::to_string(Entry));
                        ++FunctionEntryCount;
                    }
                }
            }
        }

        if(containsCaseInsensitive(FlowType, "CALL") && !FallthroughText.empty()
           && parseUnsigned(FallthroughText, Fallthrough))
        {
            addTuple(AnalyzerNamespace, "analyzer_call_fallthrough_target", LineNumber,
                     std::to_string(Fallthrough));
            ++Count;
        }
    }
    if(!InstructionsSorted)
    {
        std::stable_sort(AnalyzerInstructions.begin(), AnalyzerInstructions.end(),
                         [](const AnalyzerInstruction &Left,
                            const AnalyzerInstruction &Right) { return Left.Va < Right.Va; });
    }
    // Match the former unordered_map semantics for duplicate addresses: the
    // final row wins.  Ghidra exports are normally unique and sorted, so this
    // is a single linear pass.
    size_t WriteIndex = 0;
    for(const AnalyzerInstruction &Instruction : AnalyzerInstructions)
    {
        if(WriteIndex != 0 && AnalyzerInstructions[WriteIndex - 1].Va == Instruction.Va)
        {
            AnalyzerInstructions[WriteIndex - 1] = Instruction;
        }
        else
        {
            AnalyzerInstructions[WriteIndex++] = Instruction;
        }
    }
    AnalyzerInstructions.resize(WriteIndex);
    std::cerr << "Loaded analyzer call fallthrough targets: " << Count << "\n";
    std::cerr << "Loaded analyzer function instructions: " << FunctionInstructionCount << "\n";
    std::cerr << "Loaded analyzer instruction extents: "
              << InstructionExtentCount << "\n";
    std::cerr << "Loaded analyzer instruction owners: " << InstructionOwnerCount << "\n";
    std::cerr << "Loaded analyzer function entries: " << FunctionEntryCount << "\n";
    std::cerr << "Loaded analyzer computed jump table bases: "
              << ComputedJumpTableBaseCount << "\n";
}

void HintsLoader::readAnalyzerIdaListing(const std::string &FileName)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find IDA listing file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    uint32_t LineNumber = 0;
    uint64_t Count = 0;
    uint64_t ExactCount = 0;
    uint64_t IdaFunctionExactCount = 0;
    uint64_t ScalarCount = 0;
    uint64_t IdaNumericTableScalarCount = 0;
    uint64_t PointerRecordTailCount = 0;
    uint64_t PointerRecordCount = 0;
    uint64_t InferredPointerRecordCount = 0;
    uint64_t IdaDataRangeCount = 0;
    uint64_t IdaOffsetDwordCount = 0;
    uint64_t IdaByteCount = 0;
    uint64_t IdaDbCount = 0;
    uint64_t IdaAsciiStringCount = 0;
    uint64_t IdaCollapsedFunctionCount = 0;
    uint64_t IdaNumericRunTailCount = 0;
    uint64_t IdaStructurePaddingCount = 0;
    uint64_t IdaLinearInstructionCount = 0;
    uint64_t IdaRel32InstructionCount = 0;
    uint64_t IdaCallFallthroughCount = 0;
    uint64_t IdaRel32CodeRunCount = 0;
    uint64_t IdaSymbolicInstructionCount = 0;
    uint64_t IdaDwordRangeCount = 0;
    uint64_t IdaExactDataItemCount = 0;
    uint64_t IdaInlineRvaJumpTableCount = 0;
    uint64_t IdaInlineRvaJumpTableEntryCount = 0;
    uint64_t IdaRejectedInlineRvaJumpTableCount = 0;
    std::map<uint64_t, std::map<std::pair<uint64_t, uint64_t>, uint32_t>>
        IdaInlineRvaJumpTableLoads;
    std::set<uint64_t> IdaMalformedInlineRvaJumpTableLoads;
    std::map<uint64_t, std::vector<IdaInlineRvaJumpTableDefinition>>
        IdaInlineRvaJumpTableDefinitions;
    bool HaveActiveInlineRvaJumpTableDefinition = false;
    uint64_t ActiveInlineRvaJumpTableJump = 0;
    IdaInlineRvaJumpTableDefinition ActiveInlineRvaJumpTableDefinition;
    auto FinishInlineRvaJumpTableDefinition = [&]() {
        if(HaveActiveInlineRvaJumpTableDefinition)
        {
            IdaInlineRvaJumpTableDefinitions[ActiveInlineRvaJumpTableJump].push_back(
                std::move(ActiveInlineRvaJumpTableDefinition));
            ActiveInlineRvaJumpTableDefinition = {};
            HaveActiveInlineRvaJumpTableDefinition = false;
        }
    };
    bool HavePreviousOffsetDword = false;
    uint64_t PreviousOffsetDwordVa = 0;
    uint32_t PreviousOffsetDwordLine = 0;
    std::string PreviousOffsetDwordTarget;
    bool HavePendingUtf16Text = false;
    uint64_t PendingUtf16TextVa = 0;
    uint32_t PendingUtf16TextLine = 0;
    bool HavePendingIdaStructure = false;
    uint64_t PendingIdaStructureVa = 0;
    uint32_t PendingIdaStructureLine = 0;
    bool InIdaProcedure = false;
    uint64_t ActiveIdaProcedure = 0;
    uint64_t ActiveIdaCodeRun = 0;
    uint64_t PreviousIdaInstruction = 0;
    std::set<uint64_t> Emitted;
    std::vector<IdaPointerRecord> PointerRecords;
    std::vector<IdaDataDirective> IdaDataDirectives;
    std::vector<IdaDataDirective> IdaNumericDwordDirectives;
    std::vector<IdaListingItem> IdaListingItems;
    std::vector<IdaProcedureInstruction> IdaProcedureInstructions;
    std::vector<IdaProcedureInstruction> IdaAllProcedureInstructions;
    std::vector<std::pair<uint64_t, uint64_t>> IdaCollapsedFunctionRanges;
    std::set<uint64_t> IdaDirectTransferStarts;
    std::set<uint64_t> IdaDirectCallStarts;
    std::set<uint64_t> IdaProcedureStarts;
    std::set<uint64_t> IdaNoReturnProcedureStarts;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        // The listing is hundreds of megabytes, but only `jpt_` lines and the
        // short run of `dd offset` continuations can describe this exact
        // switch-table grammar.  Avoid uppercasing every unrelated line.
        if(HaveActiveInlineRvaJumpTableDefinition || containsIdaJumpTableMarker(Line))
        {
            const std::string UpperSwitchLine = upperCopy(Line);
            uint64_t SwitchJump = 0;
            uint64_t SwitchEntryCount = 0;
            uint64_t SwitchReference = 0;
            if(parseIdaInlineRvaJumpTableLoad(
                   UpperSwitchLine, SwitchJump, SwitchEntryCount, SwitchReference))
            {
                IdaInlineRvaJumpTableLoads[SwitchJump][{SwitchEntryCount, SwitchReference}] =
                    LineNumber;
            }
            else if(looksLikeIdaInlineRvaJumpTableLoad(UpperSwitchLine, SwitchJump))
            {
                IdaMalformedInlineRvaJumpTableLoads.insert(SwitchJump);
            }

            IdaInlineRvaJumpTableEntry FirstEntry;
            uint64_t DefinitionJump = 0;
            const bool ExactDefinition = parseIdaInlineRvaJumpTableDefinition(
                UpperSwitchLine, DefinitionJump, FirstEntry);
            uint64_t DefinitionCandidateJump = DefinitionJump;
            const bool DefinitionLike =
                ExactDefinition
                || looksLikeIdaInlineRvaJumpTableDefinition(
                    UpperSwitchLine, DefinitionCandidateJump);
            if(DefinitionLike)
            {
                FinishInlineRvaJumpTableDefinition();
                if(ExactDefinition)
                {
                    FirstEntry.Line = LineNumber;
                    ActiveInlineRvaJumpTableJump = DefinitionJump;
                    ActiveInlineRvaJumpTableDefinition.Line = LineNumber;
                    ActiveInlineRvaJumpTableDefinition.EntryCount = 1;
                    ActiveInlineRvaJumpTableDefinition.Entries.push_back(FirstEntry);
                    HaveActiveInlineRvaJumpTableDefinition = true;
                }
                else
                {
                    IdaInlineRvaJumpTableDefinition MalformedDefinition;
                    MalformedDefinition.Line = LineNumber;
                    MalformedDefinition.Malformed = true;
                    IdaInlineRvaJumpTableDefinitions[DefinitionCandidateJump].push_back(
                        std::move(MalformedDefinition));
                }
            }
            else if(HaveActiveInlineRvaJumpTableDefinition)
            {
                IdaInlineRvaJumpTableEntry Entry;
                if(parseIdaInlineRvaJumpTableContinuation(UpperSwitchLine, Entry))
                {
                    Entry.Line = LineNumber;
                    ++ActiveInlineRvaJumpTableDefinition.EntryCount;
                    if(Entry.Reference
                       != ActiveInlineRvaJumpTableDefinition.Entries.front().Reference)
                    {
                        ActiveInlineRvaJumpTableDefinition.Malformed = true;
                    }
                    if(ActiveInlineRvaJumpTableDefinition.EntryCount
                       <= MaxIdaInlineRvaJumpTableEntries)
                    {
                        ActiveInlineRvaJumpTableDefinition.Entries.push_back(Entry);
                    }
                    else
                    {
                        ActiveInlineRvaJumpTableDefinition.Malformed = true;
                    }
                }
                else
                {
                    if(looksLikeIdaOffsetDword(UpperSwitchLine))
                    {
                        ActiveInlineRvaJumpTableDefinition.Malformed = true;
                    }
                    FinishInlineRvaJumpTableDefinition();
                }
            }
        }

        constexpr std::string_view CollapsedMarker = " BYTES: COLLAPSED FUNCTION";
        const size_t CollapsedPos = Line.find(CollapsedMarker);
        const size_t CollapsedColon = Line.find(':');
        if(CollapsedPos != std::string::npos && CollapsedColon != std::string::npos
           && Line.size() >= CollapsedColon + 9)
        {
            const size_t OpenBracket = Line.rfind('[', CollapsedPos);
            try
            {
                size_t AddressLength = 0;
                size_t SizeLength = 0;
                const uint64_t Address = std::stoull(
                    Line.substr(CollapsedColon + 1, 8), &AddressLength, 16);
                const uint64_t Size =
                    OpenBracket == std::string::npos
                        ? 0
                        : std::stoull(Line.substr(OpenBracket + 1,
                                                  CollapsedPos - OpenBracket - 1),
                                     &SizeLength, 16);
                if(AddressLength == 8 && SizeLength != 0 && Size != 0)
                {
                    IdaCollapsedFunctionRanges.emplace_back(Address, Address + Size);
                    IdaProcedureStarts.insert(Address);
                    addTuple(AnalyzerNamespace, "analyzer_ida_collapsed_function",
                             LineNumber,
                             std::to_string(Address) + "\t" + std::to_string(Size));
                    ++IdaCollapsedFunctionCount;
                }
            }
            catch(const std::exception &)
            {
            }
        }
        const bool IsIdaProcedureStart = containsCaseInsensitive(Line, " proc near")
                                         || containsCaseInsensitive(Line, " proc far");
        const bool IsIdaProcedureEnd = containsCaseInsensitive(Line, " endp");
        if(IsIdaProcedureStart)
        {
            InIdaProcedure = true;
        }
        else if(IsIdaProcedureEnd)
        {
            InIdaProcedure = false;
        }
        // IDA distinguishes a numeric dword from a symbolic pointer in its
        // listing (`dd 400000h` versus `dd offset name`).  Preserve this exact
        // scalar evidence before restricting the rest of this reader to code.
        bool CurrentOffsetDword = false;
        uint64_t CurrentDataVa = 0;
        uint32_t CurrentDataLine = 0;
        std::string CurrentOffsetTarget;
        auto Colon = Line.find(':');
        if(Colon != std::string::npos && Line.size() >= Colon + 1 + 8)
        {
            uint64_t DataVa = 0;
            try
            {
                size_t Pos = 0;
                DataVa = std::stoull(Line.substr(Colon + 1, 8), &Pos, 16);
                if(Pos == 8)
                {
                    if(containsCaseInsensitive(Line, "Attributes: noreturn"))
                    {
                        IdaNoReturnProcedureStarts.insert(DataVa);
                    }
                    // IDA emits wide strings as one or more consecutive
                    // `text "UTF-16LE", ...` directives.  The address on the
                    // following listing line is the exact end of this data.
                    if(HavePendingUtf16Text && DataVa > PendingUtf16TextVa)
                    {
                        const uint64_t Size = DataVa - PendingUtf16TextVa;
                        if(Size <= 4096)
                        {
                            addTuple(AnalyzerNamespace, "analyzer_ida_data_range",
                                     PendingUtf16TextLine,
                                     std::to_string(PendingUtf16TextVa) + "\t"
                                         + std::to_string(Size));
                            ++IdaDataRangeCount;
                        }
                        HavePendingUtf16Text = false;
                    }
                    if(HavePendingIdaStructure && DataVa > PendingIdaStructureVa)
                    {
                        const uint64_t Size = DataVa - PendingIdaStructureVa;
                        if(Size <= 4096)
                        {
                            addTuple(AnalyzerNamespace, "analyzer_ida_data_range",
                                     PendingIdaStructureLine,
                                     std::to_string(PendingIdaStructureVa) + "\t"
                                         + std::to_string(Size));
                            ++IdaDataRangeCount;
                        }
                        HavePendingIdaStructure = false;
                    }
                    CurrentDataVa = DataVa;
                    CurrentDataLine = LineNumber;
                    if(IsIdaProcedureStart)
                    {
                        IdaProcedureStarts.insert(DataVa);
                        ActiveIdaProcedure = DataVa;
                        ActiveIdaCodeRun = 0;
                        PreviousIdaInstruction = 0;
                        addTuple(AnalyzerNamespace, "analyzer_ida_procedure_start",
                                 LineNumber, std::to_string(DataVa));
                        if(IdaNoReturnProcedureStarts.count(DataVa) != 0)
                        {
                            addTuple(AnalyzerNamespace,
                                     "analyzer_ida_noreturn_procedure", LineNumber,
                                     std::to_string(DataVa));
                        }
                    }
                    std::string Rest = Line.substr(Colon + 1 + 8);
                    auto Comment = Rest.find(';');
                    if(Comment != std::string::npos)
                    {
                        Rest.erase(Comment);
                    }
                    std::vector<std::string> ListingTokens;
                    {
                        std::stringstream ListingStream(Rest);
                        std::string ListingToken;
                        while(ListingStream >> ListingToken)
                        {
                            ListingTokens.push_back(ListingToken);
                        }
                    }
                    if(!ListingTokens.empty())
                    {
                        const bool IsIdaStructureStart =
                            ListingTokens.size() >= 3 && !ListingTokens[2].empty()
                            && ListingTokens[2][0] == '<';
                        if(IsIdaStructureStart)
                        {
                            HavePendingIdaStructure = true;
                            PendingIdaStructureVa = DataVa;
                            PendingIdaStructureLine = LineNumber;
                        }
                        auto IsDataToken = [](const std::string &Text) {
                            const std::string Upper = upperCopy(Text);
                            return Upper == "DB" || Upper == "DW" || Upper == "DD"
                                   || Upper == "DQ" || Upper == "DT" || Upper == "ALIGN"
                                   || Upper == "TEXT";
                        };
                        size_t DirectiveIndex = ListingTokens.size();
                        for(size_t I = 0; I < std::min<size_t>(3, ListingTokens.size()); ++I)
                        {
                            if(IsDataToken(ListingTokens[I]))
                            {
                                DirectiveIndex = I;
                                break;
                            }
                        }

                        IdaListingItem Item{DataVa, LineNumber, IdaListingKind::Code, false};
                        if(IsIdaStructureStart)
                        {
                            Item.Kind = IdaListingKind::Data;
                            Item.IsStructure = true;
                        }
                        else if(DirectiveIndex != ListingTokens.size())
                        {
                            Item.Kind = IdaListingKind::Data;
                            Item.IsOffsetDword =
                                upperCopy(ListingTokens[DirectiveIndex]) == "DD"
                                && DirectiveIndex + 1 < ListingTokens.size()
                                && upperCopy(ListingTokens[DirectiveIndex + 1]) == "OFFSET";
                        }
                        else if(ListingTokens.size() == 1
                                && ListingTokens[0].back() == ':')
                        {
                            Item.Kind = IdaListingKind::Label;
                        }
                        else
                        {
                            for(const std::string &ListingToken : ListingTokens)
                            {
                                const std::string Upper = upperCopy(ListingToken);
                                if(Upper == "PROC" || Upper == "ENDP" || Upper == "SEGMENT"
                                   || Upper == "ENDS" || Upper == "ASSUME" || Upper == "ORG"
                                   || Upper == "PUBLIC" || Upper == "EXTRN")
                                {
                                    Item.Kind = IdaListingKind::Barrier;
                                    break;
                                }
                            }
                        }
                        IdaListingItems.push_back(Item);

                        if(InIdaProcedure
                           && (Item.Kind == IdaListingKind::Data
                               || Item.Kind == IdaListingKind::Barrier))
                        {
                            ActiveIdaCodeRun = 0;
                            PreviousIdaInstruction = 0;
                        }

                        // Record genuine IDA instruction lines inside explicit
                        // procedures.  Only instructions outside Ghidra's
                        // primary code section feed code recovery; direct
                        // CALL/JMP lines from every code section are retained
                        // separately for conservative rel32 recovery.
                        if(InIdaProcedure && ActiveIdaProcedure != 0
                           && Item.Kind == IdaListingKind::Code)
                        {
                            const std::string ListingSection = Line.substr(0, Colon);
                            if(AnalyzerCodeSections.count(ListingSection) != 0)
                            {
                                for(size_t I = 0; I < std::min<size_t>(3, ListingTokens.size()); ++I)
                                {
                                    const std::string Mnemonic = upperCopy(ListingTokens[I]);
                                    const bool IsDirectTransfer =
                                        Mnemonic == "CALL" || Mnemonic == "JMP";
                                    if(AnalyzerMnemonicIds.count(Mnemonic) != 0
                                       || IsDirectTransfer)
                                    {
                                        if(ActiveIdaCodeRun == 0
                                           || PreviousIdaInstruction == 0
                                           || DataVa <= PreviousIdaInstruction
                                           || DataVa - PreviousIdaInstruction > 15)
                                        {
                                            ActiveIdaCodeRun = DataVa;
                                        }
                                        IdaAllProcedureInstructions.push_back(
                                            {DataVa, ActiveIdaProcedure, LineNumber,
                                             ActiveIdaCodeRun});
                                        PreviousIdaInstruction = DataVa;
                                        if(IsDirectTransfer)
                                            IdaDirectTransferStarts.insert(DataVa);
                                        if(Mnemonic == "CALL")
                                            IdaDirectCallStarts.insert(DataVa);
                                        if(containsCaseInsensitive(Rest, " offset "))
                                        {
                                            addTuple(AnalyzerNamespace,
                                                     "analyzer_ida_symbolic_instruction",
                                                     LineNumber, std::to_string(DataVa));
                                            ++IdaSymbolicInstructionCount;
                                        }
                                        if(AnalyzerPrimaryCodeSection.empty()
                                           || Line.compare(0, Colon,
                                                           AnalyzerPrimaryCodeSection)
                                                  != 0)
                                        {
                                            IdaProcedureInstructions.push_back(
                                                {DataVa, ActiveIdaProcedure, LineNumber,
                                                 ActiveIdaCodeRun});
                                        }
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    std::stringstream Tokens(Rest);
                    std::string Token;
                    while(Tokens >> Token)
                    {
                        const std::string UpperToken = upperCopy(Token);
                        if(UpperToken == "TEXT"
                           && containsCaseInsensitive(Rest, "\"UTF-16LE\""))
                        {
                            HavePendingUtf16Text = true;
                            PendingUtf16TextVa = DataVa;
                            PendingUtf16TextLine = LineNumber;
                            break;
                        }
                        if(UpperToken == "ALIGN")
                        {
                            std::string Operand;
                            std::getline(Tokens, Operand);
                            uint64_t Alignment = 0;
                            if(parseIdaUnsigned(Operand, Alignment) && Alignment > 0)
                            {
                                const uint64_t Size = (Alignment - (DataVa % Alignment)) % Alignment;
                                if(Size > 0 && Size <= 64)
                                {
                                    IdaDataDirectives.push_back(
                                        {DataVa, Size, LineNumber, false, false, ""});
                                    if(!IdaListingItems.empty()
                                       && IdaListingItems.back().Va == DataVa)
                                    {
                                        IdaListingItems.back().IsAlignment = true;
                                        IdaListingItems.back().Size = Size;
                                    }
                                }
                            }
                            break;
                        }

                        if(UpperToken == "DB")
                        {
                            addTuple(AnalyzerNamespace, "analyzer_ida_db", LineNumber,
                                     std::to_string(DataVa));
                            ++IdaDbCount;
                            std::string Operands;
                            std::getline(Tokens, Operands);
                            const std::string Operand = trimWhitespace(Operands);
                            uint64_t AsciiSize = 0;
                            if(parseIdaTerminatedAsciiSize(Operand, AsciiSize))
                            {
                                addTuple(AnalyzerNamespace, "analyzer_string_range",
                                         LineNumber,
                                         std::to_string(DataVa) + "\t"
                                             + std::to_string(DataVa + AsciiSize));
                                ++IdaAsciiStringCount;
                            }
                            uint64_t Value = 0;
                            // Only a single numeric byte is evidence here.
                            // Strings, DUP expressions and symbolic operands
                            // deliberately do not qualify.
                            if(Operand.find(',') == std::string::npos
                               && parseIdaUnsigned(Operand, Value) && Value <= 0xff)
                            {
                                AnalyzerIdaByteData.insert(DataVa);
                                addTuple(AnalyzerNamespace, "analyzer_ida_numeric_byte",
                                         LineNumber, std::to_string(DataVa));
                                IdaDataDirectives.push_back(
                                    {DataVa, 1, LineNumber, false, false, ""});
                                ++IdaByteCount;
                            }
                            break;
                        }

                        if(UpperToken == "DD" || UpperToken == "DQ" || UpperToken == "DT")
                        {
                            std::streampos OperandPosition = Tokens.tellg();
                            std::string Operands;
                            std::getline(Tokens, Operands);
                            uint64_t FloatCount = 0;
                            if(parseIdaFloatOperands(Operands, FloatCount)
                               && !IdaListingItems.empty()
                               && IdaListingItems.back().Va == DataVa)
                            {
                                IdaListingItems.back().IsFloat = true;
                            }
                            Tokens.clear();
                            Tokens.seekg(OperandPosition);
                        }

                        if(UpperToken != "DD")
                        {
                            continue;
                        }

                        std::string Operands;
                        std::getline(Tokens, Operands);
                        const uint64_t DwordCount = countIdaDwordOperands(Operands);
                        const std::string OperandText = trimWhitespace(Operands);
                        const std::string UpperOperandText = upperCopy(OperandText);
                        CurrentOffsetDword = UpperOperandText.rfind("OFFSET ", 0) == 0;
                        if(CurrentOffsetDword)
                        {
                            CurrentOffsetTarget = trimWhitespace(OperandText.substr(7));
                            addTuple(AnalyzerNamespace, "analyzer_ida_offset_dword",
                                     LineNumber, std::to_string(DataVa));
                            ++IdaOffsetDwordCount;
                        }
                        if(DwordCount > 0)
                        {
                            const uint64_t Size = DwordCount * 4;
                            addTuple(AnalyzerNamespace, "analyzer_ida_dword_range",
                                     LineNumber, std::to_string(DataVa) + "\t"
                                         + std::to_string(Size));
                            ++IdaDwordRangeCount;
                            IdaDataDirectives.push_back({DataVa, Size, LineNumber, true,
                                                         CurrentOffsetDword,
                                                         CurrentOffsetTarget});
                        }
                        std::stringstream OperandStream(Operands);
                        std::string Operand;
                        std::vector<uint64_t> Values;
                        while(std::getline(OperandStream, Operand, ','))
                        {
                            uint64_t Value = 0;
                            if(!parseIdaUnsigned(Operand, Value))
                            {
                                Values.clear();
                                break;
                            }
                            Values.push_back(Value);
                        }

                        if(!Values.empty())
                        {
                            IdaNumericDwordDirectives.push_back(
                                {DataVa, Values.size() * 4, LineNumber, true, false, ""});
                        }

                        if(Values.size() > 1)
                        {
                            bool ConstantDelta = Values.size() >= 3;
                            uint64_t Delta = 0;
                            if(ConstantDelta)
                            {
                                Delta = Values[1] - Values[0];
                                ConstantDelta = Delta != 0;
                                for(size_t I = 2; I < Values.size() && ConstantDelta; ++I)
                                {
                                    ConstantDelta = Values[I] - Values[I - 1] == Delta;
                                }
                            }

                            auto IsPrintable = [](uint64_t Byte) {
                                return 0x20 <= Byte && Byte <= 0x7e;
                            };
                            for(size_t I = 0; I < Values.size(); ++I)
                            {
                                const uint64_t Value = Values[I];
                                const uint64_t B0 = Value & 0xff;
                                const uint64_t B1 = (Value >> 8) & 0xff;
                                const uint64_t B2 = (Value >> 16) & 0xff;
                                const uint64_t B3 = (Value >> 24) & 0xff;
                                const bool AsciiFragment = IsPrintable(B0) && IsPrintable(B1)
                                                           && IsPrintable(B2)
                                                           && IsPrintable(B3);
                                const bool WideFragment = IsPrintable(B0) && B1 == 0
                                                          && IsPrintable(B2) && B3 == 0;
                                bool LengthPrefixedTag = false;
                                if(I > 0 && I + 1 < Values.size()
                                   && (Value & 0xffff) == 0x8000)
                                {
                                    const uint64_t Next = Values[I + 1];
                                    const uint64_t Length = Next & 0xff;
                                    LengthPrefixedTag = 1 <= Length && Length <= 31
                                                        && IsPrintable((Next >> 8) & 0xff)
                                                        && IsPrintable((Next >> 16) & 0xff)
                                                        && IsPrintable((Next >> 24) & 0xff);
                                }
                                if(AsciiFragment || WideFragment || LengthPrefixedTag
                                   || ConstantDelta)
                                {
                                    addTuple(
                                        AnalyzerNamespace,
                                        "analyzer_ida_numeric_table_scalar_candidate",
                                        LineNumber,
                                        std::to_string(DataVa + I * 4) + "\t4");
                                    ++IdaNumericTableScalarCount;
                                }
                            }
                        }

                        if(Values.size() > 1 && HavePreviousOffsetDword
                           && PreviousOffsetDwordVa + 4 == DataVa)
                        {
                            const uint64_t RecordSize = 4 + Values.size() * 4;
                            addTuple(AnalyzerNamespace, "analyzer_ida_pointer_record",
                                     PreviousOffsetDwordLine,
                                     std::to_string(PreviousOffsetDwordVa) + "\t"
                                         + std::to_string(RecordSize));
                            addTuple(AnalyzerNamespace, "analyzer_ida_pointer_record_tail",
                                     LineNumber,
                                     std::to_string(DataVa) + "\t"
                                         + std::to_string(Values.size() * 4));
                            PointerRecords.push_back({PreviousOffsetDwordVa, RecordSize,
                                                      PreviousOffsetDwordLine,
                                                      PreviousOffsetDwordTarget});
                            ++PointerRecordCount;
                            ++PointerRecordTailCount;
                        }
                        else if(Values.size() == 1)
                        {
                            const std::string Scalar = trimWhitespace(Operands);
                            if(Scalar.size() <= 1
                               || (Scalar.back() != 'h' && Scalar.back() != 'H'))
                            {
                                break;
                            }
                            addTuple(AnalyzerNamespace, "analyzer_ida_scalar", LineNumber,
                                     std::to_string(DataVa) + "\t4");
                            addTuple(AnalyzerNamespace, "analyzer_ida_numeric", LineNumber,
                                     std::to_string(DataVa) + "\t" + std::to_string(Values[0])
                                         + "\t4");
                            ++ScalarCount;
                        }
                        break;
                    }
                }
            }
            catch(const std::exception &)
            {
            }
        }
        HavePreviousOffsetDword = CurrentOffsetDword;
        PreviousOffsetDwordVa = CurrentDataVa;
        PreviousOffsetDwordLine = CurrentDataLine;
        PreviousOffsetDwordTarget = CurrentOffsetTarget;

        if(IsIdaProcedureEnd)
        {
            ActiveIdaProcedure = 0;
            ActiveIdaCodeRun = 0;
            PreviousIdaInstruction = 0;
        }

        constexpr size_t PrefixSize = 6;
        constexpr size_t AddressSize = 8;
        if(Line.size() <= PrefixSize + AddressSize
           || !containsCaseInsensitive(Line.substr(0, PrefixSize), ".text:"))
        {
            continue;
        }

        uint64_t Va = 0;
        try
        {
            size_t Pos = 0;
            Va = std::stoull(Line.substr(PrefixSize, AddressSize), &Pos, 16);
            if(Pos != AddressSize)
            {
                continue;
            }
        }
        catch(const std::exception &)
        {
            continue;
        }

        const AnalyzerInstruction *Instruction = findAnalyzerInstruction(Va);
        if(Instruction == nullptr || Emitted.count(Va) != 0)
        {
            continue;
        }

        std::string Rest = Line.substr(PrefixSize + AddressSize);
        auto Begin = Rest.find_first_not_of(" \t");
        if(Begin == std::string::npos)
        {
            continue;
        }
        auto End = Rest.find_first_of(" \t", Begin);
        std::string Mnemonic = upperCopy(Rest.substr(Begin, End - Begin));
        const auto MnemonicIt = AnalyzerMnemonicIds.find(Mnemonic);
        if(MnemonicIt == AnalyzerMnemonicIds.end()
           || MnemonicIt->second != Instruction->MnemonicId)
        {
            continue;
        }

        addTuple(AnalyzerNamespace, "analyzer_exact_instruction", LineNumber,
                 std::to_string(Va) + "\t" + std::to_string(Instruction->Size));
        ++ExactCount;
        if(InIdaProcedure)
        {
            addTuple(AnalyzerNamespace, "analyzer_ida_function_instruction", LineNumber,
                     std::to_string(Va) + "\t" + std::to_string(Instruction->Size));
            ++IdaFunctionExactCount;
        }
        if(Instruction->InFunction)
        {
            addTuple(AnalyzerNamespace, "analyzer_consensus_instruction", LineNumber,
                     std::to_string(Va) + "\t" + std::to_string(Instruction->Size));
            ++Count;
        }
        Emitted.insert(Va);
    }

    // Turn each individual IDA data directive into an exact half-open range.
    // An explicit ALIGN already carries its computed size; every other item
    // ends at the next distinct listing address.  Never bridge a section/order
    // reset or an unusually large listing gap.
    std::sort(IdaCollapsedFunctionRanges.begin(), IdaCollapsedFunctionRanges.end());
    std::set<std::pair<uint64_t, uint64_t>> ExactDataItems;
    for(size_t I = 0; I < IdaListingItems.size(); ++I)
    {
        const auto &Item = IdaListingItems[I];
        if(Item.Kind != IdaListingKind::Data)
        {
            continue;
        }
        uint64_t Size = Item.Size;
        if(Size == 0)
        {
            size_t J = I + 1;
            while(J < IdaListingItems.size()
                  && IdaListingItems[J].Va == Item.Va)
            {
                ++J;
            }
            if(J == IdaListingItems.size() || IdaListingItems[J].Va <= Item.Va)
            {
                continue;
            }
            Size = IdaListingItems[J].Va - Item.Va;
        }
        auto Collapsed = std::upper_bound(
            IdaCollapsedFunctionRanges.begin(), IdaCollapsedFunctionRanges.end(),
            Item.Va, [](uint64_t Address, const auto &Range) {
                return Address < Range.first;
            });
        if(Collapsed != IdaCollapsedFunctionRanges.begin())
        {
            const auto &Previous = *std::prev(Collapsed);
            if(Previous.first <= Item.Va && Item.Va < Previous.second)
            {
                continue;
            }
        }
        if(Collapsed != IdaCollapsedFunctionRanges.end()
           && Collapsed->first < Item.Va + Size)
        {
            Size = Collapsed->first - Item.Va;
        }
        if(Size == 0 || Size > 4096
           || !ExactDataItems.emplace(Item.Va, Size).second)
        {
            continue;
        }
        addTuple(AnalyzerNamespace, "analyzer_ida_exact_data_item", Item.Line,
                 std::to_string(Item.Va) + "\t" + std::to_string(Size));
        ++IdaExactDataItemCount;
    }

    // Infer instruction widths from consecutive IDA instruction starts only
    // within the same declared procedure.  The x86 architectural 15-byte
    // maximum also rejects procedure chunks and listing gaps.
    for(size_t I = 0; I + 1 < IdaProcedureInstructions.size(); ++I)
    {
        const auto &Instruction = IdaProcedureInstructions[I];
        const auto &Next = IdaProcedureInstructions[I + 1];
        if(Instruction.Procedure == Next.Procedure && Instruction.Va < Next.Va
           && Next.Va - Instruction.Va <= 15)
        {
            addTuple(AnalyzerNamespace, "analyzer_ida_linear_instruction",
                     Instruction.Line,
                     std::to_string(Instruction.Va) + "\t"
                         + std::to_string(Next.Va - Instruction.Va));
            ++IdaLinearInstructionCount;
        }
    }

    // A five-byte IDA CALL/JMP inside a declared procedure can be validated
    // later against the original E8/E9 bytes without affecting interval
    // selection or code/data classification.
    for(size_t I = 0; I + 1 < IdaAllProcedureInstructions.size(); ++I)
    {
        const auto &Instruction = IdaAllProcedureInstructions[I];
        const auto &Next = IdaAllProcedureInstructions[I + 1];
        if(Instruction.Procedure == Next.Procedure && Next.Va - Instruction.Va == 5
           && IdaDirectTransferStarts.count(Instruction.Va) != 0)
        {
            addTuple(AnalyzerNamespace, "analyzer_ida_rel32_instruction",
                     Instruction.Line, std::to_string(Instruction.Va) + "\t5");
            ++IdaRel32InstructionCount;
            addTuple(AnalyzerNamespace, "analyzer_ida_rel32_code_run",
                     Instruction.Line,
                     std::to_string(Instruction.RunBegin) + "\t"
                         + std::to_string(Instruction.Va + 5) + "\t"
                         + std::to_string(Instruction.Va));
            ++IdaRel32CodeRunCount;
            if(IdaDirectCallStarts.count(Instruction.Va) != 0)
            {
                addTuple(AnalyzerNamespace,
                         "analyzer_ida_direct_call_fallthrough", Instruction.Line,
                         std::to_string(Instruction.Va) + "\t"
                             + std::to_string(Next.Va));
                ++IdaCallFallthroughCount;
            }
        }
    }

    uint64_t IdaBoundedCodeIslandCount = 0;
    for(size_t I = 0; I < IdaListingItems.size(); ++I)
    {
        if(IdaListingItems[I].Kind != IdaListingKind::Data
           || !IdaListingItems[I].IsOffsetDword)
        {
            continue;
        }

        bool SawCode = false;
        bool AnalyzerDisagrees = true;
        uint64_t Begin = 0;
        for(size_t J = I + 1; J < IdaListingItems.size(); ++J)
        {
            const auto &Item = IdaListingItems[J];
            if(Item.Kind == IdaListingKind::Label)
            {
                continue;
            }
            if(Item.Kind == IdaListingKind::Barrier)
            {
                break;
            }
            if(Item.Kind == IdaListingKind::Code)
            {
                if(!SawCode)
                {
                    Begin = Item.Va;
                    SawCode = true;
                }
                if(findAnalyzerInstruction(Item.Va) != nullptr)
                {
                    AnalyzerDisagrees = false;
                }
                continue;
            }

            if(SawCode && AnalyzerDisagrees && Item.Va > Begin && Item.Va - Begin <= 32)
            {
                addTuple(AnalyzerNamespace, "analyzer_ida_data_range",
                         IdaListingItems[I].Line,
                         std::to_string(Begin) + "\t" + std::to_string(Item.Va - Begin));
                ++IdaDataRangeCount;
                ++IdaBoundedCodeIslandCount;
            }
            break;
        }
    }

    // A run of two or more explicit IDA data directives, bounded by the next
    // code/procedure item, is stronger evidence than a single `dd offset`.
    // Keep the rule conservative: Ghidra must not report any instruction start
    // inside the exact address range.  This preserves embedded PE/Delphi data
    // records whose bytes otherwise form a plausible instruction stream.
    std::vector<uint64_t> AnalyzerInstructionVas;
    AnalyzerInstructionVas.reserve(AnalyzerInstructions.size());
    for(const auto &Entry : AnalyzerInstructions)
    {
        AnalyzerInstructionVas.push_back(Entry.Va);
    }

    uint64_t IdaFloatRunCount = 0;
    uint64_t IdaAlignedFloatIslandCount = 0;
    for(size_t I = 0; I < IdaListingItems.size();)
    {
        if(!IdaListingItems[I].IsFloat)
        {
            ++I;
            continue;
        }
        const uint64_t Begin = IdaListingItems[I].Va;
        const uint32_t SourceLine = IdaListingItems[I].Line;
        size_t J = I + 1;
        while(J < IdaListingItems.size())
        {
            if(IdaListingItems[J].Kind == IdaListingKind::Label
               || IdaListingItems[J].IsFloat)
            {
                ++J;
                continue;
            }
            break;
        }
        if(J < IdaListingItems.size())
        {
            uint64_t End = IdaListingItems[J].Va;
            const auto Procedure = IdaProcedureStarts.upper_bound(Begin);
            if(Procedure != IdaProcedureStarts.end())
            {
                End = std::min(End, *Procedure);
            }
            if(End <= Begin || End - Begin > 4096)
            {
                I = std::max(J, I + 1);
                continue;
            }
            addTuple(AnalyzerNamespace, "analyzer_ida_float_run", SourceLine,
                     std::to_string(Begin) + "\t"
                         + std::to_string(End - Begin));
            ++IdaFloatRunCount;

            // IDA may place alignment bytes directly before a floating-point
            // constant pool.  Preserve the combined island only when the two
            // analyzers also agree that one function ends immediately before
            // it and the next function begins immediately after it.
            size_t PreviousIndex = I;
            while(PreviousIndex != 0
                  && IdaListingItems[PreviousIndex - 1].Kind == IdaListingKind::Label)
            {
                --PreviousIndex;
            }
            if(PreviousIndex != 0)
            {
                const auto &Alignment = IdaListingItems[PreviousIndex - 1];
                const uint64_t IslandBegin = Alignment.Va;
                if(Alignment.IsAlignment && Alignment.Size != 0
                   && IslandBegin + Alignment.Size == Begin
                   && IdaProcedureStarts.count(End) != 0)
                {
                    const auto FirstInside = std::lower_bound(
                        AnalyzerInstructions.begin(), AnalyzerInstructions.end(), IslandBegin,
                        [](const AnalyzerInstruction &Instruction, uint64_t Address) {
                            return Instruction.Va < Address;
                        });
                    const bool NoInstructionInside =
                        FirstInside == AnalyzerInstructions.end() || FirstInside->Va >= End;
                    const bool PreviousFunctionEnds =
                        FirstInside != AnalyzerInstructions.begin()
                        && std::prev(FirstInside)->InFunction
                        && std::prev(FirstInside)->Va + std::prev(FirstInside)->Size
                               == IslandBegin;
                    const auto *NextFunction = findAnalyzerInstruction(End);
                    if(NoInstructionInside && PreviousFunctionEnds && NextFunction != nullptr
                       && NextFunction->InFunction && Alignment.Size == 1
                       && End - Begin == 8)
                    {
                        addTuple(AnalyzerNamespace, "analyzer_ida_aligned_double_block",
                                 SourceLine, std::to_string(IslandBegin));
                        ++IdaAlignedFloatIslandCount;
                    }
                }
            }
        }
        I = std::max(J, I + 1);
    }

    // IDA structure instances are explicit data objects.  Preserve only the
    // immediately following ALIGN bytes as structure padding; unrelated code
    // alignment remains untouched.
    for(size_t I = 0; I < IdaListingItems.size(); ++I)
    {
        if(!IdaListingItems[I].IsStructure)
        {
            continue;
        }
        size_t J = I + 1;
        while(J < IdaListingItems.size() && IdaListingItems[J].Kind == IdaListingKind::Label)
        {
            ++J;
        }
        if(J < IdaListingItems.size() && IdaListingItems[J].IsAlignment
           && IdaListingItems[J].Size != 0)
        {
            addTuple(AnalyzerNamespace, "analyzer_ida_structure_padding",
                     IdaListingItems[J].Line,
                     std::to_string(IdaListingItems[J].Va) + "\t"
                         + std::to_string(IdaListingItems[J].Size));
            ++IdaStructurePaddingCount;
        }
    }

    // A numeric DD run immediately followed by one final numeric DWORD and a
    // procedure boundary is a complete analyzer-described data record.  Keep
    // the tail as data even when its four bytes happen to decode as x86.  This
    // uses only IDA's directive and procedure structure; no compiler byte
    // signature or image address is involved.
    std::sort(IdaNumericDwordDirectives.begin(), IdaNumericDwordDirectives.end(),
              [](const IdaDataDirective &Lhs, const IdaDataDirective &Rhs) {
                  return Lhs.Va < Rhs.Va;
              });
    for(size_t I = 0; I + 1 < IdaNumericDwordDirectives.size(); ++I)
    {
        const auto &Run = IdaNumericDwordDirectives[I];
        const auto &Tail = IdaNumericDwordDirectives[I + 1];
        if(Run.Size >= 8 && Tail.Size == 4 && Run.Va + Run.Size == Tail.Va
           && IdaProcedureStarts.count(Tail.Va + Tail.Size) != 0)
        {
            addTuple(AnalyzerNamespace, "analyzer_ida_numeric_run_tail", Tail.Line,
                     std::to_string(Tail.Va));
            ++IdaNumericRunTailCount;
        }
    }

    // Two adjacent `dd offset` fields followed by an exact numeric byte form
    // the header of a nested/continued data object, not an instruction
    // stream.  Precompute those rare record starts so a single linear scan of
    // the IDA listing can extend them to the end of their local data run.
    auto SortedIdaDataDirectives = IdaDataDirectives;
    std::sort(SortedIdaDataDirectives.begin(), SortedIdaDataDirectives.end(),
              [](const IdaDataDirective &Lhs, const IdaDataDirective &Rhs) {
                  return Lhs.Va < Rhs.Va;
              });
    std::vector<std::pair<uint64_t, uint32_t>> ExtendablePointerRecords;
    for(size_t I = 0; I + 2 < SortedIdaDataDirectives.size(); ++I)
    {
        const auto &Head = SortedIdaDataDirectives[I];
        const auto &Body = SortedIdaDataDirectives[I + 1];
        const auto &Next = SortedIdaDataDirectives[I + 2];
        if(Head.IsDword && Head.IsOffset && Head.Size == 4 && Body.IsDword
           && Body.IsOffset && Body.Size == 4 && Body.Va == Head.Va + Head.Size
           && !Next.IsDword && Next.Size == 1 && Next.Va == Body.Va + Body.Size)
        {
            ExtendablePointerRecords.emplace_back(Head.Va, Head.Line);
        }
    }
    std::sort(ExtendablePointerRecords.begin(), ExtendablePointerRecords.end());

    uint64_t IdaDataRunCount = 0;
    uint64_t IdaExplicitDataRunCount = 0;
    uint64_t IdaConsensusDataRunCount = 0;
    uint64_t IdaExtendedPointerRecordCount = 0;
    for(size_t I = 0; I < IdaListingItems.size();)
    {
        if(IdaListingItems[I].Kind != IdaListingKind::Data)
        {
            ++I;
            continue;
        }

        const uint64_t Begin = IdaListingItems[I].Va;
        const uint32_t SourceLine = IdaListingItems[I].Line;
        bool PreviousIsBarrier = false;
        for(size_t K = I; K > 0; --K)
        {
            const auto &Previous = IdaListingItems[K - 1];
            if(Previous.Kind == IdaListingKind::Label)
            {
                continue;
            }
            PreviousIsBarrier = Previous.Kind == IdaListingKind::Barrier;
            break;
        }
        uint64_t PreviousDataVa = std::numeric_limits<uint64_t>::max();
        uint64_t PreviousScalarVa = std::numeric_limits<uint64_t>::max();
        size_t DistinctDataItems = 0;
        size_t DistinctScalarItems = 0;
        bool HasOffsetDword = false;
        size_t J = I;
        while(J < IdaListingItems.size())
        {
            const auto &Item = IdaListingItems[J];
            if(Item.Kind == IdaListingKind::Label)
            {
                ++J;
                continue;
            }
            if(Item.Kind != IdaListingKind::Data)
            {
                break;
            }
            if(Item.Va != PreviousDataVa)
            {
                ++DistinctDataItems;
                PreviousDataVa = Item.Va;
            }
            if(!Item.IsAlignment && Item.Va != PreviousScalarVa)
            {
                ++DistinctScalarItems;
                PreviousScalarVa = Item.Va;
            }
            HasOffsetDword = HasOffsetDword || Item.IsOffsetDword;
            ++J;
        }

        if(DistinctDataItems >= 2 && J < IdaListingItems.size())
        {
            const uint64_t End = IdaListingItems[J].Va;
            if(End > Begin)
            {
                auto Record = std::lower_bound(
                    ExtendablePointerRecords.begin(), ExtendablePointerRecords.end(),
                    std::make_pair(End, uint32_t(0)));
                if(Record != ExtendablePointerRecords.begin())
                {
                    --Record;
                    if(Record->first >= Begin && End - Record->first <= 64)
                    {
                        addTuple(AnalyzerNamespace, "analyzer_ida_data_range", Record->second,
                                 std::to_string(Record->first) + "\t"
                                     + std::to_string(End - Record->first));
                        ++IdaDataRangeCount;
                        ++IdaExtendedPointerRecordCount;
                    }
                }

                if(End - Begin <= 4096)
                {
                    ++IdaDataRunCount;
                    addTuple(AnalyzerNamespace, "analyzer_ida_explicit_data_run",
                             SourceLine,
                             std::to_string(Begin) + "\t"
                                 + std::to_string(End - Begin));
                    ++IdaExplicitDataRunCount;
                    if(DistinctScalarItems >= 2)
                    {
                        addTuple(AnalyzerNamespace,
                                 "analyzer_ida_multi_scalar_data_run", SourceLine,
                                 std::to_string(Begin) + "\t"
                                     + std::to_string(End - Begin));
                    }
                    const auto Instruction =
                        std::lower_bound(AnalyzerInstructionVas.begin(),
                                         AnalyzerInstructionVas.end(), Begin);
                    if(PreviousIsBarrier && IdaListingItems[J].Kind == IdaListingKind::Barrier
                       && HasOffsetDword
                       && (Instruction == AnalyzerInstructionVas.end() || *Instruction >= End))
                    {
                        addTuple(AnalyzerNamespace, "analyzer_ida_data_range", SourceLine,
                                 std::to_string(Begin) + "\t"
                                     + std::to_string(End - Begin));
                        ++IdaDataRangeCount;
                        ++IdaConsensusDataRunCount;
                    }
                }
            }
        }
        I = std::max(J, I + 1);
    }

    std::sort(PointerRecords.begin(), PointerRecords.end(),
              [](const IdaPointerRecord &Lhs, const IdaPointerRecord &Rhs) {
                  return Lhs.Va < Rhs.Va;
              });
    FinishInlineRvaJumpTableDefinition();
    for(const auto &[Jump, Loads] : IdaInlineRvaJumpTableLoads)
    {
        const auto Definitions = IdaInlineRvaJumpTableDefinitions.find(Jump);
        bool Accepted = IdaMalformedInlineRvaJumpTableLoads.count(Jump) == 0
                        && Loads.size() == 1
                        && Definitions != IdaInlineRvaJumpTableDefinitions.end()
                        && Definitions->second.size() == 1;
        if(Accepted)
        {
            const auto &[Load, LoadLine] = *Loads.begin();
            const auto &[LoadEntryCount, LoadReference] = Load;
            const auto &Definition = Definitions->second.front();
            Accepted = !Definition.Malformed && LoadEntryCount != 0
                       && LoadEntryCount <= MaxIdaInlineRvaJumpTableEntries
                       && Definition.EntryCount == LoadEntryCount
                       && Definition.Entries.size() == LoadEntryCount;
            if(Accepted)
            {
                for(const auto &Entry : Definition.Entries)
                {
                    if(Entry.Reference != LoadReference)
                    {
                        Accepted = false;
                        break;
                    }
                }
            }
            if(Accepted)
            {
                for(size_t Index = 0; Index < Definition.Entries.size(); ++Index)
                {
                    const auto &Entry = Definition.Entries[Index];
                    addTuple(
                        AnalyzerNamespace,
                        "analyzer_ida_inline_rva_jump_table_entry", Entry.Line,
                        std::to_string(Jump) + "\t" + std::to_string(Index) + "\t"
                            + std::to_string(LoadEntryCount) + "\t"
                            + std::to_string(LoadReference) + "\t"
                            + std::to_string(Entry.Destination));
                    ++IdaInlineRvaJumpTableEntryCount;
                }
                ++IdaInlineRvaJumpTableCount;
                (void)LoadLine;
            }
        }
        if(!Accepted)
        {
            ++IdaRejectedInlineRvaJumpTableCount;
        }
    }

    std::set<uint64_t> KnownPointerRecordVas;
    for(const auto &Record : PointerRecords)
    {
        KnownPointerRecordVas.insert(Record.Va);
    }
    for(size_t I = 1; I < PointerRecords.size(); ++I)
    {
        const auto &Previous = PointerRecords[I - 1];
        const auto &Current = PointerRecords[I];
        const uint64_t Stride = Previous.Size;
        const uint64_t Gap = Current.Va - Previous.Va;
        if(Stride == 0 || Stride > 64 || Gap <= Stride || Gap > Stride * 4
           || Gap % Stride != 0 || Previous.Target != Current.Target)
        {
            continue;
        }

        for(uint64_t Va = Previous.Va + Stride; Va < Current.Va; Va += Stride)
        {
            if(!KnownPointerRecordVas.insert(Va).second)
            {
                continue;
            }
            addTuple(AnalyzerNamespace, "analyzer_ida_pointer_record", Previous.Line,
                     std::to_string(Va) + "\t" + std::to_string(Stride));
            ++InferredPointerRecordCount;
        }
    }

    std::sort(IdaDataDirectives.begin(), IdaDataDirectives.end(),
              [](const IdaDataDirective &Lhs, const IdaDataDirective &Rhs) {
                  return Lhs.Va < Rhs.Va;
              });
    for(size_t I = 0; I < IdaDataDirectives.size();)
    {
        if(!IdaDataDirectives[I].IsOffset)
        {
            ++I;
            continue;
        }

        size_t J = I + 1;
        uint64_t RunEnd = IdaDataDirectives[I].Va + IdaDataDirectives[I].Size;
        std::vector<size_t> OffsetIndexes = {I};
        while(J < IdaDataDirectives.size() && IdaDataDirectives[J].Va == RunEnd)
        {
            if(IdaDataDirectives[J].IsOffset)
            {
                OffsetIndexes.push_back(J);
            }
            RunEnd += IdaDataDirectives[J].Size;
            ++J;
        }

        if(OffsetIndexes.size() >= 2)
        {
            const uint64_t RunStart = IdaDataDirectives[OffsetIndexes[0]].Va;
            const uint64_t Stride =
                IdaDataDirectives[OffsetIndexes[1]].Va - IdaDataDirectives[OffsetIndexes[0]].Va;
            bool Regular = Stride >= 8 && Stride <= 64 && RunEnd > RunStart + Stride;
            for(size_t Index : OffsetIndexes)
            {
                if((IdaDataDirectives[Index].Va - RunStart) % Stride != 0)
                {
                    Regular = false;
                    break;
                }
            }
            if(Regular)
            {
                for(uint64_t Va = RunStart; Va + Stride <= RunEnd; Va += Stride)
                {
                    if(!KnownPointerRecordVas.insert(Va).second)
                    {
                        continue;
                    }
                    addTuple(AnalyzerNamespace, "analyzer_ida_pointer_record",
                             IdaDataDirectives[OffsetIndexes[0]].Line,
                             std::to_string(Va) + "\t" + std::to_string(Stride));
                    ++InferredPointerRecordCount;
                }
            }
        }

        I = std::max(J, I + 1);
    }

    // analyzer_ghidra_instruction is only queried by rules driven by IDA DB,
    // numeric-scalar, or offset facts.  Large x64 listings can contain tens of
    // millions of Ghidra instructions while providing none of those IDA
    // facts.  In that case materializing the relation cannot affect the fixed
    // point and only consumes memory.  Preserve the complete relation whenever
    // any of its driving IDA facts exists.
    const bool NeedsGhidraInstructions =
        IdaDbCount != 0 || ScalarCount != 0 || IdaNumericTableScalarCount != 0
        || IdaOffsetDwordCount != 0;
    uint64_t GhidraInstructionCount = 0;
    if(NeedsGhidraInstructions)
    {
        for(const AnalyzerInstruction &Instruction : AnalyzerInstructions)
        {
            addTuple(AnalyzerNamespace, "analyzer_ghidra_instruction", LineNumber,
                     std::to_string(Instruction.Va) + "\t"
                         + std::to_string(Instruction.Size));
            ++GhidraInstructionCount;
        }
    }
    std::cerr << "Loaded analyzer Ghidra instructions into Datalog: "
              << GhidraInstructionCount << "\n";
    std::cerr << "Loaded Ghidra/IDA consensus function instructions: " << Count << "\n";
    std::cerr << "Loaded Ghidra/IDA exact instructions: " << ExactCount << "\n";
    std::cerr << "Loaded exact instructions inside IDA procedures: "
              << IdaFunctionExactCount << "\n";
    std::cerr << "Loaded IDA linear procedure instructions: "
              << IdaLinearInstructionCount << "\n";
    std::cerr << "Loaded IDA direct rel32 instruction candidates: "
              << IdaRel32InstructionCount << "\n";
    std::cerr << "Loaded IDA direct-call fallthrough candidates: "
              << IdaCallFallthroughCount << "\n";
    std::cerr << "Loaded IDA direct rel32 code runs: " << IdaRel32CodeRunCount << "\n";
    std::cerr << "Loaded IDA symbolic instruction candidates: "
              << IdaSymbolicInstructionCount << "\n";
    std::cerr << "Loaded IDA DWORD ranges: " << IdaDwordRangeCount << "\n";
    std::cerr << "Loaded exact IDA data items: " << IdaExactDataItemCount << "\n";
    std::cerr << "Loaded exact IDA inline RVA jump tables: "
              << IdaInlineRvaJumpTableCount << "\n";
    std::cerr << "Loaded exact IDA inline RVA jump table entries: "
              << IdaInlineRvaJumpTableEntryCount << "\n";
    std::cerr << "Rejected IDA inline RVA jump tables: "
              << IdaRejectedInlineRvaJumpTableCount << "\n";
    std::cerr << "Loaded IDA collapsed functions: " << IdaCollapsedFunctionCount << "\n";
    std::cerr << "Loaded IDA numeric data-run tails: " << IdaNumericRunTailCount << "\n";
    std::cerr << "Loaded IDA structure padding ranges: " << IdaStructurePaddingCount << "\n";
    std::cerr << "Loaded IDA numeric dwords: " << ScalarCount << "\n";
    std::cerr << "Loaded IDA numeric-table scalar candidates: "
              << IdaNumericTableScalarCount << "\n";
    std::cerr << "Loaded IDA offset dwords: " << IdaOffsetDwordCount << "\n";
    std::cerr << "Loaded IDA numeric bytes: " << IdaByteCount << "\n";
    std::cerr << "Loaded IDA terminated ASCII strings: " << IdaAsciiStringCount << "\n";
    std::cerr << "Loaded IDA data directive ranges: " << IdaDataRangeCount << "\n";
    std::cerr << "Loaded IDA DB directives: " << IdaDbCount << "\n";
    std::cerr << "Loaded bounded IDA/Ghidra-disputed code islands: "
              << IdaBoundedCodeIslandCount << "\n";
    std::cerr << "Loaded IDA data runs: " << IdaDataRunCount << "\n";
    std::cerr << "Loaded IDA floating-point runs: " << IdaFloatRunCount << "\n";
    std::cerr << "Loaded analyzer-bounded aligned floating-point islands: "
              << IdaAlignedFloatIslandCount << "\n";
    std::cerr << "Loaded explicit IDA data runs: " << IdaExplicitDataRunCount << "\n";
    std::cerr << "Loaded IDA/Ghidra consensus data runs: " << IdaConsensusDataRunCount
              << "\n";
    std::cerr << "Loaded extended IDA pointer records: " << IdaExtendedPointerRecordCount
              << "\n";
    std::cerr << "Loaded IDA pointer records: " << PointerRecordCount << "\n";
    std::cerr << "Loaded inferred IDA pointer records: " << InferredPointerRecordCount << "\n";
    std::cerr << "Loaded IDA pointer-record tails: " << PointerRecordTailCount << "\n";
}

void HintsLoader::readAnalyzerDataUnits(const std::string &FileName)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find analyzer data units file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    if(!std::getline(Stream, Line))
    {
        return;
    }
    auto Header = parseHeader(Line);

    uint32_t LineNumber = 1;
    uint64_t ScalarCount = 0;
    uint64_t ByteRunScalarCount = 0;
    uint64_t AlignmentCount = 0;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        if(Line.empty())
        {
            continue;
        }
        auto Row = splitTab(Line);
        std::string VaText;
        std::string SizeText;
        std::string Section;
        std::string Type;
        uint64_t Va = 0;
        uint64_t Size = 0;
        if(!getField(Header, Row, "va", VaText) || !getField(Header, Row, "size", SizeText)
           || !getField(Header, Row, "section", Section)
           || !getField(Header, Row, "data_type", Type) || !parseUnsigned(VaText, Va)
           || !parseUnsigned(SizeText, Size) || Size == 0)
        {
            continue;
        }

        // Keep exact analyzer alignment extents isolated from the general
        // analyzer_data_block relation.  The late PC-relative geometry repair
        // uses these facts only to preserve bytes between independently
        // decoded CodeBlocks; feeding them into code inference would change
        // the fixed point for every alignment run in executable sections.
        std::string Bytes;
        if(Type == "Alignment"
           && getField(Header, Row, "bytes", Bytes)
           && Size <= std::numeric_limits<size_t>::max() / 2
           && Bytes.size() == static_cast<size_t>(Size) * 2
           && std::all_of(Bytes.begin(), Bytes.end(), [](unsigned char C) {
                  return std::isxdigit(C) != 0;
              }))
        {
            const uint64_t FillByte =
                std::stoull(Bytes.substr(0, 2), nullptr, 16);
            bool Uniform = true;
            for(size_t Offset = 2; Offset < Bytes.size(); Offset += 2)
                Uniform = Uniform
                    && std::stoull(Bytes.substr(Offset, 2), nullptr, 16)
                           == FillByte;
            if(Uniform)
            {
                addTuple(
                    AnalyzerNamespace, "analyzer_alignment_data", LineNumber,
                    std::to_string(Va) + "\t" + std::to_string(Size) + "\t"
                        + Section + "\t" + std::to_string(FillByte));
                ++AlignmentCount;
            }
        }

        // Exact pointer-sized scalar evidence is used only as anti-symbol
        // evidence. Datalog will apply the architecture pointer-size filter.
        if(isScalarAntiSymbolType(Type) && (Size == 4 || Size == 8) && Section != ".rsrc")
        {
            addTuple(AnalyzerNamespace, "analyzer_scalar_data", LineNumber,
                     std::to_string(Va) + "\t" + std::to_string(Size));
            ++ScalarCount;
        }

        // Ghidra sometimes types only the first byte of a small constant
        // table.  If IDA independently rendered every byte across a pointer
        // width as numeric DB (rather than DD OFFSET), the in-image integer
        // formed by those bytes is a scalar, not a pointer.  Emit both common
        // pointer widths; Datalog selects the width of the current ISA.
        if(isScalarAntiSymbolType(Type) && (Size == 1 || Size == 2)
           && Section != ".rsrc")
        {
            for(uint64_t Width : {uint64_t(4), uint64_t(8)})
            {
                bool CompleteRun = true;
                for(uint64_t Offset = 0; Offset < Width; ++Offset)
                {
                    if(AnalyzerIdaByteData.count(Va + Offset) == 0)
                    {
                        CompleteRun = false;
                        break;
                    }
                }
                if(CompleteRun)
                {
                    addTuple(AnalyzerNamespace, "analyzer_ida_scalar", LineNumber,
                             std::to_string(Va) + "\t" + std::to_string(Width));
                    ++ByteRunScalarCount;
                }
            }
        }
    }
    std::cerr << "Loaded analyzer scalar anti-symbol slots: " << ScalarCount << "\n";
    std::cerr << "Loaded Ghidra/IDA byte-run scalar slots: " << ByteRunScalarCount << "\n";
    std::cerr << "Loaded analyzer alignment data spans: " << AlignmentCount << "\n";
}

void HintsLoader::readAnalyzerStructuredData(const std::string &FileName)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find analyzer structured data file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    if(!std::getline(Stream, Line))
    {
        return;
    }
    auto Header = parseHeader(Line);
    uint32_t LineNumber = 1;
    uint64_t Count = 0;
    uint64_t StringCount = 0;
    uint64_t ImageBaseOffsetCount = 0;
    uint64_t DelayImportPointerCount = 0;
    std::string ParentType;
    std::string ParentSection;
    bool HaveParent = false;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        if(Line.empty())
        {
            continue;
        }
        auto Row = splitTab(Line);
        std::string VaText, SizeText, Section, Type, ComponentPath, DepthText, IsComponent;
        std::string ValueText;
        uint64_t Va = 0, Size = 0, Depth = 0, Value = 0;
        if(!getField(Header, Row, "va", VaText) || !getField(Header, Row, "size", SizeText)
           || !getField(Header, Row, "section", Section)
           || !getField(Header, Row, "data_type", Type)
           || !getField(Header, Row, "component_path", ComponentPath)
           || !getField(Header, Row, "component_depth", DepthText)
           || !getField(Header, Row, "is_component", IsComponent)
           || !parseUnsigned(VaText, Va) || !parseUnsigned(SizeText, Size)
           || !parseUnsigned(DepthText, Depth) || Size == 0)
        {
            continue;
        }
        if(((Type == "ImageBaseOffset32" && Size == 4)
            || (Type == "ImageBaseOffset64" && Size == 8))
           && getField(Header, Row, "value", ValueText) && parseHexUnsigned(ValueText, Value))
        {
            addTuple(AnalyzerNamespace, "analyzer_image_base_offset", LineNumber,
                     std::to_string(Va) + "\t" + std::to_string(Value) + "\t"
                         + std::to_string(Size));
            ++ImageBaseOffsetCount;
        }
        if(Type == "pointer32" && Size == 4 && Section == ".didata" && Depth == 0
           && IsComponent == "False" && getField(Header, Row, "value", ValueText)
           && parseHexUnsigned(ValueText, Value))
        {
            addTuple(AnalyzerNamespace, "analyzer_delay_import_pointer", LineNumber,
                     std::to_string(Va) + "\t" + std::to_string(Value));
            ++DelayImportPointerCount;
        }
        if(Depth == 0 && IsComponent == "False")
        {
            ParentType = Type;
            ParentSection = Section;
            HaveParent = true;
            // PE delay-import names are WORD-aligned, variable-sized records.
            // Their analyzer data units provide exact record starts, while the
            // end of the final record may include section padding.  Export only
            // starts here: the next start naturally terminates each preceding
            // record without inventing a boundary after the final name.
            if(Section == ".didata"
               && (Type == "TerminatedCString"
                   || Type.rfind("IMAGE_IMPORT_BY_NAME_", 0) == 0))
            {
                addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                         std::to_string(Va) + "\t" + std::to_string(Size)
                             + "\tdelay-import-name-start\t" + Section);
                ++Count;
            }
            // Ghidra models PE32+ UNWIND_INFO, including its optional handler
            // or chained RUNTIME_FUNCTION payload, as one exact top-level
            // record.  Publish that extent so ImageBaseOffset32 components are
            // trusted only inside structurally identified unwind metadata.
            if(Section == ".rdata" && Type == "PEx64_UnwindInfo")
            {
                addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                         std::to_string(Va) + "\t" + std::to_string(Size)
                             + "\tpe-unwind-info\t" + Section);
                ++Count;
            }
            if(Section == ".rdata"
               && (Type == "RTTIBaseClassDescriptor"
                   || Type == "RTTICompleteObjectLocator"))
            {
                addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                         std::to_string(Va) + "\t" + std::to_string(Size)
                             + "\tpe-rtti-record\t" + Section);
                ++Count;
            }
            if(Section == ".rdata" && Type == "ImgDelayDescr")
            {
                addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                         std::to_string(Va) + "\t" + std::to_string(Size)
                             + "\tpe-delay-import-descriptor\t" + Section);
                ++Count;
            }
            if(Section == ".rdata" && Type == "ImageBaseOffset64" && Size == 8)
            {
                addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                         std::to_string(Va) + "\t" + std::to_string(Size)
                             + "\tpe-image-base-offset64\t" + Section);
                ++Count;
            }
            // Different analyzer versions use either the concrete
            // TerminatedCString name or the generic `string` name for the
            // same object.  In both cases the start is strong evidence for
            // resolving raw in-image dwords that point at the string.
            if(isAnalyzerStringType(Type) && Section != ".rsrc")
            {
                addTuple(AnalyzerNamespace, "analyzer_string_range", LineNumber,
                         std::to_string(Va) + "\t" + std::to_string(Va + Size));
                if(isAnalyzerWideStringType(Type))
                {
                    addTuple(AnalyzerNamespace, "analyzer_wide_string_range", LineNumber,
                             std::to_string(Va) + "\t" + std::to_string(Va + Size)
                                 + "\t" + Section);
                }
                // A typed analyzer string is also exact block-kind evidence.
                // In PE files produced by Delphi, literal pools can live in
                // executable sections and their bytes frequently decode as a
                // plausible instruction stream.  Preserve the analyzer's
                // explicit data unit so code inference cannot consume it.
                addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                         std::to_string(Va) + "\t" + std::to_string(Size)
                             + "\tstring\t" + Section);
                ++StringCount;
            }
            if(Type == "undefined4" && Size == 4 && Section == ".data")
            {
                addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                         std::to_string(Va) + "\t" + std::to_string(Size)
                             + "\tstructured-field\t" + Section);
                ++Count;
            }
        }
        else if(HaveParent && IsComponent == "True" && ParentSection == Section && Size == 4
                && Section != ".rsrc"
                && ((Depth == 1 && ParentType == "FuncInfo" && ComponentPath == "maxState"
                     && Type == "__ehstate_t")
                    || ((ComponentPath == "tryHigh" || endsWith(ComponentPath, ".tryHigh"))
                        && Type == "__ehstate_t")
                    || (ComponentPath == "[0].action" && Type == "action *")
                    || (ComponentPath == "[1].toState" && Type == "__ehstate_t")))
        {
            addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                     std::to_string(Va) + "\t" + std::to_string(Size)
                         + "\tstructured-field\t" + Section);
            ++Count;
        }
        else if(HaveParent && ParentType == "PEx64_UnwindInfo"
                && ParentSection == ".rdata" && Section == ParentSection
                && IsComponent == "True" && Depth == 1 && Size == 1
                && Type == "ulong[0]" && ComponentPath == "ExceptionData")
        {
            // Ghidra represents the zero-length language-specific tail by a
            // one-byte marker immediately after ExceptionHandler.  The PE
            // bytes, not this synthetic size, determine whether the following
            // DWORD is an image RVA; publish only the exact start here.
            addTuple(AnalyzerNamespace, "analyzer_data_block", LineNumber,
                     std::to_string(Va) + "\t1\tpe-unwind-exception-data\t"
                         + Section);
            ++Count;
        }
    }
    std::cerr << "Loaded analyzer structured field blocks: " << Count << "\n";
    std::cerr << "Loaded analyzer terminated string ranges: " << StringCount << "\n";
    std::cerr << "Loaded analyzer image-base offsets: " << ImageBaseOffsetCount << "\n";
    std::cerr << "Loaded analyzer delay-import pointers: " << DelayImportPointerCount << "\n";
}

void HintsLoader::readAnalyzerPtrSlots(const std::string &FileName)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find analyzer pointer slots file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    if(!std::getline(Stream, Line))
    {
        return;
    }
    auto Header = parseHeader(Line);

    uint32_t LineNumber = 1;
    uint64_t Count = 0;
    uint64_t DefinedDataCount = 0;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        if(Line.empty())
        {
            continue;
        }
        auto Row = splitTab(Line);
        std::string SlotText;
        std::string TargetText;
        std::string WidthText;
        std::string Source;
        std::string RefType;
        std::string FunctionEntry;
        std::string BytesText;
        std::string Section;
        uint64_t Slot = 0;
        uint64_t Target = 0;
        uint64_t Width = 0;
        uint64_t EncodedTarget = 0;
        if(!getField(Header, Row, "slot_va", SlotText)
           || !getField(Header, Row, "target_va", TargetText)
           || !getField(Header, Row, "width", WidthText)
           || !getField(Header, Row, "source", Source)
           || !getField(Header, Row, "ref_type", RefType)
           || !getField(Header, Row, "function_entry", FunctionEntry)
           || !getField(Header, Row, "section", Section)
           || !getField(Header, Row, "bytes", BytesText)
           || !parseUnsigned(SlotText, Slot) || !parseUnsigned(TargetText, Target)
           || !parseUnsigned(WidthText, Width) || Width == 0
           || !parseLittleEndianHexValue(BytesText, Width, EncodedTarget))
        {
            continue;
        }

        // Keep only pointer values physically stored at the reported address.
        // Ghidra also reports DATA xrefs from instructions outside recognized
        // functions; their instruction bytes do not encode Target at Slot and
        // must not become address_in_data facts.
        if(!FunctionEntry.empty() || EncodedTarget != Target)
        {
            continue;
        }

        if(RefType == "DATA")
        {
            addTuple(AnalyzerNamespace, "analyzer_pointer_slot", LineNumber,
                     std::to_string(Slot) + "\t" + std::to_string(Target) + "\t"
                         + std::to_string(Width));
            addTuple(AnalyzerNamespace, "analyzer_pointer_slot_section", LineNumber,
                     std::to_string(Slot) + "\t" + std::to_string(Target) + "\t"
                         + std::to_string(Width) + "\t" + Section);
            ++Count;
        }
        else if(Source == "defined_data")
        {
            addTuple(AnalyzerNamespace,
                     "analyzer_defined_data_pointer_slot_section", LineNumber,
                     std::to_string(Slot) + "\t" + std::to_string(Target) + "\t"
                         + std::to_string(Width) + "\t" + Section);
            ++DefinedDataCount;
        }
    }
    std::cerr << "Loaded analyzer pointer slots: " << Count << "\n";
    std::cerr << "Loaded analyzer defined-data pointer candidates: "
              << DefinedDataCount << "\n";
}

void HintsLoader::readAnalyzerXrefs(const std::string &FileName)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find analyzer xrefs file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    if(!std::getline(Stream, Line))
    {
        return;
    }
    auto Header = parseHeader(Line);

    uint32_t LineNumber = 1;
    uint64_t Count = 0;
    uint64_t StrongCount = 0;
    uint64_t DataXrefCount = 0;
    uint64_t ImmediateAddressCount = 0;
    uint64_t DataObjectAddressCount = 0;
    uint64_t ComputedJumpCount = 0;
    uint64_t AbsoluteOperandCount = 0;
    uint64_t Rel32OperandCount = 0;
    uint64_t PcRelativeOperandCount = 0;
    uint64_t ConditionalBranchCount = 0;
    uint64_t JneCount = 0;
    std::vector<std::pair<uint64_t, uint64_t>> PcRelTargetInstructions;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        if(Line.empty())
        {
            continue;
        }
        auto Row = splitTab(Line);
        std::string FromText;
        std::string TargetText;
        std::string RefType;
        std::string FromKind;
        std::string ToSection;
        std::string InstructionSizeText;
        std::string InstructionBytes;
        uint64_t From = 0;
        uint64_t Target = 0;
        if(!getField(Header, Row, "from_va", FromText)
           || !getField(Header, Row, "to_va", TargetText)
           || !getField(Header, Row, "ref_type", RefType)
           || !getField(Header, Row, "from_kind", FromKind)
           || !getField(Header, Row, "to_section", ToSection)
           || !parseUnsigned(FromText, From) || !parseUnsigned(TargetText, Target))
        {
            continue;
        }

        // A 32-bit PUSH immediate whose operand is the address of the target
        // takes the address of an object; it does not read a pointer stored at
        // that target.  Keep this evidence separate so printable four-byte
        // objects are not mistaken for pointers merely because their bytes
        // happen to form an in-image address.
        uint64_t InstructionSize = 0;
        uint64_t Immediate = 0;
        if(FromKind == "code" && RefType == "DATA"
           && getField(Header, Row, "instr_size", InstructionSizeText)
           && getField(Header, Row, "instr_bytes", InstructionBytes)
           && parseUnsigned(InstructionSizeText, InstructionSize) && InstructionSize == 5
           && InstructionBytes.size() == 10 && InstructionBytes.substr(0, 2) == "68"
           && parseLittleEndianHexValue(InstructionBytes.substr(2), 4, Immediate)
           && Immediate == Target)
        {
            addTuple(AnalyzerNamespace, "analyzer_immediate_address", LineNumber,
                     std::to_string(Target));
            ++ImmediateAddressCount;
        }

        // On x86-64 both direct branches and RIP-relative memory operands
        // store a signed disp32 relative to the next instruction.  The xref,
        // exact instruction extent, and one unique matching DWORD together
        // identify the operand bytes without depending on textual syntax or
        // an architecture-specific hardcoded opcode list.  A late PE64 pass
        // rechecks these bytes against the input image before using the fact.
        if(FromKind == "code"
           && getField(Header, Row, "instr_size", InstructionSizeText)
           && getField(Header, Row, "instr_bytes", InstructionBytes)
           && parseUnsigned(InstructionSizeText, InstructionSize)
           && InstructionSize >= 4 && InstructionSize <= 15
           && InstructionBytes.size() == InstructionSize * 2
           && From + InstructionSize <= static_cast<uint64_t>(INT64_MAX)
           && Target <= static_cast<uint64_t>(INT64_MAX))
        {
            const int64_t Displacement = static_cast<int64_t>(Target)
                                       - static_cast<int64_t>(From + InstructionSize);
            if(Displacement >= INT32_MIN && Displacement <= INT32_MAX)
            {
                const uint32_t Encoded = static_cast<uint32_t>(
                    static_cast<int32_t>(Displacement));
                size_t MatchOffset = 0;
                size_t MatchCount = 0;
                for(size_t Offset = 0; Offset + 4 <= InstructionSize; ++Offset)
                {
                    uint64_t Value = 0;
                    if(parseLittleEndianHexValue(InstructionBytes.substr(Offset * 2, 8),
                                                 4, Value)
                       && static_cast<uint32_t>(Value) == Encoded)
                    {
                        MatchOffset = Offset;
                        ++MatchCount;
                    }
                }
                if(MatchCount == 1)
                {
                    std::string Kind = "data";
                    uint64_t ConditionalOpcode = 0;
                    const std::string UpperBytes = upperCopy(InstructionBytes);
                    if(RefType.find("CALL") != std::string::npos
                       && InstructionSize == 5 && MatchOffset == 1
                       && UpperBytes.rfind("E8", 0) == 0)
                        Kind = "call";
                    else if(RefType.find("JUMP") != std::string::npos)
                    {
                        if(InstructionSize == 6 && MatchOffset == 2
                           && UpperBytes.rfind("0F", 0) == 0
                           && parseLittleEndianHexValue(
                               InstructionBytes.substr(2, 2), 1,
                               ConditionalOpcode)
                           && ConditionalOpcode >= 0x80
                           && ConditionalOpcode <= 0x8f)
                            Kind = "jcc32";
                        else if(InstructionSize == 5 && MatchOffset == 1
                                && UpperBytes.rfind("E9", 0) == 0)
                            Kind = "jump";
                    }
                    addTuple(AnalyzerNamespace, "analyzer_pcrel_operand", LineNumber,
                             std::to_string(From + MatchOffset) + "\t"
                                 + std::to_string(Target) + "\t"
                                 + std::to_string(From) + "\t"
                                 + std::to_string(InstructionSize) + "\t" + Kind);
                    ++PcRelativeOperandCount;
                    if((Kind == "call" || Kind == "jump" || Kind == "jcc32"))
                    {
                        if(const AnalyzerInstruction *TargetInstruction =
                               findAnalyzerInstruction(Target))
                            PcRelTargetInstructions.emplace_back(
                                Target, TargetInstruction->Size);
                    }
                    if(Kind == "jcc32")
                    {
                        const AnalyzerInstruction *Instruction =
                            findAnalyzerInstruction(From);
                        const uint64_t Owner = Instruction
                            ? Instruction->FunctionEntry
                            : 0;
                        addTuple(AnalyzerNamespace, "analyzer_conditional_branch",
                                 LineNumber,
                                 std::to_string(From) + "\t"
                                     + std::to_string(InstructionSize) + "\t"
                                     + std::to_string(From + MatchOffset) + "\t4\t"
                                     + std::to_string(Target) + "\t"
                                     + std::to_string(ConditionalOpcode) + "\t"
                                     + std::to_string(Owner));
                        ++ConditionalBranchCount;
                        if(ConditionalOpcode == 0x85)
                            ++JneCount;
                    }
                }
            }
        }

        // A short Jcc carries a signed disp8 rather than a disp32.  Preserve
        // the same exact xref/bytes/next-instruction proof used above, with a
        // distinct kind so downstream recovery retains the one-byte width.
        if(FromKind == "code" && RefType.find("JUMP") != std::string::npos
           && getField(Header, Row, "instr_size", InstructionSizeText)
           && getField(Header, Row, "instr_bytes", InstructionBytes)
           && parseUnsigned(InstructionSizeText, InstructionSize) && InstructionSize == 2
           && InstructionBytes.size() == 4
           && From + InstructionSize <= static_cast<uint64_t>(INT64_MAX)
           && Target <= static_cast<uint64_t>(INT64_MAX))
        {
            const int64_t Displacement = static_cast<int64_t>(Target)
                                       - static_cast<int64_t>(From + InstructionSize);
            uint64_t Opcode = 0;
            uint64_t Encoded = 0;
            if(parseLittleEndianHexValue(InstructionBytes.substr(0, 2), 1, Opcode)
               && Opcode >= 0x70 && Opcode <= 0x7f
               && Displacement >= INT8_MIN && Displacement <= INT8_MAX
               && parseLittleEndianHexValue(InstructionBytes.substr(2), 1, Encoded)
               && static_cast<uint8_t>(Encoded)
                      == static_cast<uint8_t>(static_cast<int8_t>(Displacement)))
            {
                addTuple(AnalyzerNamespace, "analyzer_pcrel_operand", LineNumber,
                         std::to_string(From + 1) + "\t" + std::to_string(Target) + "\t"
                             + std::to_string(From) + "\t2\tjcc8");
                ++PcRelativeOperandCount;
                const AnalyzerInstruction *Instruction =
                    findAnalyzerInstruction(From);
                const uint64_t Owner = Instruction
                    ? Instruction->FunctionEntry
                    : 0;
                addTuple(AnalyzerNamespace, "analyzer_conditional_branch", LineNumber,
                         std::to_string(From) + "\t2\t"
                             + std::to_string(From + 1) + "\t1\t"
                             + std::to_string(Target) + "\t"
                             + std::to_string(Opcode) + "\t"
                             + std::to_string(Owner));
                ++ConditionalBranchCount;
                if(Opcode == 0x75)
                    ++JneCount;
                if(const AnalyzerInstruction *TargetInstruction =
                       findAnalyzerInstruction(Target))
                    PcRelTargetInstructions.emplace_back(
                        Target, TargetInstruction->Size);
            }
        }

        if(FromKind == "code" && ToSection == ".text" && RefType == "DATA")
        {
            addTuple(AnalyzerNamespace, "analyzer_data_xref", LineNumber,
                     std::to_string(From) + "\t" + std::to_string(Target));
            ++DataXrefCount;
        }
        if(FromKind == "data" && RefType == "DATA")
        {
            addTuple(AnalyzerNamespace, "analyzer_data_object_address", LineNumber,
                     std::to_string(Target));
            ++DataObjectAddressCount;
        }
        if(FromKind == "code"
           && (RefType == "READ" || RefType == "WRITE" || RefType == "PARAM")
           && getField(Header, Row, "instr_bytes", InstructionBytes)
           && InstructionBytes.size() >= 8 && Target <= 0xffffffffULL)
        {
            size_t MatchOffset = 0;
            size_t MatchCount = 0;
            for(size_t Offset = 0; Offset + 8 <= InstructionBytes.size(); Offset += 2)
            {
                uint64_t Value = 0;
                if(parseLittleEndianHexValue(InstructionBytes.substr(Offset, 8), 4, Value)
                   && Value == Target)
                {
                    MatchOffset = Offset / 2;
                    ++MatchCount;
                }
            }
            if(MatchCount == 1)
            {
                addTuple(AnalyzerNamespace, "analyzer_absolute_operand", LineNumber,
                         std::to_string(From + MatchOffset) + "\t"
                             + std::to_string(Target));
                ++AbsoluteOperandCount;
            }
        }
        if(FromKind == "code" && ToSection == ".text"
           && getField(Header, Row, "instr_size", InstructionSizeText)
           && getField(Header, Row, "instr_bytes", InstructionBytes)
           && parseUnsigned(InstructionSizeText, InstructionSize) && InstructionSize == 5
           && InstructionBytes.size() == 10
           && (InstructionBytes.substr(0, 2) == "E8"
               || InstructionBytes.substr(0, 2) == "E9"))
        {
            uint64_t RawDisplacement = 0;
            if(parseLittleEndianHexValue(InstructionBytes.substr(2), 4, RawDisplacement))
            {
                const int64_t Displacement =
                    static_cast<int64_t>(static_cast<int32_t>(RawDisplacement));
                const uint64_t DecodedTarget =
                    static_cast<uint64_t>(static_cast<int64_t>(From + 5) + Displacement);
                if(DecodedTarget == Target)
                {
                    addTuple(AnalyzerNamespace, "analyzer_rel32_operand", LineNumber,
                             std::to_string(From + 1) + "\t" + std::to_string(Target)
                                 + "\t"
                                 + (InstructionBytes.substr(0, 2) == "E8" ? "call"
                                                                            : "jump"));
                    ++Rel32OperandCount;
                }
            }
        }
        if(FromKind == "code" && ToSection == ".text" && RefType == "COMPUTED_JUMP")
        {
            addTuple(AnalyzerNamespace, "analyzer_computed_jump_target", LineNumber,
                     std::to_string(From) + "\t" + std::to_string(Target));
            ++ComputedJumpCount;
        }

        if(FromKind != "code" || ToSection != ".text" || !isCodeFlowRefType(RefType))
        {
            continue;
        }

        addTuple(AnalyzerNamespace, "analyzer_flow_target", LineNumber, std::to_string(Target));
        if(isStrongCodeFlowRefType(RefType))
        {
            addTuple(AnalyzerNamespace, "analyzer_strong_flow_target", LineNumber,
                     std::to_string(Target));
            ++StrongCount;
        }
        ++Count;
    }
    std::cerr << "Loaded analyzer flow targets: " << Count << "\n";
    std::cerr << "Loaded analyzer strong flow targets: " << StrongCount << "\n";
    std::cerr << "Loaded analyzer data xrefs: " << DataXrefCount << "\n";
    std::cerr << "Loaded analyzer immediate addresses: " << ImmediateAddressCount << "\n";
    std::cerr << "Loaded analyzer data object addresses: " << DataObjectAddressCount << "\n";
    std::cerr << "Loaded analyzer computed jump targets: " << ComputedJumpCount << "\n";
    std::cerr << "Loaded analyzer absolute operands: " << AbsoluteOperandCount << "\n";
    std::cerr << "Loaded analyzer rel32 operands: " << Rel32OperandCount << "\n";
    std::cerr << "Loaded analyzer PC-relative operands: "
              << PcRelativeOperandCount << "\n";
    std::cerr << "Loaded analyzer conditional branches: "
              << ConditionalBranchCount << "\n";
    std::cerr << "Loaded analyzer JNE branches: " << JneCount << "\n";
    std::sort(PcRelTargetInstructions.begin(), PcRelTargetInstructions.end());
    PcRelTargetInstructions.erase(
        std::unique(PcRelTargetInstructions.begin(),
                    PcRelTargetInstructions.end()),
        PcRelTargetInstructions.end());
    for(const auto &[Target, Size] : PcRelTargetInstructions)
        addTuple(AnalyzerNamespace, "analyzer_pcrel_target_instruction",
                 LineNumber, std::to_string(Target) + "\t"
                     + std::to_string(Size));
    std::cerr << "Loaded analyzer PC-relative target instructions: "
              << PcRelTargetInstructions.size() << "\n";
    addTuple(AnalyzerNamespace, "analyzer_pcrel_input_summary", LineNumber,
             std::to_string(PcRelativeOperandCount) + "\t"
                 + std::to_string(ConditionalBranchCount) + "\t"
                 + std::to_string(JneCount));
}

void HintsLoader::readAnalyzerImports(const std::string &FileName)
{
    std::ifstream Stream(FileName);
    if(!Stream)
    {
        std::cerr << "ERROR: could not find analyzer imports file `" << FileName << "'\n";
        return;
    }

    std::string Line;
    if(!std::getline(Stream, Line))
    {
        return;
    }
    const auto Header = parseHeader(Line);
    struct ImportEvidence
    {
        uint64_t Iat = 0;
        bool HasIat = false;
        std::set<uint64_t> CodeReferences;
        uint32_t LineNumber = 0;
    };
    std::map<std::string, ImportEvidence> Evidence;
    uint32_t LineNumber = 1;
    while(std::getline(Stream, Line))
    {
        ++LineNumber;
        if(Line.empty())
        {
            continue;
        }
        const auto Row = splitTab(Line);
        std::string Library, Symbol, External, FromText, RefType, FromKind;
        uint64_t From = 0;
        if(!getField(Header, Row, "library", Library)
           || !getField(Header, Row, "symbol", Symbol)
           || !getField(Header, Row, "external_address", External)
           || !getField(Header, Row, "ref_from_va", FromText)
           || !getField(Header, Row, "ref_type", RefType)
           || !getField(Header, Row, "from_kind", FromKind)
           || !parseUnsigned(FromText, From))
        {
            continue;
        }
        ImportEvidence &Item = Evidence[Library + "\t" + Symbol + "\t" + External];
        if(Item.LineNumber == 0)
        {
            Item.LineNumber = LineNumber;
        }
        if(FromKind == "data" && RefType == "DATA")
        {
            Item.Iat = From;
            Item.HasIat = true;
        }
        else if(FromKind == "code" && isCodeFlowRefType(RefType))
        {
            Item.CodeReferences.insert(From);
        }
    }

    uint64_t Count = 0;
    for(const auto &[Key, Item] : Evidence)
    {
        if(Item.HasIat && Item.CodeReferences.size() >= 8)
        {
            addTuple(AnalyzerNamespace, "analyzer_heavily_referenced_import_iat",
                     Item.LineNumber, std::to_string(Item.Iat));
            ++Count;
        }
    }
    std::cerr << "Loaded heavily referenced analyzer IAT slots: " << Count << "\n";
}

void HintsLoader::insert(souffle::SouffleProgram &Program, const std::string &Namespace,
                         bool Consume)
{
    auto NamespaceIt = HintsTable.find(Namespace);
    if(NamespaceIt == HintsTable.end())
    {
        return;
    }

    for(auto &[RelationName, Hints] : NamespaceIt->second)
    {
        souffle::Relation *Relation = Program.getRelation(RelationName);
        if(!Relation)
        {
            // This evidence is consumed only by IA32 register-call rules.
            // Souffle removes the input relation from an X64 program, so this
            // is an intentional architecture suppression rather than a stale
            // loader/schema mismatch.  Every other absent relation remains a
            // warning below.
            if(RelationName == "analyzer_heavily_referenced_import_iat")
            {
                if(!Hints.empty())
                {
                    std::cerr << "INFO: suppressed " << Hints.size()
                              << " X86-only analyzer IAT hints for this program\n";
                }
                if(Consume)
                {
                    decltype(Hints)().swap(Hints);
                }
                continue;
            }
            if(!Hints.empty())
            {
                std::cerr << "WARNING: ignoring " << Hints.size()
                          << " hints for unknown relation " << RelationName
                          << " (first input line " << Hints.front().first << ")\n";
            }
            if(Consume)
            {
                decltype(Hints)().swap(Hints);
            }
            continue;
        }

        for(const auto &[LineNumber, Hint] : Hints)
        {
            if(!DatalogIO::insertTuple(Hint, Program, Relation))
            {
                std::cerr << "WARNING: ignoring hint in line " << LineNumber << ": bad format"
                          << std::endl;
            }

        }
        if(Consume)
        {
            // Release the relation in one operation.  Erasing individual
            // vector elements would turn loading a large analyzer export into
            // quadratic work.
            decltype(Hints)().swap(Hints);
        }
    }

    // For the common single-module case, the tuples have now been copied into
    // the Souffle relations and keeping their textual representation merely
    // doubles the peak memory used by large analyzer exports.
    if(Consume)
    {
        HintsTable.erase(NamespaceIt);
    }
}

void HintsLoader::releaseAnalyzerScratch()
{
    decltype(AnalyzerInstructions)().swap(AnalyzerInstructions);
    decltype(AnalyzerMnemonicIds)().swap(AnalyzerMnemonicIds);
    decltype(AnalyzerCodeSections)().swap(AnalyzerCodeSections);
    decltype(AnalyzerPrimaryCodeSection)().swap(AnalyzerPrimaryCodeSection);
    decltype(AnalyzerIdaByteData)().swap(AnalyzerIdaByteData);
}
