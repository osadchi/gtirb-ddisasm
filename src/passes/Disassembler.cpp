//===- Disassembler.cpp -----------------------------------------*- C++ -*-===//
//
//  Copyright (C) 2019-2023 GrammaTech, Inc.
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

#include "Disassembler.h"
#include "BlockIntervalQuery.h"
#include "PeCodeOperands.h"
#include "PeControlEntryRecovery.h"
#include "PeRel32DataEncoding.h"
#include "PeIdaTrace.h"
#include "PeInlineRvaTables.h"
#include "SymbolicExpressionIntervals.h"
#include "PeEhMetadata.h"
#include "PeRttiMetadata.h"
#include "PeThrowMetadata.h"
#include "PeUnwindMetadata.h"

#include <boost/uuid/uuid_generators.hpp>
#include <capstone/capstone.h>
#include <array>
#include <chrono>
#include <initializer_list>
#include <iostream>
#include <limits>
#include <map>
#include <optional>
#include <regex>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

#include "../AuxDataSchema.h"
#include "../gtirb-decoder/Relations.h"

using ImmOp = int64_t;
using IndirectOp = relations::IndirectOp;

class TransformStageTimer
{
public:
    explicit TransformStageTimer(std::string StageName, std::optional<size_t> TupleCount = {})
        : Name(std::move(StageName)), Start(std::chrono::steady_clock::now())
    {
        std::cerr << "TRANSFORM_STAGE_BEGIN " << Name;
        if(TupleCount)
        {
            std::cerr << " tuples=" << *TupleCount;
        }
        std::cerr << "\n";
    }

    ~TransformStageTimer()
    {
        const auto Elapsed = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - Start);
        std::cerr << "TRANSFORM_STAGE_END " << Name << " [" << Elapsed.count() << "ms]\n";
    }

private:
    std::string Name;
    std::chrono::steady_clock::time_point Start;
};

souffle::tuple &operator>>(souffle::tuple &t, gtirb::Addr &ea)
{
    uint64_t x;
    t >> x;
    ea = gtirb::Addr(x);
    return t;
}

souffle::tuple &operator>>(souffle::tuple &t, uint8_t &byte)
{
    int64_t x;
    t >> x;
    assert(x >= 0);
    assert(x < 256);
    byte = static_cast<uint8_t>(x);
    return t;
}

struct DecodedInstruction
{
    std::map<uint64_t, std::variant<ImmOp, IndirectOp>> Operands;
    uint64_t immediateOffset;
    uint64_t displacementOffset;
};

std::map<gtirb::Addr, DecodedInstruction> recoverInstructions(souffle::SouffleProgram &Program,
                                                              std::set<gtirb::Addr> &Code)
{
    std::map<uint64_t, ImmOp> Immediates;
    for(auto &Output : *Program.getRelation("op_immediate"))
    {
        uint64_t OperandCode, Size;
        ImmOp Immediate;
        Output >> OperandCode >> Immediate >> Size;
        Immediates[OperandCode] = Immediate;
    };
    std::map<uint64_t, IndirectOp> Indirects;
    for(auto &Output : *Program.getRelation("op_indirect"))
    {
        uint64_t OperandCode, Size;
        IndirectOp Indirect;
        Output >> OperandCode >> Indirect.Reg1 >> Indirect.Reg2 >> Indirect.Reg3 >> Indirect.Mult
            >> Indirect.Disp >> Size;
        Indirects[OperandCode] = Indirect;
    };

    std::map<gtirb::Addr, DecodedInstruction> Insns;
    for(auto &Output : *Program.getRelation("instruction"))
    {
        gtirb::Addr EA;
        Output >> EA;

        // Don't bother recovering instructions that aren't considered code.
        if(Code.count(EA) == 0)
        {
            continue;
        }

        DecodedInstruction Insn;
        uint64_t Size;
        std::string Prefix, Opcode;
        Output >> Size >> Prefix >> Opcode;

        for(size_t i = 1; i <= 4; i++)
        {
            uint64_t OperandIndex;
            Output >> OperandIndex;
            auto FoundImmediate = Immediates.find(OperandIndex);
            if(FoundImmediate != Immediates.end())
                Insn.Operands[i] = FoundImmediate->second;
            else
            {
                auto FoundIndirect = Indirects.find(OperandIndex);
                if(FoundIndirect != Indirects.end())
                    Insn.Operands[i] = FoundIndirect->second;
            }
        }
        Output >> Insn.immediateOffset >> Insn.displacementOffset;
        Insns[EA] = Insn;
    }
    return Insns;
}

struct CodeInBlock
{
    CodeInBlock(souffle::tuple &tuple)
    {
        assert(tuple.size() == 2);
        tuple >> EA >> BlockAddress;
    };

    gtirb::Addr EA{0};
    gtirb::Addr BlockAddress{0};
};

struct BlockInformation
{
    BlockInformation(gtirb::Addr ea) : EA(ea)
    {
    }

    BlockInformation(souffle::tuple &tuple)
    {
        assert(tuple.size() == 4);
        tuple >> EA >> size;
    };

    gtirb::Addr EA{0};
    uint64_t size{0};
};

template <typename T>
using VectorByEA = boost::multi_index_container<
    T, boost::multi_index::indexed_by<boost::multi_index::ordered_non_unique<
           boost::multi_index::member<T, decltype(T::EA), &T::EA>>>>;

struct SymbolicExpr
{
    SymbolicExpr(gtirb::Addr ea) : EA(ea)
    {
    }

    SymbolicExpr(souffle::tuple &tuple)
    {
        assert(tuple.size() == 4);
        tuple >> EA >> Size >> Symbol >> Addend;
    };

    gtirb::Addr EA{0};
    uint64_t Size{0};
    std::string Symbol;
    int64_t Addend{0};
};

struct SymExprSymbolMinusSymbol
{
    SymExprSymbolMinusSymbol(gtirb::Addr ea) : EA(ea)
    {
    }

    SymExprSymbolMinusSymbol(souffle::tuple &tuple)
    {
        assert(tuple.size() == 6);

        tuple >> EA >> Size >> Symbol1 >> Symbol2 >> Scale >> Offset;
    };

    gtirb::Addr EA{0};
    uint64_t Size;
    std::string Symbol1;
    std::string Symbol2;
    uint64_t Scale;
    int64_t Offset;
};

struct SymbolicExprAttribute
{
    explicit SymbolicExprAttribute(gtirb::Addr A) : EA(A)
    {
    }
    explicit SymbolicExprAttribute(souffle::tuple &T)
    {
        assert(T.size() == 2);
        T >> EA >> Type;
    }
    gtirb::Addr EA{0};
    std::string Type{"NONE"};
};

struct StringDataObject
{
    StringDataObject(gtirb::Addr A) : EA(A)
    {
    }

    StringDataObject(souffle::tuple &T)
    {
        assert(T.size() == 3);
        T >> EA >> End >> Encoding;
    };

    gtirb::Addr EA{0};
    gtirb::Addr End{0};
    std::string Encoding{"NONE"};
};

struct SymbolSpecialType
{
    SymbolSpecialType(gtirb::Addr ea) : EA(ea)
    {
    }

    SymbolSpecialType(souffle::tuple &tuple)
    {
        assert(tuple.size() == 2);

        tuple >> EA >> Type;
    };

    gtirb::Addr EA{0};
    std::string Type;
};

struct Alignment
{
    explicit Alignment(gtirb::Addr A) : EA(A)
    {
    }
    explicit Alignment(souffle::tuple &T)
    {
        assert(T.size() == 2);
        T >> EA >> Num;
    }
    gtirb::Addr EA{0};
    uint64_t Num{0};
};

struct SymbolicInfo
{
    VectorByEA<SymbolicExpr> SymbolicExprs;
    VectorByEA<SymExprSymbolMinusSymbol> SymbolMinusSymbolSymbolicExprs;
    VectorByEA<SymbolicExprAttribute> SymbolicExprAttributes;
};

template <typename Container, typename Elem = typename Container::value_type>
Container convertSortedRelation(const std::string &relation, souffle::SouffleProgram &Program)
{
    Container result;
    for(auto &output : *Program.getRelation(relation))
    {
        Elem elem(output);
        result.insert(elem);
    }
    return result;
}

template <>
std::set<gtirb::Addr> convertSortedRelation<std::set<gtirb::Addr>>(const std::string &relation,
                                                                   souffle::SouffleProgram &Program)
{
    std::set<gtirb::Addr> result;
    for(auto &output : *Program.getRelation(relation))
    {
        result.insert(gtirb::Addr(output[0]));
    };
    return result;
}

std::string stripSymbolVersion(const std::string Name)
{
    if(size_t I = Name.find('@'); I != std::string::npos)
    {
        return Name.substr(0, I);
    }
    return Name;
}

void purgeRelations(souffle::SouffleProgram &Program,
                    std::initializer_list<const char *> Names)
{
    for(const char *Name : Names)
    {
        if(souffle::Relation *Relation = Program.getRelation(Name))
        {
            TransformStageTimer Timer(std::string("purgeRelations:") + Name, Relation->size());
            Relation->purge();
        }
    }
}

void removeEntryPoint(gtirb::Module &Module)
{
    // Remove initial entry point.
    // ElfReader and PeReader create a code block with zero size to set the entrypoint.
    // It's no longer needed; we connect it to a real code block once it's created.
    if(gtirb::CodeBlock *Block = Module.getEntryPoint())
    {
        Block->getByteInterval()->removeBlock(Block);
    }
    Module.setEntryPoint(nullptr);
}

void removeSectionSymbols(gtirb::Context &Context, gtirb::Module &Module)
{
    auto *SymbolInfo = Module.getAuxData<gtirb::schema::ElfSymbolInfo>();
    auto *SymbolTabIdxInfo = Module.getAuxData<gtirb::schema::ElfSymbolTabIdxInfo>();
    if(!SymbolInfo)
    {
        return;
    }
    std::vector<gtirb::UUID> Remove;
    for(const auto &[Uuid, Info] : *SymbolInfo)
    {
        if(std::get<1>(Info) == "SECTION")
        {
            Remove.push_back(Uuid);
        }
    }
    for(const auto Uuid : Remove)
    {
        gtirb::Node *N = gtirb::Node::getByUUID(Context, Uuid);
        if(auto *Symbol = gtirb::dyn_cast_or_null<gtirb::Symbol>(N))
        {
            Module.removeSymbol(Symbol);
            SymbolInfo->erase(Uuid);
        }

        // Remove auxdata that refer to the symbol.
        if(SymbolTabIdxInfo)
        {
            SymbolTabIdxInfo->erase(Uuid);
        }
    }
}

void removeSymbolVersionsFromNames(gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::ELF)
    {
        return;
    }
    std::vector<std::tuple<gtirb::Symbol *, std::string>> Versioned;
    for(auto &Symbol : Module.symbols())
    {
        const std::string &Name = Symbol.getName();
        if(size_t I = Name.find('@'); I != std::string::npos)
        {
            Versioned.push_back({&Symbol, Name.substr(0, I)});
        }
    }
    for(auto [Symbol, Name] : Versioned)
    {
        Symbol->setName(Name);
    }
}

void buildInferredSymbols(gtirb::Context &Context, gtirb::Module &Module,
                          souffle::SouffleProgram &Program)
{
    auto *SymbolInfo = Module.getAuxData<gtirb::schema::ElfSymbolInfo>();
    auto *SymbolTabIdxInfo = Module.getAuxData<gtirb::schema::ElfSymbolTabIdxInfo>();
    for(auto &T : *Program.getRelation("inferred_symbol"))
    {
        gtirb::Addr Addr;
        std::string Name;
        std::string Scope, Visibility, Type;
        T >> Addr >> Name >> Scope >> Visibility >> Type;
        if(!Module.findSymbols(Name))
        {
            gtirb::Symbol *Symbol = Module.addSymbol(Context, Addr, Name);
            if(SymbolInfo)
            {
                auxdata::ElfSymbolInfo Info = {0, Type, Scope, Visibility, 0};
                SymbolInfo->insert({Symbol->getUUID(), Info});
            }
            if(SymbolTabIdxInfo)
            {
                auxdata::ElfSymbolTabIdxInfo TabIdx =
                    std::vector<std::tuple<std::string, uint64_t>>();
                SymbolTabIdxInfo->insert({Symbol->getUUID(), TabIdx});
            }
        }
    }
    // PE import-library proxies are normally known before disassembly.  An
    // undecorated cdecl import has no @N suffix, however, so create its
    // __imp__ proxy only when final symbolization actually selected that IAT
    // reference.  This avoids adding unused proxy symbols to the module.
    if(Module.getFileFormat() == gtirb::FileFormat::PE)
    {
        const auto *ImportedSymbols =
            Module.getAuxData<gtirb::schema::PeImportedSymbols>();
        std::set<gtirb::UUID> ImportedUuids;
        if(ImportedSymbols)
        {
            ImportedUuids.insert(ImportedSymbols->begin(), ImportedSymbols->end());
        }
        std::set<std::string> NeededProxies;
        for(auto &T : *Program.getRelation("symbolic_expr"))
        {
            SymbolicExpr Expr(T);
            static const std::string Prefix = "__imp__";
            if(Expr.Symbol.compare(0, Prefix.size(), Prefix) != 0
               || Module.findSymbols(Expr.Symbol))
            {
                continue;
            }
            const std::string Function = Expr.Symbol.substr(Prefix.size());
            for(gtirb::Symbol &Candidate : Module.findSymbols(Function))
            {
                if(ImportedUuids.count(Candidate.getUUID()) != 0)
                {
                    NeededProxies.insert(Expr.Symbol);
                    break;
                }
            }
        }
        for(const std::string &Name : NeededProxies)
        {
            gtirb::Symbol *Symbol = Module.addSymbol(Context, Name);
            Symbol->setReferent(Module.addProxyBlock(Context));
        }
    }
    // Rename ARM mapping symbols.
    std::vector<gtirb::Symbol *> MappingSymbols;
    for(auto &Symbol : Module.symbols())
    {
        std::string Name = Symbol.getName();
        if(Name == "$a" || Name == "$d" || Name.substr(0, 2) == "$t" || Name == "$x")
        {
            MappingSymbols.push_back(&Symbol);
        }
    }
    for(auto *Symbol : MappingSymbols)
    {
        Module.removeSymbol(Symbol);
        SymbolInfo->erase(Symbol->getUUID());

        // Remove auxdata that refer to the symbol.
        if(SymbolTabIdxInfo)
        {
            SymbolTabIdxInfo->erase(Symbol->getUUID());
        }
    }
}

// Auxiliary function to get a symbol with an address and name.
gtirb::Symbol *findSymbol(gtirb::Module &module, gtirb::Addr Ea, std::string Name)
{
    auto Found = module.findSymbols(Ea);
    for(gtirb::Symbol &Symbol : Found)
    {
        if(Symbol.getName() == Name)
            return &Symbol;
    }
    return nullptr;
}

// Auxiliary function to get the first symbol with a given name.
// The function will exit with an error if no such symbol exists.
gtirb::Symbol *findFirstSymbol(gtirb::Module &Module, std::string Name, bool findGlobal = false)
{
    auto Found = Module.findSymbols(Name);
    if(Found.begin() == Found.end())
    {
        std::cerr << "Missing symbol: " << Name << std::endl;
        exit(1);
    }
    if(findGlobal)
    {
        auto *SymbolInfo = Module.getAuxData<gtirb::schema::ElfSymbolInfo>();
        if(SymbolInfo)
        {
            for(gtirb::Symbol &Symbol : Found)
            {
                auto SymbolInfoIt = SymbolInfo->find(Symbol.getUUID());
                if(SymbolInfoIt != SymbolInfo->end())
                {
                    std::string Binding = std::get<2>(SymbolInfoIt->second);
                    if(Binding == "GLOBAL" || Binding == "WEAK")
                    {
                        return &Symbol;
                    }
                }
            }
        }
        std::cerr << "WARNING: Could not find GLOBAL/WEAK symbol for " << Name << std::endl;
    }
    return &*Found.begin();
}

// Build a first version of the SymbolForwarding table with copy relocations and
// other ABI-specific artifacts that may be duplicated or reintroduced during
// reassembly.
void buildSymbolForwarding(gtirb::Context &Context, gtirb::Module &Module,
                           souffle::SouffleProgram &Program)
{
    std::map<gtirb::UUID, gtirb::UUID> SymbolForwarding;

    auto *SymbolInfo = Module.getAuxData<gtirb::schema::ElfSymbolInfo>();
    auto *SymbolVersions = Module.getAuxData<gtirb::provisional_schema::ElfSymbolVersions>();
    gtirb::provisional_schema::ElfSymbolVersionsEntries &SymVerEntries =
        std::get<2>(*SymbolVersions);

    for(auto &T : *Program.getRelation("copy_relocated_symbol"))
    {
        gtirb::Addr EA;
        std::string Name;
        T >> EA >> Name;

        gtirb::Symbol *CopySymbol = findSymbol(Module, EA, Name);
        if(CopySymbol)
        {
            gtirb::Symbol *RealSymbol = Module.addSymbol(Context, Name);
            RealSymbol->setReferent(Module.addProxyBlock(Context));
            Name = stripSymbolVersion(Name);
            CopySymbol->setName(Name + "_copy");
            SymbolForwarding[CopySymbol->getUUID()] = RealSymbol->getUUID();

            auto CopySymbolInfoIt = SymbolInfo->find(CopySymbol->getUUID());
            if(CopySymbolInfoIt != SymbolInfo->end())
            {
                SymbolInfo->insert({RealSymbol->getUUID(), CopySymbolInfoIt->second});
            }

            // If the copy symbol is versioned, move the version to the real
            // symbol.
            auto MapNode = SymVerEntries.extract(CopySymbol->getUUID());
            if(!MapNode.empty())
            {
                MapNode.key() = RealSymbol->getUUID();
                SymVerEntries.insert(std::move(MapNode));
            }
        }
    }

    for(auto &T : *Program.getRelation("abi_intrinsic"))
    {
        gtirb::Addr EA;
        std::string Name;
        T >> EA >> Name;

        gtirb::Symbol *Symbol = findSymbol(Module, EA, Name);
        if(Symbol)
        {
            gtirb::Symbol *NewSymbol = Module.addSymbol(Context, Name);
            // Create orphaned symbol for OBJECT copy relocation aliases.
            Name = stripSymbolVersion(Name);
            Symbol->setName(Name + "_copy");
            SymbolForwarding[Symbol->getUUID()] = NewSymbol->getUUID();
        }
    }
    Module.addAuxData<gtirb::schema::SymbolForwarding>(std::move(SymbolForwarding));
}

gtirb::SymAttributeSet buildSymbolicExpressionAttributes(
    gtirb::Addr EA, const VectorByEA<SymbolicExprAttribute> &SymbolicDataAttributes)
{
    const static std::map<std::string, gtirb::SymAttribute> AttributeMap = {
        // ELF (common)
        {"GOT", gtirb::SymAttribute::GOT},
        {"GOTPC", gtirb::SymAttribute::GOTPC},
        {"GOTOFF", gtirb::SymAttribute::GOTOFF},
        {"PCREL", gtirb::SymAttribute::PCREL},
        {"PLT", gtirb::SymAttribute::PLT},
        {"TPOFF", gtirb::SymAttribute::TPOFF},
        {"TPREL", gtirb::SymAttribute::TPREL},
        {"DTPREL", gtirb::SymAttribute::DTPREL},
        {"DTPOFF", gtirb::SymAttribute::DTPOFF},
        {"NTPOFF", gtirb::SymAttribute::NTPOFF},
        {"PAGE", gtirb::SymAttribute::PAGE},
        {"TLSGD", gtirb::SymAttribute::TLSGD},
        {"TLSLD", gtirb::SymAttribute::TLSLD},
        {"TLSLDM", gtirb::SymAttribute::TLSLDM},
        {"TLSDESC", gtirb::SymAttribute::TLSDESC},
        {"TLSCALL", gtirb::SymAttribute::TLSCALL},
        // ARM
        {"G0", gtirb::SymAttribute::G0},
        {"G1", gtirb::SymAttribute::G1},
        {"G2", gtirb::SymAttribute::G2},
        {"G3", gtirb::SymAttribute::G3},
        {"LO12", gtirb::SymAttribute::LO12},
        // MIPS
        {"HI", gtirb::SymAttribute::HI},
        {"LO", gtirb::SymAttribute::LO},
        {"OFST", gtirb::SymAttribute::OFST},
        // X86
        {"INDNTPOFF", gtirb::SymAttribute::INDNTPOFF},
    };
    gtirb::SymAttributeSet Attributes;

    auto Range = SymbolicDataAttributes.equal_range(EA);
    for(auto It = Range.first; It != Range.second; It++)
    {
        Attributes.insert(AttributeMap.at(It->Type));
    }

    return Attributes;
}

bool isNullReg(const std::string &reg)
{
    return reg == "NONE";
}

// Expand the SymbolForwarding table with plt references
void expandSymbolForwarding(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    auto *SymbolForwarding = Module.getAuxData<gtirb::schema::SymbolForwarding>();
    std::map<std::string, gtirb::Symbol *> DestinationCache;
    for(auto &Output : *Program.getRelation("plt_block"))
    {
        gtirb::Addr Ea;
        std::string Name;
        Output >> Ea >> Name;
        // the inference of plt_block guarantees that there is at most one
        // destination symbol for each source
        auto FoundSrc = Module.findSymbols(Ea);
        auto FoundDest = Module.findSymbols(Name);
        for(gtirb::Symbol &Src : FoundSrc)
        {
            for(gtirb::Symbol &Dest : FoundDest)
            {
                (*SymbolForwarding)[Src.getUUID()] = Dest.getUUID();
            }
        }
    }
    for(auto &Output : *Program.getRelation("got_reference"))
    {
        gtirb::Addr Ea;
        std::string Name;
        Output >> Ea >> Name;
        auto FoundSrc = Module.findSymbols(Ea);
        auto [CacheIt, Inserted] = DestinationCache.emplace(Name, nullptr);
        if(Inserted)
        {
            // GLOBAL/WEAK binding is an ELF concept.  Looking it up for every
            // PE import reference is both meaningless and very expensive for
            // symbol-heavy images.
            const bool FindGlobal = Module.getFileFormat() != gtirb::FileFormat::PE;
            CacheIt->second = findFirstSymbol(Module, Name, FindGlobal);
        }
        gtirb::Symbol *Dest = CacheIt->second;
        for(gtirb::Symbol &Src : FoundSrc)
        {
            (*SymbolForwarding)[Src.getUUID()] = Dest->getUUID();
        }
    }
}

template <class ExprType, typename... Args>
void addSymbolicExpressionToCodeBlock(gtirb::Module &Module, gtirb::Addr Addr, uint64_t Size,
                                      Args... A)
{
    if(auto it = Module.findCodeBlocksOn(Addr); !it.empty())
    {
        gtirb::CodeBlock &Block = *it.begin();
        gtirb::ByteInterval *ByteInterval = Block.getByteInterval();
        std::optional<gtirb::Addr> BaseAddr = ByteInterval->getAddress();
        assert(BaseAddr && "Found byte interval without address.");
        // In ARM we substract one for symexprs in thumb mode.
        if(Module.getISA() == gtirb::ISA::ARM)
        {
            Addr -= static_cast<uint64_t>(Addr) & 1;
        }
        uint64_t BlockOffset = static_cast<uint64_t>(Addr - *BaseAddr);
        ByteInterval->addSymbolicExpression<ExprType>(BlockOffset, A...);
        if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
        {
            gtirb::Offset ExpressionOffset = gtirb::Offset(ByteInterval->getUUID(), BlockOffset);
            (*Sizes)[ExpressionOffset] = Size;
        }
    }
}

void buildSymbolicExpr(gtirb::Module &Module, const gtirb::Addr &Ea,
                       const SymbolicInfo &SymbolicInfo)
{
    gtirb::SymAttributeSet Attrs =
        buildSymbolicExpressionAttributes(Ea, SymbolicInfo.SymbolicExprAttributes);
    // SymAddr case
    if(const auto SymExpr = SymbolicInfo.SymbolicExprs.find(Ea);
       SymExpr != SymbolicInfo.SymbolicExprs.end())
    {
        gtirb::Symbol *FoundSymbol = findFirstSymbol(Module, SymExpr->Symbol);
        // FIXME: We need to handle overlapping sections here.
        addSymbolicExpressionToCodeBlock<gtirb::SymAddrConst>(Module, Ea, SymExpr->Size,
                                                              SymExpr->Addend, FoundSymbol, Attrs);
        // Symbol-Symbol case
    }
    else if(const auto SymExpr = SymbolicInfo.SymbolMinusSymbolSymbolicExprs.find(Ea);
            SymExpr != SymbolicInfo.SymbolMinusSymbolSymbolicExprs.end())
    {
        gtirb::Symbol *FoundSymbol1 = findFirstSymbol(Module, SymExpr->Symbol1);
        gtirb::Symbol *FoundSymbol2 = findFirstSymbol(Module, SymExpr->Symbol2);
        addSymbolicExpressionToCodeBlock<gtirb::SymAddrAddr>(
            Module, Ea, SymExpr->Size, static_cast<int64_t>(SymExpr->Scale), SymExpr->Offset,
            FoundSymbol2, FoundSymbol1, Attrs);
    }
}

void buildCodeSymbolicInformation(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    std::set<gtirb::Addr> Code;
    for(auto &output : *Program.getRelation("code_in_refined_block"))
    {
        gtirb::Addr EA;
        output >> EA;
        Code.insert(EA);
    }

    SymbolicInfo symbolicInfo{
        convertSortedRelation<VectorByEA<SymbolicExpr>>("symbolic_expr", Program),
        convertSortedRelation<VectorByEA<SymExprSymbolMinusSymbol>>(
            "symbolic_expr_symbol_minus_symbol", Program),
        convertSortedRelation<VectorByEA<SymbolicExprAttribute>>("symbolic_expr_attribute",
                                                                 Program)};
    std::map<gtirb::Addr, DecodedInstruction> decodedInstructions =
        recoverInstructions(Program, Code);

    for(auto &EA : Code)
    {
        const auto Inst = decodedInstructions.find(EA);
        assert(Inst != decodedInstructions.end());
        for(auto &Op : Inst->second.Operands)
        {
            if(std::get_if<ImmOp>(&Op.second))
                buildSymbolicExpr(Module, gtirb::Addr(Inst->first + Inst->second.immediateOffset),
                                  symbolicInfo);
            if(std::get_if<IndirectOp>(&Op.second))
                buildSymbolicExpr(Module,
                                  gtirb::Addr(Inst->first + Inst->second.displacementOffset),
                                  symbolicInfo);
        }
    }
}

void buildCodeBlocks(gtirb::Context &Context, gtirb::Module &Module,
                      souffle::SouffleProgram &Program)
{
    // block_information has exactly one tuple for each final refined block and
    // already carries its size.  Stream it directly instead of duplicating the
    // complete relation in a boost::multi_index while refined_block is walked.
    for(auto &Tuple : *Program.getRelation("block_information"))
    {
        gtirb::Addr BlockAddress;
        uint64_t BlockSize;
        gtirb::Addr FirstAddress, EndAddress;
        Tuple >> BlockAddress >> BlockSize >> FirstAddress >> EndAddress;

        if(auto Sections = Module.findSectionsOn(BlockAddress); !Sections.empty())
        {
            gtirb::Section &Section = *Sections.begin();
            if(auto It = Section.findByteIntervalsOn(BlockAddress); !It.empty())
            {
                if(gtirb::ByteInterval &ByteInterval = *It.begin(); ByteInterval.getAddress())
                {
                    uint64_t BlockOffset = BlockAddress - *ByteInterval.getAddress();
                    gtirb::DecodeMode DecodeMode = gtirb::DecodeMode::Default;
                    if((static_cast<uint64_t>(BlockAddress) & 1)
                       && (Module.getISA() == gtirb::ISA::ARM))
                    {
                        DecodeMode = gtirb::DecodeMode::Thumb;
                    }
                    ByteInterval.addBlock<gtirb::CodeBlock>(Context, BlockOffset, BlockSize,
                                                            DecodeMode);
                }
            }
        }
    }
}

class ModuleByteReader
{
  public:
    explicit ModuleByteReader(const gtirb::Module &Module)
    {
        for(const gtirb::Section &Section : Module.sections())
        {
            for(const gtirb::ByteInterval &Interval : Section.byte_intervals())
            {
                if(Interval.getAddress() && Interval.getInitializedSize() != 0)
                {
                    const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
                    Intervals.push_back(
                        {Begin, Begin + Interval.getInitializedSize(),
                         Interval.rawBytes<const uint8_t>()});
                }
            }
        }
        std::sort(Intervals.begin(), Intervals.end(),
                  [](const View &Left, const View &Right) { return Left.Begin < Right.Begin; });
    }

    std::optional<uint64_t> read(uint64_t Address, uint64_t Size) const
    {
        if(Size == 0 || Size > sizeof(uint64_t))
        {
            return std::nullopt;
        }
        auto It = std::upper_bound(
            Intervals.begin(), Intervals.end(), Address,
            [](uint64_t Value, const View &Interval) { return Value < Interval.Begin; });
        if(It == Intervals.begin())
        {
            return std::nullopt;
        }
        --It;
        if(Address < It->Begin || Address + Size > It->End)
        {
            return std::nullopt;
        }
        const uint8_t *Bytes = It->Bytes + (Address - It->Begin);
        uint64_t Value = 0;
        for(uint64_t I = 0; I < Size; ++I)
        {
            Value |= static_cast<uint64_t>(Bytes[I]) << (I * 8);
        }
        return Value;
    }

    bool printable(uint64_t Address, uint64_t Size) const
    {
        for(uint64_t I = 0; I < Size; ++I)
        {
            const auto Byte = read(Address + I, 1);
            if(!Byte || *Byte < 0x20 || *Byte >= 0x7f)
            {
                return false;
            }
        }
        return true;
    }

    bool mapped(uint64_t Address, uint64_t Size = 1) const
    {
        if(Size == 0)
        {
            return false;
        }
        auto It = std::upper_bound(
            Intervals.begin(), Intervals.end(), Address,
            [](uint64_t Value, const View &Interval) { return Value < Interval.Begin; });
        if(It == Intervals.begin())
        {
            return false;
        }
        --It;
        return It->Begin <= Address && Address < It->End
               && Size <= It->End - Address;
    }

  private:
    struct View
    {
        uint64_t Begin;
        uint64_t End;
        const uint8_t *Bytes;
    };
    std::vector<View> Intervals;
};

namespace
{
    constexpr size_t MaxPeThrowLeaSeeds = 1000000;
    constexpr size_t MaxPeThrowInstructionsPerSeed = 64;
    constexpr uint64_t MaxPeThrowBytesPerSeed = 256;
    constexpr size_t MaxPeThrowDecodedInstructions = 4000000;

    bool isPeThrowExecutableAddress(const gtirb::Module &Module,
                                    const ModuleByteReader &Reader,
                                    uint64_t Address)
    {
        if(!Reader.mapped(Address))
        {
            return false;
        }
        for(const gtirb::Section &Section :
            Module.findSectionsOn(gtirb::Addr(Address)))
        {
            if(Section.isFlagSet(gtirb::SectionFlag::Loaded)
               && Section.isFlagSet(gtirb::SectionFlag::Initialized)
               && Section.isFlagSet(gtirb::SectionFlag::Executable))
            {
                for(const gtirb::ByteInterval &Interval :
                    Section.findByteIntervalsOn(gtirb::Addr(Address)))
                {
                    if(Interval.getAddress()
                       && Address >= static_cast<uint64_t>(*Interval.getAddress())
                       && Address - static_cast<uint64_t>(*Interval.getAddress())
                              < Interval.getInitializedSize())
                    {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    bool isRdxFamilyRegister(unsigned int Register)
    {
        switch(Register)
        {
            case X86_REG_RDX:
            case X86_REG_EDX:
            case X86_REG_DX:
            case X86_REG_DL:
            case X86_REG_DH:
                return true;
            default:
                return false;
        }
    }

    // Failure to enumerate register effects is itself a barrier. Conditional
    // and partial writes are barriers too: neither proves that the original
    // 64-bit metadata pointer reaches the call unchanged.
    bool peThrowInstructionWritesRdx(csh Handle,
                                     const cs_insn &Instruction)
    {
        cs_regs RegistersRead{}, RegistersWritten{};
        uint8_t ReadCount = 0;
        uint8_t WriteCount = 0;
        if(cs_regs_access(Handle, &Instruction, RegistersRead, &ReadCount,
                          RegistersWritten, &WriteCount)
           != CS_ERR_OK)
        {
            return true;
        }
        for(uint8_t Index = 0; Index < WriteCount; ++Index)
        {
            if(isRdxFamilyRegister(RegistersWritten[Index]))
            {
                return true;
            }
        }
        return false;
    }

    bool checkedPeThrowLeaTarget(const cs_insn &Instruction,
                                 uint64_t &Target)
    {
        if(Instruction.id != X86_INS_LEA || !Instruction.detail
           || Instruction.address
                  > std::numeric_limits<uint64_t>::max() - Instruction.size)
        {
            return false;
        }
        const cs_x86 &X86 = Instruction.detail->x86;
        if(X86.op_count != 2 || X86.operands[0].type != X86_OP_REG
           || X86.operands[0].reg != X86_REG_RDX
           || X86.operands[0].size != 8
           || X86.operands[1].type != X86_OP_MEM
           || X86.operands[1].mem.segment != X86_REG_INVALID
           || X86.operands[1].mem.base != X86_REG_RIP
           || X86.operands[1].mem.index != X86_REG_INVALID
           || X86.operands[1].mem.scale != 1)
        {
            return false;
        }

        const uint64_t Next = Instruction.address + Instruction.size;
        const int64_t Displacement = X86.operands[1].mem.disp;
        if(Displacement >= 0)
        {
            const uint64_t Positive = static_cast<uint64_t>(Displacement);
            if(Next > std::numeric_limits<uint64_t>::max() - Positive)
            {
                return false;
            }
            Target = Next + Positive;
        }
        else
        {
            const uint64_t Magnitude =
                static_cast<uint64_t>(-(Displacement + 1)) + 1;
            if(Next < Magnitude)
            {
                return false;
            }
            Target = Next - Magnitude;
        }
        return true;
    }

    std::vector<ddisasm::PeThrowCallSite>
    collectPeThrowCallSites(const gtirb::Module &Module,
                            souffle::SouffleProgram &Program)
    {
        std::vector<ddisasm::PeThrowCallSite> Result;
        if(Module.getFileFormat() != gtirb::FileFormat::PE
           || Module.getISA() != gtirb::ISA::X64)
        {
            return Result;
        }

        souffle::Relation *Seeds = Program.getRelation("pe_throw_lea_seed");
        if(!Seeds)
        {
            std::cerr << "PE ThrowInfo seed scan: relation unavailable\n";
            return Result;
        }
        if(Seeds->size() > MaxPeThrowLeaSeeds)
        {
            std::cerr << "PE ThrowInfo seed scan: candidate budget exceeded\n";
            return Result;
        }

        csh Handle = 0;
        if(cs_open(CS_ARCH_X86, CS_MODE_64, &Handle) != CS_ERR_OK)
        {
            std::cerr << "PE ThrowInfo seed scan: Capstone unavailable\n";
            return Result;
        }
        cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);

        const ModuleByteReader Reader(Module);
        size_t DecodedInstructions = 0;
        size_t CallSiteObservations = 0;
        size_t RejectedSeeds = 0;
        bool BudgetExceeded = false;
        std::map<uint64_t, ddisasm::PeThrowCallSite> UniqueCallSites;
        std::set<uint64_t> AmbiguousNearestCallSites;
        const auto SameEvidence =
            [](const ddisasm::PeThrowCallSite &Left,
               const ddisasm::PeThrowCallSite &Right) {
                return Left.Call == Right.Call && Left.Callee == Right.Callee
                       && Left.LastRdxDefinition == Right.LastRdxDefinition
                       && Left.ThrowInfo == Right.ThrowInfo
                       && Left.RdxDefinitionKind == Right.RdxDefinitionKind
                       && Left.DirectCall == Right.DirectCall
                       && Left.InterveningCall == Right.InterveningCall
                       && Left.InterveningRdxWrite
                              == Right.InterveningRdxWrite;
            };
        for(auto &Tuple : *Seeds)
        {
            gtirb::Addr DefinitionAddress, ThrowInfoAddress;
            Tuple >> DefinitionAddress >> ThrowInfoAddress;
            const uint64_t Definition =
                static_cast<uint64_t>(DefinitionAddress);
            const uint64_t ThrowInfo =
                static_cast<uint64_t>(ThrowInfoAddress);

            const gtirb::CodeBlock *Block = nullptr;
            bool AmbiguousBlock = false;
            for(const gtirb::CodeBlock &Candidate :
                Module.findCodeBlocksOn(DefinitionAddress))
            {
                if(!Candidate.getAddress())
                {
                    continue;
                }
                const uint64_t Begin =
                    static_cast<uint64_t>(*Candidate.getAddress());
                if(Candidate.getSize()
                       > std::numeric_limits<uint64_t>::max() - Begin
                   || Definition < Begin
                   || Definition >= Begin + Candidate.getSize())
                {
                    continue;
                }
                if(Block && Block != &Candidate)
                {
                    AmbiguousBlock = true;
                    break;
                }
                Block = &Candidate;
            }
            if(!Block || AmbiguousBlock || !Block->getAddress())
            {
                ++RejectedSeeds;
                continue;
            }
            const uint64_t BlockBegin =
                static_cast<uint64_t>(*Block->getAddress());
            const uint64_t BlockEnd = BlockBegin + Block->getSize();

            uint64_t Cursor = Definition;
            bool FirstInstruction = true;
            bool SeedRejected = true;
            for(size_t InstructionIndex = 0;
                InstructionIndex < MaxPeThrowInstructionsPerSeed
                && Cursor < BlockEnd
                && Cursor - Definition < MaxPeThrowBytesPerSeed;
                ++InstructionIndex)
            {
                if(DecodedInstructions == MaxPeThrowDecodedInstructions)
                {
                    BudgetExceeded = true;
                    break;
                }

                std::array<uint8_t, 15> Bytes{};
                size_t Available = 0;
                const uint64_t Remaining = BlockEnd - Cursor;
                const size_t Requested = static_cast<size_t>(
                    std::min<uint64_t>(Bytes.size(), Remaining));
                for(; Available < Requested; ++Available)
                {
                    const auto Byte = Reader.read(Cursor + Available, 1);
                    if(!Byte)
                    {
                        break;
                    }
                    Bytes[Available] = static_cast<uint8_t>(*Byte);
                }
                if(Available == 0)
                {
                    break;
                }

                cs_insn *Decoded = nullptr;
                const size_t Count = cs_disasm(
                    Handle, Bytes.data(), Available, Cursor, 1, &Decoded);
                if(Count != 1 || !Decoded || !Decoded->detail
                   || Decoded->address != Cursor || Decoded->size == 0
                   || Decoded->size > Available
                   || Decoded->size > BlockEnd - Cursor)
                {
                    if(Decoded)
                    {
                        cs_free(Decoded, Count);
                    }
                    break;
                }
                ++DecodedInstructions;

                if(FirstInstruction)
                {
                    uint64_t RawTarget = 0;
                    const bool ExactSeed =
                        checkedPeThrowLeaTarget(*Decoded, RawTarget)
                        && RawTarget == ThrowInfo;
                    const uint64_t Size = Decoded->size;
                    cs_free(Decoded, Count);
                    if(!ExactSeed)
                    {
                        break;
                    }
                    FirstInstruction = false;
                    Cursor += Size;
                    continue;
                }

                const bool IsCall =
                    cs_insn_group(Handle, Decoded, CS_GRP_CALL);
                if(IsCall)
                {
                    const cs_x86 &X86 = Decoded->detail->x86;
                    if(X86.op_count != 0
                       && X86.operands[0].type == X86_OP_IMM
                       && X86.encoding.imm_size != 0)
                    {
                        const uint64_t Callee =
                            static_cast<uint64_t>(X86.operands[0].imm);
                        if(isPeThrowExecutableAddress(Module, Reader, Callee))
                        {
                            const ddisasm::PeThrowCallSite Evidence{
                                Cursor, Callee, Definition, ThrowInfo,
                                ddisasm::PeThrowRdxDefinitionKind::ImageAddressLea,
                                true, false, false};
                            ++CallSiteObservations;
                            auto [It, Inserted] =
                                UniqueCallSites.emplace(Cursor, Evidence);
                            if(!Inserted)
                            {
                                // Retain the nearest RDX definition and fail
                                // closed if that same nearest position carries
                                // conflicting evidence.
                                if(Definition > It->second.LastRdxDefinition)
                                {
                                    It->second = Evidence;
                                    AmbiguousNearestCallSites.erase(Cursor);
                                }
                                else if(Definition
                                            == It->second.LastRdxDefinition
                                        && !SameEvidence(It->second, Evidence))
                                {
                                    AmbiguousNearestCallSites.insert(Cursor);
                                }
                            }
                            SeedRejected = false;
                        }
                    }
                    cs_free(Decoded, Count);
                    break;
                }

                const bool IsControlBarrier =
                    cs_insn_group(Handle, Decoded, CS_GRP_JUMP)
                    || cs_insn_group(Handle, Decoded, CS_GRP_RET)
                    || cs_insn_group(Handle, Decoded, CS_GRP_INT)
                    || Decoded->id == X86_INS_HLT
                    || Decoded->id == X86_INS_UD2
                    || Decoded->id == X86_INS_SYSCALL
                    || Decoded->id == X86_INS_SYSENTER;
                const bool WritesRdx =
                    peThrowInstructionWritesRdx(Handle, *Decoded);
                const uint64_t Size = Decoded->size;
                cs_free(Decoded, Count);
                if(IsControlBarrier || WritesRdx)
                {
                    break;
                }
                Cursor += Size;
            }
            if(BudgetExceeded)
            {
                break;
            }
            if(SeedRejected)
            {
                ++RejectedSeeds;
            }
        }
        cs_close(&Handle);

        if(BudgetExceeded)
        {
            Result.clear();
            std::cerr << "PE ThrowInfo seed scan: decode budget exceeded\n";
            return Result;
        }
        Result.reserve(UniqueCallSites.size());
        for(const auto &[Call, Evidence] : UniqueCallSites)
        {
            if(AmbiguousNearestCallSites.count(Call) == 0)
            {
                Result.push_back(Evidence);
            }
        }
        std::cerr << "PE ThrowInfo seed scan: seeds=" << Seeds->size()
                  << ", decoded_instructions=" << DecodedInstructions
                  << ", call_site_observations=" << CallSiteObservations
                  << ", call_sites=" << Result.size()
                  << ", ambiguous_nearest_calls="
                  << AmbiguousNearestCallSites.size()
                  << ", rejected_seeds=" << RejectedSeeds << "\n";
        return Result;
    }
} // namespace

// Recover complete Delphi tkClass TypeInfo records.  The record is accepted
// only when its class/parent pointers are mapped, its unit name is printable,
// and every declared TPropInfo row has a mapped PPTypeInfo and a complete
// printable ShortString name.  These constraints make the bounds intrinsic
// to PE contents rather than project-specific symbols or addresses.
std::vector<std::pair<uint64_t, uint64_t>>
findDelphiClassPropertyRanges(const gtirb::Module &Module, const ModuleByteReader &Reader,
                              const std::set<gtirb::Addr> &RelocationTargets)
{
    std::set<std::pair<uint64_t, uint64_t>> Ranges;
    if(Module.getFileFormat() != gtirb::FileFormat::PE || Module.getISA() != gtirb::ISA::IA32)
    {
        return {};
    }

    // Every Delphi TTypeInfo record begins with a bounded, self-describing
    // header: TypeKind followed by a ShortString name.  Restrict recognition
    // to addresses stored in real PE HIGHLOW relocation slots so instruction
    // bytes that happen to look printable cannot become metadata candidates.
    for(gtirb::Addr Target : RelocationTargets)
    {
        const uint64_t Address = static_cast<uint64_t>(Target);
        const auto Kind = Reader.read(Address, 1);
        const auto NameSize = Reader.read(Address + 1, 1);
        if(Kind && NameSize && *Kind <= 22 && 1 <= *NameSize && *NameSize <= 80
           && Reader.printable(Address + 2, *NameSize))
        {
            Ranges.insert({Address, Address + 2 + *NameSize});
        }
    }

    for(const gtirb::Section &Section : Module.sections())
    {
        for(const gtirb::ByteInterval &Interval : Section.byte_intervals())
        {
            if(!Interval.getAddress())
            {
                continue;
            }
            const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
            const uint64_t Size = Interval.getInitializedSize();
            const uint8_t *Bytes = Interval.rawBytes<const uint8_t>();
            for(uint64_t Offset = 0; Offset + 32 < Size; ++Offset)
            {
                if(Bytes[Offset] != 7)
                {
                    continue;
                }
                const uint64_t Address = Begin + Offset;
                const uint64_t NameSize = Bytes[Offset + 1];
                if(NameSize < 1 || NameSize > 80 || Offset + 2 + NameSize + 12 >= Size
                   || Bytes[Offset + 2] != 'T'
                   || !Reader.printable(Address + 2, NameSize))
                {
                    continue;
                }

                const uint64_t TypeData = Address + 2 + NameSize;
                const auto ClassType = Reader.read(TypeData, 4);
                const auto ParentInfo = Reader.read(TypeData + 4, 4);
                const auto TotalProperties = Reader.read(TypeData + 8, 2);
                if(!ClassType || !ParentInfo || !TotalProperties
                   || !Reader.mapped(*ClassType, 4)
                   || (*ParentInfo != 0 && !Reader.mapped(*ParentInfo, 4))
                   || *TotalProperties > 1024)
                {
                    continue;
                }

                const auto UnitSize = Reader.read(TypeData + 10, 1);
                if(!UnitSize || *UnitSize > 255
                   || (*UnitSize != 0
                       && !Reader.printable(TypeData + 11, *UnitSize)))
                {
                    continue;
                }
                const uint64_t UnitEnd = TypeData + 11 + *UnitSize;
                const auto LocalProperties = Reader.read(UnitEnd, 2);
                if(!LocalProperties || *LocalProperties > *TotalProperties
                   || *LocalProperties > 512)
                {
                    continue;
                }

                uint64_t Cursor = UnitEnd + 2;
                bool Valid = true;
                for(uint64_t I = 0; I < *LocalProperties; ++I)
                {
                    const auto PropertyType = Reader.read(Cursor, 4);
                    const auto PropertyNameSize = Reader.read(Cursor + 26, 1);
                    if(!PropertyType || !PropertyNameSize || *PropertyNameSize == 0
                       || !Reader.mapped(*PropertyType)
                       || !Reader.printable(Cursor + 27, *PropertyNameSize))
                    {
                        Valid = false;
                        break;
                    }
                    Cursor += 27 + *PropertyNameSize;
                }
                if(Valid)
                {
                    Ranges.insert({Address, Cursor});
                }
            }
        }
    }
    std::vector<std::pair<uint64_t, uint64_t>> Merged;
    for(const auto &Range : Ranges)
    {
        if(Merged.empty() || Merged.back().second < Range.first)
        {
            Merged.push_back(Range);
        }
        else
        {
            Merged.back().second = std::max(Merged.back().second, Range.second);
        }
    }
    return Merged;
}

// Recover complete Delphi TFieldTable records.  A VMT points at the table via
// a PE HIGHLOW relocation.  The table carries its field count and a class-type
// table; every field then supplies a byte offset, an index into that type
// table, and a complete ShortString name.  Validating the entire chain makes
// the extent intrinsic to the image and rejects accidental instruction bytes.
std::vector<std::pair<uint64_t, uint64_t>>
findDelphiFieldTableRanges(const ModuleByteReader &Reader,
                           const std::set<gtirb::Addr> &RelocationTargets)
{
    std::vector<std::pair<uint64_t, uint64_t>> Ranges;
    for(gtirb::Addr Target : RelocationTargets)
    {
        const uint64_t Address = static_cast<uint64_t>(Target);
        const auto Count = Reader.read(Address, 2);
        const auto ClassTable = Reader.read(Address + 2, 4);
        if(!Count || *Count == 0 || !ClassTable || !Reader.mapped(*ClassTable, 2)
           || !Reader.mapped(Address + 6, *Count * 8))
        {
            continue;
        }
        const auto TypeCount = Reader.read(*ClassTable, 2);
        if(!TypeCount || *TypeCount == 0
           || !Reader.mapped(*ClassTable + 2, *TypeCount * 4))
        {
            continue;
        }

        uint64_t Cursor = Address + 6;
        bool Valid = true;
        for(uint64_t I = 0; I < *Count; ++I)
        {
            const auto FieldOffset = Reader.read(Cursor, 4);
            const auto TypeIndex = Reader.read(Cursor + 4, 2);
            const auto NameSize = Reader.read(Cursor + 6, 1);
            if(!FieldOffset || !TypeIndex || *TypeIndex >= *TypeCount || !NameSize
               || *NameSize == 0 || !Reader.printable(Cursor + 7, *NameSize))
            {
                Valid = false;
                break;
            }
            Cursor += 7 + *NameSize;
        }
        if(Valid)
        {
            Ranges.emplace_back(Address, Cursor);
        }
    }
    std::sort(Ranges.begin(), Ranges.end());
    return Ranges;
}

// Recover the extended metadata that follows a complete Delphi TMethodTable.
// TMethodTable is self-describing: a WORD count followed by size-prefixed
// records containing a mapped code pointer and a ShortString method name.
// Some compiler generations append a second table with the same count, whose
// fixed-size rows each start with another mapped metadata pointer, followed by
// a WORD and a class-name ShortString.  Requiring both complete adjacent
// tables, matching counts, all mapped pointers, and both sets of printable
// names makes the range independent of project-specific addresses or values.
std::vector<std::pair<uint64_t, uint64_t>>
findDelphiExtendedMethodInfoRanges(const ModuleByteReader &Reader,
                                   const std::set<gtirb::Addr> &RelocationTargets)
{
    std::vector<std::pair<uint64_t, uint64_t>> Ranges;
    for(gtirb::Addr Target : RelocationTargets)
    {
        const uint64_t Address = static_cast<uint64_t>(Target);
        const auto Count = Reader.read(Address, 2);
        if(!Count || *Count == 0 || *Count > 4096)
        {
            continue;
        }

        uint64_t Cursor = Address + 2;
        bool Valid = true;
        for(uint64_t I = 0; I < *Count; ++I)
        {
            const auto RecordSize = Reader.read(Cursor, 2);
            const auto CodePointer = Reader.read(Cursor + 2, 4);
            const auto NameSize = Reader.read(Cursor + 6, 1);
            if(!RecordSize || *RecordSize < 7 || *RecordSize > 512
               || !CodePointer || !Reader.mapped(*CodePointer) || !NameSize
               || *NameSize == 0 || 7 + *NameSize > *RecordSize
               || !Reader.mapped(Cursor, *RecordSize)
               || !Reader.printable(Cursor + 7, *NameSize))
            {
                Valid = false;
                break;
            }
            Cursor += *RecordSize;
        }
        if(!Valid)
        {
            continue;
        }

        const uint64_t ExtendedBegin = Cursor;
        const auto ExtendedCount = Reader.read(Cursor, 2);
        if(!ExtendedCount || *ExtendedCount != *Count
           || !Reader.mapped(Cursor + 2, *Count * 8))
        {
            continue;
        }
        Cursor += 2;
        for(uint64_t I = 0; I < *Count; ++I)
        {
            const auto MetadataPointer = Reader.read(Cursor, 4);
            if(!MetadataPointer || !Reader.mapped(*MetadataPointer))
            {
                Valid = false;
                break;
            }
            Cursor += 8;
        }
        if(!Valid)
        {
            continue;
        }

        // The fixed rows are followed by one compiler-owned WORD and a
        // self-sized class name.  Its numeric value is deliberately ignored.
        const auto ClassNameSize = Reader.read(Cursor + 2, 1);
        if(!ClassNameSize || *ClassNameSize == 0 || *ClassNameSize > 80
           || !Reader.printable(Cursor + 3, *ClassNameSize))
        {
            continue;
        }
        Ranges.emplace_back(ExtendedBegin, Cursor + 3 + *ClassNameSize);
    }
    std::sort(Ranges.begin(), Ranges.end());
    return Ranges;
}

// Recover Delphi dynamic-method tables (TDmt).  A TDmt is self-describing:
// a WORD method count, that many WORD dispatch selectors, and the same number
// of absolute code pointers.  The VMT points at the count through a loader
// relocation and every address-array entry is itself a HIGHLOW relocation.
// Requiring the complete relocation-dense shape and executable destinations
// distinguishes the table from instruction bytes without relying on names,
// analyzer project identity, or a reference GTIRB.
std::vector<std::pair<uint64_t, uint64_t>>
findDelphiDynamicMethodTableRanges(const gtirb::Module &Module,
                                   const ModuleByteReader &Reader,
                                   const std::set<gtirb::Addr> &RelocationTargets,
                                   const std::set<gtirb::Addr> &HighlowRelocations)
{
    std::vector<std::pair<uint64_t, uint64_t>> Ranges;
    for(gtirb::Addr Target : RelocationTargets)
    {
        const uint64_t Address = static_cast<uint64_t>(Target);
        const auto Count = Reader.read(Address, 2);
        // Four complete rows already require five independent HIGHLOW
        // relocations (the VMT reference plus four targets), while avoiding
        // tiny records whose layout is shared by unrelated Delphi metadata.
        if(!Count || *Count < 4 || *Count > 4096)
        {
            continue;
        }

        const uint64_t SelectorBytes = *Count * 2;
        const uint64_t PointerBytes = *Count * 4;
        const uint64_t PointerBegin = Address + 2 + SelectorBytes;
        const uint64_t End = PointerBegin + PointerBytes;
        if(End < PointerBegin || !Reader.mapped(Address, End - Address))
        {
            continue;
        }

        // Selectors are literal signed WORD ids.  A loader relocation in that
        // half means this is some other packed record, not a TDmt.
        auto SelectorRelocation = HighlowRelocations.lower_bound(
            gtirb::Addr(Address + 2));
        if(SelectorRelocation != HighlowRelocations.end()
           && *SelectorRelocation < gtirb::Addr(PointerBegin))
        {
            continue;
        }

        bool Valid = true;
        for(uint64_t I = 0; I < *Count; ++I)
        {
            const uint64_t Slot = PointerBegin + I * 4;
            const auto CodePointer = Reader.read(Slot, 4);
            if(HighlowRelocations.count(gtirb::Addr(Slot)) == 0
               || !CodePointer
               || !isPeThrowExecutableAddress(Module, Reader, *CodePointer))
            {
                Valid = false;
                break;
            }
        }
        if(Valid)
        {
            Ranges.emplace_back(Address, End);
        }
    }
    std::sort(Ranges.begin(), Ranges.end());
    Ranges.erase(std::unique(Ranges.begin(), Ranges.end()), Ranges.end());
    return Ranges;
}

// Retype only final, already-sized CodeBlocks that are fully contained in a
// structurally validated Delphi metadata record.  This runs after code
// symbolic information has been emitted so true HIGHLOW pointer expressions
// survive.  Accidental instruction expressions without a matching PE
// relocation are removed before the block becomes data.
void retypeDelphiMetadataBlocks(gtirb::Context &Context, gtirb::Module &Module,
                               souffle::SouffleProgram &Program)
{
    auto RetypedBlocks = convertSortedRelation<std::set<gtirb::Addr>>(
        "analyzer_retyped_delphi_property_block", Program);
    auto ShortStringCandidates = convertSortedRelation<std::set<gtirb::Addr>>(
        "analyzer_partial_short_string_candidate", Program);
    auto NumericDwordCandidates = convertSortedRelation<std::set<gtirb::Addr>>(
        "analyzer_partial_numeric_dword_candidate", Program);
    std::map<gtirb::Addr, gtirb::Addr> ScalarProcedurePrefixes;
    for(auto &Tuple : *Program.getRelation("analyzer_scalar_procedure_prefix"))
    {
        gtirb::Addr Prefix, Procedure;
        Tuple >> Prefix >> Procedure;
        ScalarProcedurePrefixes.emplace(Prefix, Procedure);
    }
    auto NumericRunTailCandidates = convertSortedRelation<std::set<gtirb::Addr>>(
        "analyzer_numeric_run_tail_candidate", Program);
    auto PrintableWideScalarBlocks = convertSortedRelation<std::set<gtirb::Addr>>(
        "analyzer_printable_wide_scalar_block", Program);
    auto WideStringBlockCandidates = convertSortedRelation<std::set<gtirb::Addr>>(
        "analyzer_wide_string_block_candidate", Program);
    auto IdaFloatBlocks = convertSortedRelation<std::set<gtirb::Addr>>(
        "analyzer_ida_float_block", Program);
    RetypedBlocks.insert(IdaFloatBlocks.begin(), IdaFloatBlocks.end());
    auto IdaAlignedDoubleBlocks = convertSortedRelation<std::set<gtirb::Addr>>(
        "analyzer_ida_aligned_double_candidate", Program);
    RetypedBlocks.insert(IdaAlignedDoubleBlocks.begin(), IdaAlignedDoubleBlocks.end());
    std::vector<std::pair<uint64_t, uint64_t>> PropertyRanges;
    for(auto &Tuple : *Program.getRelation("delphi_property_info_range"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            const uint64_t Begin = static_cast<uint64_t>(Address);
            PropertyRanges.emplace_back(Begin, Begin + Size);
        }
    }
    std::sort(PropertyRanges.begin(), PropertyRanges.end());
    std::vector<std::pair<uint64_t, uint64_t>> MergedPropertyRanges;
    for(const auto &Range : PropertyRanges)
    {
        if(MergedPropertyRanges.empty()
           || MergedPropertyRanges.back().second < Range.first)
        {
            MergedPropertyRanges.push_back(Range);
        }
        else
        {
            MergedPropertyRanges.back().second =
                std::max(MergedPropertyRanges.back().second, Range.second);
        }
    }
    PropertyRanges = std::move(MergedPropertyRanges);
    std::vector<std::pair<uint64_t, uint64_t>> AnalyzerInstructionRanges;
    for(auto &Tuple : *Program.getRelation("analyzer_ghidra_instruction"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            const uint64_t Begin = static_cast<uint64_t>(Address);
            AnalyzerInstructionRanges.emplace_back(Begin, Begin + Size);
        }
    }
    std::sort(AnalyzerInstructionRanges.begin(), AnalyzerInstructionRanges.end());
    std::map<gtirb::Addr, uint64_t> StructurePaddingCandidates;
    for(auto &Tuple : *Program.getRelation("analyzer_structure_padding_candidate"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        StructurePaddingCandidates.emplace(Address, Size);
    }
    const bool IsPeIa32 = Module.getFileFormat() == gtirb::FileFormat::PE
                          && Module.getISA() == gtirb::ISA::IA32;
    const ModuleByteReader Reader(Module);
    std::set<gtirb::Addr> HighlowRelocations;
    std::set<gtirb::Addr> RelocationTargets;
    if(const auto *Relocations = Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section, RelType] :
            *Relocations)
        {
            if(Type == "HIGHLOW")
            {
                const gtirb::Addr EA(RawAddress);
                HighlowRelocations.insert(EA);
                if(const auto Target = Reader.read(RawAddress, 4);
                   Target && Reader.mapped(*Target))
                {
                    RelocationTargets.insert(gtirb::Addr(*Target));
                }
            }
        }
    }
    const auto ClassRanges =
        findDelphiClassPropertyRanges(Module, Reader, RelocationTargets);
    const auto FieldTableRanges =
        findDelphiFieldTableRanges(Reader, RelocationTargets);
    const auto ExtendedMethodInfoRanges =
        findDelphiExtendedMethodInfoRanges(Reader, RelocationTargets);
    const auto DynamicMethodTableRanges = findDelphiDynamicMethodTableRanges(
        Module, Reader, RelocationTargets, HighlowRelocations);
    std::vector<std::pair<uint64_t, uint64_t>> ShortStringRanges;
    if(IsPeIa32)
    {
        for(gtirb::Addr Candidate : ShortStringCandidates)
        {
            const uint64_t Begin = static_cast<uint64_t>(Candidate);
            const auto NameSize = Reader.read(Begin, 1);
            // Six- and seven-character opcode sequences still collide with
            // real code in Delphi images.  From eight characters onward the
            // complete printable DB record is unambiguous analyzer evidence.
            if(NameSize && 8 <= *NameSize && *NameSize <= 80
               && Reader.printable(Begin + 1, *NameSize))
            {
                ShortStringRanges.emplace_back(Begin, Begin + 1 + *NameSize);
            }
        }
    }
    size_t ClassBlockCount = 0;
    size_t FieldTableBlockCount = 0;
    size_t ExtendedMethodInfoBlockCount = 0;
    size_t DynamicMethodTableBlockCount = 0;
    size_t ShortStringBlockCount = 0;
    size_t NumericDwordBlockCount = 0;
    size_t NumericRunTailBlockCount = 0;
    size_t StructurePaddingBlockCount = 0;
    size_t EmbeddedTextBlockCount = 0;
    size_t ShortStringFragmentBlockCount = 0;
    size_t PrintableWideScalarBlockCount = 0;
    size_t WideStringBlockCount = 0;
    size_t PartialMetadataBlockCount = 0;
    size_t AnalyzerFalseOperandDataBlockCount = 0;
    size_t DelphiRepeatedRecordPrefixBlockCount = 0;
    std::map<gtirb::Addr, std::vector<std::pair<uint64_t, uint64_t>>>
        PartialShortStringCuts;
    std::map<uint64_t, const gtirb::DataBlock *> DataBlocksByBegin;
    std::map<uint64_t, const gtirb::DataBlock *> DataBlocksByEnd;
    std::set<gtirb::Addr> IncomingCfgTargets;
    std::set<gtirb::Addr> AnalyzerCodeStarts;
    std::set<gtirb::Addr> IdaProcedureStarts;
    std::map<gtirb::Addr, uint64_t> IdaExplicitDataRuns;
    std::map<gtirb::Addr, uint64_t> IdaExactDataItems;
    std::set<gtirb::Addr> IdaDirectRel32Targets;
    std::set<gtirb::Addr> IdaOffsetDwords;
    std::set<gtirb::Addr> IdaByteSwitchTables;
    if(IsPeIa32)
    {
        for(const gtirb::DataBlock &DataBlock : Module.data_blocks())
        {
            if(DataBlock.getAddress() && DataBlock.getSize() != 0)
            {
                const uint64_t DataBegin =
                    static_cast<uint64_t>(*DataBlock.getAddress());
                DataBlocksByBegin.emplace(DataBegin, &DataBlock);
                DataBlocksByEnd.emplace(DataBegin + DataBlock.getSize(), &DataBlock);
            }
        }
        for(auto &Tuple : *Program.getRelation("cfg_edge"))
        {
            gtirb::Addr Source, Target;
            std::string Conditional, Indirect, Type;
            Tuple >> Source >> Target >> Conditional >> Indirect >> Type;
            IncomingCfgTargets.insert(Target);
        }
        for(auto &Tuple : *Program.getRelation("analyzer_missing_reached_function_span"))
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            if(Size != 0)
            {
                AnalyzerCodeStarts.insert(Address);
            }
        }
        for(auto &Tuple : *Program.getRelation("analyzer_ida_procedure_candidate"))
        {
            gtirb::Addr Address;
            Tuple >> Address;
            IdaProcedureStarts.insert(Address);
        }
        for(auto &Tuple : *Program.getRelation("analyzer_ida_multi_scalar_data_run_final"))
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            if(Size != 0)
            {
                IdaExplicitDataRuns.emplace(Address, Size);
            }
        }
        for(auto &Tuple : *Program.getRelation("analyzer_ida_exact_data_item_final"))
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            if(Size != 0)
            {
                IdaExactDataItems.emplace(Address, Size);
            }
        }
        for(auto &Tuple : *Program.getRelation("analyzer_ida_offset_dword"))
        {
            gtirb::Addr Address;
            Tuple >> Address;
            IdaOffsetDwords.insert(Address);
        }
        for(auto &Tuple : *Program.getRelation("analyzer_ida_byte_switch_table"))
        {
            gtirb::Addr Address;
            Tuple >> Address;
            IdaByteSwitchTables.insert(Address);
        }
        for(auto &Tuple : *Program.getRelation("analyzer_ida_rel32_instruction_final"))
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            if(Size != 5)
            {
                continue;
            }
            const uint64_t Instruction = static_cast<uint64_t>(Address);
            const auto Encoded = Reader.read(Instruction, 5);
            if(!Encoded)
            {
                continue;
            }
            const uint8_t Opcode = static_cast<uint8_t>(*Encoded & 0xff);
            if(Opcode != 0xe8 && Opcode != 0xe9)
            {
                continue;
            }
            const int32_t Displacement = static_cast<int32_t>(
                static_cast<uint32_t>((*Encoded >> 8) & 0xffffffff));
            const int64_t Target = static_cast<int64_t>(Instruction) + 5 + Displacement;
            if(Target >= 0)
            {
                IdaDirectRel32Targets.insert(gtirb::Addr(Target));
            }
        }
    }

    // Delphi emits some metadata as an eight-byte record whose first half is
    // the invariant pair `dw 2; dw 0fff4h` and whose second half is an exact
    // relocated pointer.  A run of at least three records is structural
    // evidence: accidental x86 decoding of the first four bytes must not turn
    // the constants into executable code.  Select only complete IDA scalar
    // coverage with no Ghidra instruction or incoming flow in the prefix.
    std::set<gtirb::Addr> DelphiRepeatedRecordPrefixes;
    if(IsPeIa32)
    {
        const auto IsTiledByExactData = [&](uint64_t Begin, uint64_t End) {
            uint64_t Cursor = Begin;
            while(Cursor < End)
            {
                auto Item = IdaExactDataItems.find(gtirb::Addr(Cursor));
                if(Item == IdaExactDataItems.end() || Item->second == 0
                   || Cursor + Item->second > End)
                {
                    return false;
                }
                Cursor += Item->second;
            }
            return Cursor == End;
        };
        const auto HasInstructionOverlap = [&](uint64_t Begin, uint64_t End) {
            auto Instruction = std::lower_bound(
                AnalyzerInstructionRanges.begin(), AnalyzerInstructionRanges.end(), Begin,
                [](const auto &Item, uint64_t Address) {
                    return Item.second <= Address;
                });
            return Instruction != AnalyzerInstructionRanges.end()
                   && Instruction->first < End;
        };
        std::vector<uint64_t> Candidates;
        for(gtirb::Addr PointerSlot : IdaOffsetDwords)
        {
            const uint64_t Slot = static_cast<uint64_t>(PointerSlot);
            if(Slot < 4 || HighlowRelocations.count(PointerSlot) == 0)
            {
                continue;
            }
            const uint64_t Begin = Slot - 4;
            const auto Tag = Reader.read(Begin, 2);
            const auto Bias = Reader.read(Begin + 2, 2);
            if(Tag && Bias && *Tag == 2 && *Bias == 0xfff4
               && IsTiledByExactData(Begin, Begin + 4)
               && !HasInstructionOverlap(Begin, Begin + 4))
            {
                Candidates.push_back(Begin);
            }
        }
        std::sort(Candidates.begin(), Candidates.end());
        Candidates.erase(std::unique(Candidates.begin(), Candidates.end()),
                         Candidates.end());
        for(size_t First = 0; First < Candidates.size();)
        {
            size_t Last = First + 1;
            while(Last < Candidates.size()
                  && Candidates[Last] == Candidates[Last - 1] + 8)
            {
                ++Last;
            }
            if(Last - First >= 3)
            {
                for(size_t Index = First; Index < Last; ++Index)
                {
                    DelphiRepeatedRecordPrefixes.insert(
                        gtirb::Addr(Candidates[Index]));
                }
            }
            First = Last;
        }
    }
    std::set<gtirb::Addr> MasmIncompatibleInstructionBlocks;
    if(IsPeIa32)
    {
        csh Handle = 0;
        if(cs_open(CS_ARCH_X86, CS_MODE_32, &Handle) == CS_ERR_OK)
        {
            cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);
            const auto IsAddress16Register = [](x86_reg Register) {
                return Register == X86_REG_BX || Register == X86_REG_BP
                       || Register == X86_REG_SI || Register == X86_REG_DI;
            };
            for(const gtirb::CodeBlock &Block : Module.code_blocks())
            {
                if(!Block.getAddress() || Block.getSize() == 0)
                {
                    continue;
                }
                const gtirb::ByteInterval *ByteInterval = Block.getByteInterval();
                if(!ByteInterval || Block.getOffset() > ByteInterval->getSize()
                   || Block.getSize() > ByteInterval->getSize() - Block.getOffset())
                {
                    continue;
                }

                cs_insn *Instructions = nullptr;
                const size_t Count = cs_disasm(
                    Handle,
                    ByteInterval->rawBytes<const uint8_t>() + Block.getOffset(),
                    Block.getSize(), static_cast<uint64_t>(*Block.getAddress()), 0,
                    &Instructions);
                bool Incompatible = false;
                for(size_t Index = 0; Index < Count && !Incompatible; ++Index)
                {
                    const cs_insn &Instruction = Instructions[Index];
                    if(!Instruction.detail)
                    {
                        continue;
                    }
                    const cs_x86 &X86 = Instruction.detail->x86;
                    Incompatible = Instruction.id == X86_INS_LCALL
                                   || Instruction.id == X86_INS_SALC;

                    if(Instruction.id == X86_INS_AAD
                       || Instruction.id == X86_INS_AAM)
                    {
                        for(uint8_t OperandIndex = 0;
                            OperandIndex < X86.op_count; ++OperandIndex)
                        {
                            const cs_x86_op &Operand = X86.operands[OperandIndex];
                            if(Operand.type == X86_OP_IMM && Operand.imm != 10)
                            {
                                Incompatible = true;
                                break;
                            }
                        }
                    }

                    for(uint8_t OperandIndex = 0;
                        OperandIndex < X86.op_count && !Incompatible; ++OperandIndex)
                    {
                        const cs_x86_op &Operand = X86.operands[OperandIndex];
                        if(Operand.type != X86_OP_MEM)
                        {
                            continue;
                        }
                        if(Instruction.id == X86_INS_JMP && Operand.size == 6)
                        {
                            Incompatible = true;
                        }
                        if(IsAddress16Register(Operand.mem.base)
                           || IsAddress16Register(Operand.mem.index))
                        {
                            Incompatible = true;
                        }
                    }

                    const bool HasLockPrefix =
                        std::find(std::begin(X86.prefix), std::end(X86.prefix), 0xf0)
                        != std::end(X86.prefix);
                    const bool HasMemoryDestination =
                        X86.op_count != 0 && X86.operands[0].type == X86_OP_MEM;
                    if(HasLockPrefix && !HasMemoryDestination)
                    {
                        Incompatible = true;
                    }
                }
                if(Instructions)
                {
                    cs_free(Instructions, Count);
                }
                if(Incompatible)
                {
                    MasmIncompatibleInstructionBlocks.insert(*Block.getAddress());
                }
            }
            cs_close(&Handle);
        }
    }
    size_t FalsePointerRecordPrefixSplitCount = 0;
    size_t IdaDataPrefixedProcedureSplitCount = 0;
    size_t MasmIncompatibleInstructionBlockCount = 0;
    size_t IdaByteSwitchBlockCount = 0;
    for(const gtirb::CodeBlock &Block : Module.code_blocks())
    {
        if(!Block.getAddress() || Block.getSize() == 0)
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
        const uint64_t End = Begin + Block.getSize();
        if(IsPeIa32
           && DelphiRepeatedRecordPrefixes.count(*Block.getAddress()) != 0
           && Block.getSize() <= 4
           && RetypedBlocks.insert(*Block.getAddress()).second)
        {
            ++DelphiRepeatedRecordPrefixBlockCount;
        }
        if(MasmIncompatibleInstructionBlocks.count(*Block.getAddress()) != 0
           && RetypedBlocks.insert(*Block.getAddress()).second)
        {
            ++MasmIncompatibleInstructionBlockCount;
        }
        if(IsPeIa32 && PrintableWideScalarBlocks.count(*Block.getAddress()) != 0
           && RetypedBlocks.insert(*Block.getAddress()).second)
        {
            ++PrintableWideScalarBlockCount;
        }
        if(IsPeIa32 && WideStringBlockCandidates.count(*Block.getAddress()) != 0
           && Block.getSize() >= 6 && Block.getSize() % 2 == 0)
        {
            bool IsPrintableWideString = true;
            for(uint64_t Offset = 0; Offset < Block.getSize(); Offset += 2)
            {
                const auto Character = Reader.read(Begin + Offset, 1);
                const auto High = Reader.read(Begin + Offset + 1, 1);
                if(!Character || !High || *Character < 0x20 || *Character >= 0x7f
                   || *High != 0)
                {
                    IsPrintableWideString = false;
                    break;
                }
            }
            if(IsPrintableWideString
               && RetypedBlocks.insert(*Block.getAddress()).second)
            {
                ++WideStringBlockCount;
            }
        }
        auto ShortStringRange = std::lower_bound(
            ShortStringRanges.begin(), ShortStringRanges.end(), Begin,
            [](const auto &Item, uint64_t Address) { return Item.first < Address; });
        if(ShortStringRange != ShortStringRanges.begin())
        {
            --ShortStringRange;
        }
        for(; ShortStringRange != ShortStringRanges.end() && ShortStringRange->first < End;
            ++ShortStringRange)
        {
            if(ShortStringRange->second <= Begin)
            {
                continue;
            }
            if(ShortStringRange->first <= Begin && End <= ShortStringRange->second)
            {
                if(RetypedBlocks.insert(*Block.getAddress()).second)
                {
                    ++ShortStringBlockCount;
                }
                break;
            }
            PartialShortStringCuts[*Block.getAddress()].emplace_back(
                std::max(Begin, ShortStringRange->first),
                std::min(End, ShortStringRange->second));
        }
        if(IsPeIa32 && NumericDwordCandidates.count(*Block.getAddress()) != 0)
        {
            if(Block.getSize() == 4)
            {
                if(RetypedBlocks.insert(*Block.getAddress()).second)
                {
                    ++NumericDwordBlockCount;
                }
            }
            else if(Block.getSize() == 2)
            {
                const uint64_t LastOffset = Block.getOffset() + 1;
                const gtirb::ByteInterval *ByteInterval = Block.getByteInterval();
                bool HasExpressionAtLastByte = false;
                if(ByteInterval)
                {
                    auto Expressions = ByteInterval->findSymbolicExpressionsAtOffset(
                        LastOffset, LastOffset + 1);
                    HasExpressionAtLastByte =
                        Expressions.begin() != Expressions.end();
                }
                auto TailBlocks = Module.findCodeBlocksAt(gtirb::Addr(Begin + 2));
                if(HasExpressionAtLastByte && !TailBlocks.empty()
                   && TailBlocks.begin()->getSize() == 2)
                {
                    if(RetypedBlocks.insert(*Block.getAddress()).second)
                    {
                        ++NumericDwordBlockCount;
                    }
                    if(RetypedBlocks.insert(gtirb::Addr(Begin + 2)).second)
                    {
                        ++NumericDwordBlockCount;
                    }
                }
            }
        }
        if(IsPeIa32 && Block.getSize() > 4
           && ScalarProcedurePrefixes.count(*Block.getAddress()) != 0
           && RetypedBlocks.count(*Block.getAddress()) == 0)
        {
            PartialShortStringCuts[*Block.getAddress()].emplace_back(Begin, Begin + 4);
            ++NumericDwordBlockCount;
        }
        if(IsPeIa32 && Block.getSize() == 4
           && NumericRunTailCandidates.count(*Block.getAddress()) != 0
           && RetypedBlocks.insert(*Block.getAddress()).second)
        {
            ++NumericRunTailBlockCount;
        }
        // An explicit selector-table marker is stronger than a generic DB
        // directive.  Two pointer rows immediately before the byte table
        // establish its switch owner; consecutive four-byte DB rows establish
        // its extent.  The selected block may include the first INT3 from the
        // following ALIGN item, but no incoming edge or HIGHLOW relocation may
        // touch the range.
        if(IsPeIa32 && IdaByteSwitchTables.count(*Block.getAddress()) != 0
           && Begin >= 8
           && IdaOffsetDwords.count(gtirb::Addr(Begin - 8)) != 0
           && IdaOffsetDwords.count(gtirb::Addr(Begin - 4)) != 0
           && Block.getSize() >= 8 && Block.getSize() <= 64)
        {
            uint64_t TableEnd = Begin;
            size_t Rows = 0;
            while(true)
            {
                auto Item = IdaExactDataItems.find(gtirb::Addr(TableEnd));
                if(Item == IdaExactDataItems.end() || Item->second != 4)
                    break;
                TableEnd += 4;
                ++Rows;
            }
            bool Covered = Rows >= 2 && End == TableEnd;
            if(!Covered && Rows >= 2 && End == TableEnd + 1)
            {
                const auto Padding = Reader.read(TableEnd, 1);
                auto PaddingItem = IdaExactDataItems.find(gtirb::Addr(TableEnd));
                Covered = Padding && *Padding == 0xcc
                          && PaddingItem != IdaExactDataItems.end()
                          && PaddingItem->second != 0;
            }
            const auto Relocation = HighlowRelocations.lower_bound(*Block.getAddress());
            const bool HasRelocation = Relocation != HighlowRelocations.end()
                                       && *Relocation < gtirb::Addr(End);
            if(Covered && !HasRelocation
               && RetypedBlocks.insert(*Block.getAddress()).second)
            {
                ++IdaByteSwitchBlockCount;
            }
        }
        if(IsPeIa32)
        {
            // Retype an accidental instruction block only when it is wholly
            // covered by one exact IDA data directive, Ghidra has no
            // overlapping instruction, no CFG edge enters it, no PE loader
            // relocation touches it, and the false decode itself emitted a
            // symbolic operand.  The exact-item boundary is essential: using
            // a surrounding IDA data run can consume unrelated live code.
            auto DataItem = IdaExactDataItems.upper_bound(*Block.getAddress());
            if(DataItem != IdaExactDataItems.begin())
            {
                --DataItem;
                const uint64_t ItemBegin = static_cast<uint64_t>(DataItem->first);
                const uint64_t ItemEnd = ItemBegin + DataItem->second;
                auto AnalyzerInstruction = std::lower_bound(
                    AnalyzerInstructionRanges.begin(), AnalyzerInstructionRanges.end(),
                    Begin, [](const auto &Item, uint64_t Address) {
                        return Item.second <= Address;
                    });
                const bool HasAnalyzerInstruction =
                    AnalyzerInstruction != AnalyzerInstructionRanges.end()
                    && AnalyzerInstruction->first < End;
                const auto IncomingTarget = IncomingCfgTargets.lower_bound(
                    gtirb::Addr(Begin));
                const bool HasIncomingTarget =
                    IncomingTarget != IncomingCfgTargets.end()
                    && *IncomingTarget < gtirb::Addr(End);
                const auto Relocation = HighlowRelocations.lower_bound(
                    gtirb::Addr(Begin));
                const bool HasRelocation =
                    Relocation != HighlowRelocations.end()
                    && *Relocation < gtirb::Addr(End);
                bool HasFalseOperandToAnalyzerData = false;
                if(const gtirb::ByteInterval *ByteInterval = Block.getByteInterval())
                {
                    const uint64_t BlockOffset = Block.getOffset();
                    auto Expressions = ByteInterval->findSymbolicExpressionsAtOffset(
                        BlockOffset, BlockOffset + Block.getSize());
                    for(const auto &Expression : Expressions)
                    {
                        const auto *Value = std::get_if<gtirb::SymAddrConst>(
                            &Expression.getSymbolicExpression());
                        if(!Value || !Value->Sym || !Value->Sym->getAddress())
                        {
                            continue;
                        }
                        const int64_t SignedTarget =
                            static_cast<int64_t>(
                                static_cast<uint64_t>(*Value->Sym->getAddress()))
                            + Value->Offset;
                        if(SignedTarget < 0)
                        {
                            continue;
                        }
                        const uint64_t Target = static_cast<uint64_t>(SignedTarget);
                        auto TargetItem = IdaExactDataItems.upper_bound(gtirb::Addr(Target));
                        if(TargetItem == IdaExactDataItems.begin())
                        {
                            continue;
                        }
                        --TargetItem;
                        const uint64_t TargetItemBegin =
                            static_cast<uint64_t>(TargetItem->first);
                        const uint64_t TargetItemEnd =
                            TargetItemBegin + TargetItem->second;
                        if(Target < TargetItemBegin || TargetItemEnd <= Target)
                        {
                            continue;
                        }
                        auto TargetInstruction = std::lower_bound(
                            AnalyzerInstructionRanges.begin(),
                            AnalyzerInstructionRanges.end(), Target,
                            [](const auto &Item, uint64_t Address) {
                                return Item.second <= Address;
                            });
                        const bool HasTargetInstruction =
                            TargetInstruction != AnalyzerInstructionRanges.end()
                            && TargetInstruction->first <= Target;
                        if(!HasTargetInstruction)
                        {
                            HasFalseOperandToAnalyzerData = true;
                            break;
                        }
                    }
                }
                if(ItemBegin <= Begin && End <= ItemEnd && !HasAnalyzerInstruction
                   && !HasIncomingTarget && !HasRelocation
                   && HasFalseOperandToAnalyzerData
                   && RetypedBlocks.insert(*Block.getAddress()).second)
                {
                    ++AnalyzerFalseOperandDataBlockCount;
                }
            }

            // IDA can explicitly describe a scalar/alignment run immediately
            // followed by a procedure even when recursive descent merged both
            // into one accidental CodeBlock.  Split only when an independently
            // decoded direct rel32 transfer reaches that exact procedure entry
            // and the prefix contains no loader relocation.
            const auto ExplicitData = IdaExplicitDataRuns.find(*Block.getAddress());
            if(ExplicitData != IdaExplicitDataRuns.end()
               && ExplicitData->second < Block.getSize()
               && IdaProcedureStarts.count(gtirb::Addr(Begin + ExplicitData->second)) != 0
               && IdaDirectRel32Targets.count(gtirb::Addr(Begin + ExplicitData->second)) != 0
               && RetypedBlocks.count(*Block.getAddress()) == 0)
            {
                const gtirb::Addr DataEnd(Begin + ExplicitData->second);
                const auto Relocation = HighlowRelocations.lower_bound(*Block.getAddress());
                if(Relocation == HighlowRelocations.end() || *Relocation >= DataEnd)
                {
                    PartialShortStringCuts[*Block.getAddress()].emplace_back(
                        Begin, Begin + ExplicitData->second);
                    ++IdaDataPrefixedProcedureSplitCount;
                }
            }

            // Delphi can place a two-DWORD metadata record immediately before
            // a function without alignment.  IDA may print its first scalar as
            // `dd offset` merely because its value falls inside the image, but
            // the PE relocation table proves that neither DWORD is a pointer.
            // Split it from following code only when both analyzers independently
            // place executable code immediately after the complete record.
            if(Block.getSize() > 8
               && HighlowRelocations.count(*Block.getAddress()) == 0
               && HighlowRelocations.count(gtirb::Addr(Begin + 4)) == 0
               && AnalyzerCodeStarts.count(gtirb::Addr(Begin + 8)) != 0
               && IdaProcedureStarts.count(gtirb::Addr(Begin + 8)) != 0
               && RetypedBlocks.count(*Block.getAddress()) == 0)
            {
                const auto ApparentPointer = Reader.read(Begin, 4);
                if(ApparentPointer && Reader.mapped(*ApparentPointer))
                {
                    PartialShortStringCuts[*Block.getAddress()].emplace_back(Begin, Begin + 8);
                    ++FalsePointerRecordPrefixSplitCount;
                }
            }

            const auto Padding = StructurePaddingCandidates.find(*Block.getAddress());
            if(Padding != StructurePaddingCandidates.end()
               && Block.getSize() == Padding->second
               && RetypedBlocks.insert(*Block.getAddress()).second)
            {
                ++StructurePaddingBlockCount;
            }

            // A final code block made entirely from printable bytes cannot be
            // an instruction island when it is embedded in one continuous,
            // sufficiently long text object represented as data on both
            // sides.  Requiring both neighbours and sixteen printable bytes
            // across the combined run avoids treating ordinary immediates or
            // short accidental opcode spellings as strings.
            const auto PreviousData = DataBlocksByEnd.find(Begin);
            const auto NextData = DataBlocksByBegin.find(End);
            if(Block.getSize() >= 2 && PreviousData != DataBlocksByEnd.end()
               && NextData != DataBlocksByBegin.end()
               && Reader.printable(Begin, Block.getSize()))
            {
                uint64_t PrintableBefore = 0;
                const uint64_t PreviousBegin = static_cast<uint64_t>(
                    *PreviousData->second->getAddress());
                for(uint64_t Address = Begin; Address > PreviousBegin;)
                {
                    --Address;
                    const auto Byte = Reader.read(Address, 1);
                    if(!Byte || *Byte < 0x20 || *Byte >= 0x7f)
                    {
                        break;
                    }
                    ++PrintableBefore;
                }

                uint64_t PrintableAfter = 0;
                const uint64_t NextEnd =
                    End + NextData->second->getSize();
                for(uint64_t Address = End; Address < NextEnd; ++Address)
                {
                    const auto Byte = Reader.read(Address, 1);
                    if(!Byte || *Byte < 0x20 || *Byte >= 0x7f)
                    {
                        break;
                    }
                    ++PrintableAfter;
                }

                if(PrintableBefore != 0 && PrintableAfter != 0
                   && PrintableBefore + Block.getSize() + PrintableAfter >= 16
                   && RetypedBlocks.insert(*Block.getAddress()).second)
                {
                    ++EmbeddedTextBlockCount;
                }
            }

            // Delphi ShortStrings carry their complete byte length immediately
            // before the printable payload.  If that prefix is already inside
            // a final data block, a code island fully contained by a complete
            // long payload is a false decode.  An incoming CFG edge still wins
            // so genuine code whose bytes merely resemble a string is kept.
            if(Block.getSize() >= 2
               && IncomingCfgTargets.count(*Block.getAddress()) == 0)
            {
                const uint64_t SearchBegin = Begin > 81 ? Begin - 81 : 0;
                for(uint64_t Prefix = SearchBegin; Prefix < Begin; ++Prefix)
                {
                    const auto NameSize = Reader.read(Prefix, 1);
                    if(!NameSize || *NameSize < 12 || *NameSize > 80)
                    {
                        continue;
                    }
                    const uint64_t NameBegin = Prefix + 1;
                    const uint64_t NameEnd = NameBegin + *NameSize;
                    if(NameBegin > Begin || End > NameEnd
                       || !Reader.printable(NameBegin, *NameSize))
                    {
                        continue;
                    }

                    auto PrefixBlock = DataBlocksByBegin.upper_bound(Prefix);
                    if(PrefixBlock == DataBlocksByBegin.begin())
                    {
                        continue;
                    }
                    --PrefixBlock;
                    const uint64_t PrefixBlockBegin = PrefixBlock->first;
                    const uint64_t PrefixBlockEnd =
                        PrefixBlockBegin + PrefixBlock->second->getSize();
                    if(PrefixBlockBegin <= Prefix && Prefix < PrefixBlockEnd
                       && RetypedBlocks.insert(*Block.getAddress()).second)
                    {
                        ++ShortStringFragmentBlockCount;
                        break;
                    }
                }
            }
        }
        auto Range = std::upper_bound(
            ClassRanges.begin(), ClassRanges.end(), Begin,
            [](uint64_t Address, const auto &Item) { return Address < Item.first; });
        if(Range != ClassRanges.begin())
        {
            --Range;
            if(Range->first <= Begin && End <= Range->second
               && RetypedBlocks.insert(*Block.getAddress()).second)
            {
                ++ClassBlockCount;
            }
        }

        auto FieldRange = std::upper_bound(
            FieldTableRanges.begin(), FieldTableRanges.end(), Begin,
            [](uint64_t Address, const auto &Item) { return Address < Item.first; });
        if(FieldRange != FieldTableRanges.begin())
        {
            --FieldRange;
            if(FieldRange->first <= Begin && End <= FieldRange->second
               && RetypedBlocks.insert(*Block.getAddress()).second)
            {
                ++FieldTableBlockCount;
            }
        }

        auto ExtendedMethodRange = std::upper_bound(
            ExtendedMethodInfoRanges.begin(), ExtendedMethodInfoRanges.end(), Begin,
            [](uint64_t Address, const auto &Item) { return Address < Item.first; });
        if(ExtendedMethodRange != ExtendedMethodInfoRanges.begin())
        {
            --ExtendedMethodRange;
            if(ExtendedMethodRange->first <= Begin && End <= ExtendedMethodRange->second
               && RetypedBlocks.insert(*Block.getAddress()).second)
            {
                ++ExtendedMethodInfoBlockCount;
            }
        }

        auto DynamicMethodRange = std::upper_bound(
            DynamicMethodTableRanges.begin(), DynamicMethodTableRanges.end(), Begin,
            [](uint64_t Address, const auto &Item) { return Address < Item.first; });
        if(DynamicMethodRange != DynamicMethodTableRanges.begin())
        {
            --DynamicMethodRange;
            if(DynamicMethodRange->first <= Begin && End <= DynamicMethodRange->second
               && RetypedBlocks.insert(*Block.getAddress()).second)
            {
                ++DynamicMethodTableBlockCount;
            }
        }

        // The last accidental instruction in a Delphi metadata table may
        // straddle the record's self-described end and adjacent alignment.
        // Preserve the whole final block as data only when a complete,
        // structurally validated metadata record intersects it and Ghidra has
        // no instruction overlapping any byte of the block.  This avoids
        // inventing an artificial split at a padding byte while still keeping
        // analyzer-confirmed code intact.
        if(IsPeIa32 && RetypedBlocks.count(*Block.getAddress()) == 0)
        {
            auto Intersects = [&](const auto &Ranges) {
                auto It = std::lower_bound(
                    Ranges.begin(), Ranges.end(), Begin,
                    [](const auto &Item, uint64_t Address) {
                        return Item.second <= Address;
                    });
                return It != Ranges.end() && It->first < End
                       && !(It->first <= Begin && End <= It->second);
            };
            const bool MetadataOverlap = Intersects(PropertyRanges);
            auto Instruction = std::lower_bound(
                AnalyzerInstructionRanges.begin(), AnalyzerInstructionRanges.end(), Begin,
                [](const auto &Item, uint64_t Address) {
                    return Item.second <= Address;
                });
            const bool HasAnalyzerInstruction =
                Instruction != AnalyzerInstructionRanges.end()
                && Instruction->first < End;
            if(MetadataOverlap && !HasAnalyzerInstruction
               && RetypedBlocks.insert(*Block.getAddress()).second)
            {
                ++PartialMetadataBlockCount;
            }
        }
    }

    size_t RetypedCount = 0;
    size_t RemovedExpressionCount = 0;
    for(gtirb::Addr Address : RetypedBlocks)
    {
        auto CodeBlocks = Module.findCodeBlocksAt(Address);
        if(CodeBlocks.empty())
        {
            continue;
        }

        gtirb::CodeBlock *CodeBlock = &*CodeBlocks.begin();
        gtirb::ByteInterval *ByteInterval = CodeBlock->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress())
        {
            continue;
        }

        const uint64_t Size = CodeBlock->getSize();
        const uint64_t BlockOffset = CodeBlock->getOffset();
        std::vector<uint64_t> RemoveExpressions;
        for(auto Expression : ByteInterval->findSymbolicExpressionsAtOffset(
                BlockOffset, BlockOffset + Size))
        {
            const uint64_t Offset = Expression.getOffset();
            const gtirb::Addr ExpressionAddress = *ByteInterval->getAddress() + Offset;
            if(!HighlowRelocations.count(ExpressionAddress))
            {
                RemoveExpressions.push_back(Offset);
            }
        }
        for(uint64_t Offset : RemoveExpressions)
        {
            if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            {
                Sizes->erase(gtirb::Offset(ByteInterval->getUUID(), Offset));
            }
            ByteInterval->removeSymbolicExpression(Offset);
            ++RemovedExpressionCount;
        }

        ByteInterval->removeBlock(CodeBlock);
        ByteInterval->addBlock<gtirb::DataBlock>(Context, BlockOffset, Size);
        ++RetypedCount;
    }

    // A validated ShortString can begin or end in the middle of an accidental
    // x86 CodeBlock.  Partition such a block after selection, while symbols,
    // functions, and CFG edges are still address-based Datalog facts and have
    // not yet been attached to GTIRB nodes.  This keeps the genuine code bytes
    // on either side as code instead of masking the entire block as data.
    size_t SplitShortStringBlockCount = 0;
    for(auto &[Address, Cuts] : PartialShortStringCuts)
    {
        auto Blocks = Module.findCodeBlocksAt(Address);
        if(Blocks.empty())
        {
            continue;
        }
        gtirb::CodeBlock *Block = &*Blocks.begin();
        gtirb::ByteInterval *ByteInterval = Block->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress() || Block->getSize() == 0)
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Block->getAddress());
        const uint64_t End = Begin + Block->getSize();
        std::sort(Cuts.begin(), Cuts.end());
        std::vector<std::pair<uint64_t, uint64_t>> MergedCuts;
        for(auto [CutBegin, CutEnd] : Cuts)
        {
            CutBegin = std::max(CutBegin, Begin);
            CutEnd = std::min(CutEnd, End);
            if(CutBegin >= CutEnd)
            {
                continue;
            }
            if(MergedCuts.empty() || MergedCuts.back().second < CutBegin)
            {
                MergedCuts.emplace_back(CutBegin, CutEnd);
            }
            else
            {
                MergedCuts.back().second = std::max(MergedCuts.back().second, CutEnd);
            }
        }
        if(MergedCuts.empty())
        {
            continue;
        }
        bool HasHighlow = false;
        for(const auto &[CutBegin, CutEnd] : MergedCuts)
        {
            auto Relocation = HighlowRelocations.lower_bound(gtirb::Addr(CutBegin));
            if(Relocation != HighlowRelocations.end() && *Relocation < gtirb::Addr(CutEnd))
            {
                HasHighlow = true;
                break;
            }
        }
        if(HasHighlow)
        {
            continue;
        }

        const uint64_t ByteIntervalAddress =
            static_cast<uint64_t>(*ByteInterval->getAddress());
        std::vector<uint64_t> RemoveExpressions;
        for(const auto &[CutBegin, CutEnd] : MergedCuts)
        {
            const uint64_t CutOffset = CutBegin - ByteIntervalAddress;
            const uint64_t CutEndOffset = CutEnd - ByteIntervalAddress;
            for(auto Expression :
                ByteInterval->findSymbolicExpressionsAtOffset(CutOffset, CutEndOffset))
            {
                RemoveExpressions.push_back(Expression.getOffset());
            }
        }
        for(uint64_t Offset : RemoveExpressions)
        {
            if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            {
                Sizes->erase(gtirb::Offset(ByteInterval->getUUID(), Offset));
            }
            ByteInterval->removeSymbolicExpression(Offset);
            ++RemovedExpressionCount;
        }

        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        std::optional<uint64_t> Alignment;
        if(Alignments)
        {
            if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
            {
                Alignment = It->second;
                Alignments->erase(It);
            }
        }
        const gtirb::DecodeMode DecodeMode = Block->getDecodeMode();
        ByteInterval->removeBlock(Block);

        uint64_t Cursor = Begin;
        bool FirstSegment = true;
        auto AddCode = [&](uint64_t SegmentBegin, uint64_t SegmentEnd) {
            if(SegmentBegin >= SegmentEnd)
            {
                return;
            }
            auto *NewBlock = ByteInterval->addBlock<gtirb::CodeBlock>(
                Context, SegmentBegin - ByteIntervalAddress, SegmentEnd - SegmentBegin,
                DecodeMode);
            if(FirstSegment && Alignment && Alignments)
            {
                (*Alignments)[NewBlock->getUUID()] = *Alignment;
            }
            FirstSegment = false;
        };
        auto AddData = [&](uint64_t SegmentBegin, uint64_t SegmentEnd) {
            if(SegmentBegin >= SegmentEnd)
            {
                return;
            }
            auto *NewBlock = ByteInterval->addBlock<gtirb::DataBlock>(
                Context, SegmentBegin - ByteIntervalAddress, SegmentEnd - SegmentBegin);
            if(FirstSegment && Alignment && Alignments)
            {
                (*Alignments)[NewBlock->getUUID()] = *Alignment;
            }
            FirstSegment = false;
        };
        for(const auto &[CutBegin, CutEnd] : MergedCuts)
        {
            AddCode(Cursor, CutBegin);
            AddData(CutBegin, CutEnd);
            Cursor = CutEnd;
        }
        AddCode(Cursor, End);
        ++SplitShortStringBlockCount;
    }

    std::cerr << "INFO: Retyped " << RetypedCount
              << " structurally validated Delphi metadata blocks as data ("
              << ClassBlockCount << " from complete tkClass records, "
              << FieldTableBlockCount << " from complete TFieldTable records, "
              << ExtendedMethodInfoBlockCount
              << " from complete extended TMethodTable records, "
              << DynamicMethodTableBlockCount
              << " from complete dynamic-method tables, "
              << ShortStringBlockCount << " analyzer ShortString blocks, "
              << NumericDwordBlockCount << " split numeric DWORD blocks, "
              << NumericRunTailBlockCount << " numeric data-run tail blocks, "
              << StructurePaddingBlockCount << " structure-padding blocks, "
              << EmbeddedTextBlockCount << " embedded text blocks, "
              << ShortStringFragmentBlockCount << " complete ShortString fragment blocks, "
              << PrintableWideScalarBlockCount
              << " printable low-byte scalar blocks, " << WideStringBlockCount
              << " analyzer-confirmed UTF-16 blocks, " << IdaFloatBlocks.size()
              << " analyzer-confirmed floating-point blocks, "
              << IdaAlignedDoubleBlocks.size() << " aligned double blocks, "
              << PartialMetadataBlockCount
              << " complete partial-metadata blocks, "
              << AnalyzerFalseOperandDataBlockCount
              << " exact dual-analyzer false-operand data blocks, "
              << DelphiRepeatedRecordPrefixBlockCount
              << " repeated Delphi record-prefix blocks, "
              << IdaByteSwitchBlockCount
              << " analyzer-owned byte switch tables, "
              << MasmIncompatibleInstructionBlockCount
              << " MASM-incompatible raw instruction blocks, "
              << SplitShortStringBlockCount
              << " split string/metadata overlaps, " << FalsePointerRecordPrefixSplitCount
              << " analyzer-confirmed false-pointer record prefixes, "
              << IdaDataPrefixedProcedureSplitCount << " IDA data-prefixed procedures); removed "
              << RemovedExpressionCount << " non-relocation expressions\n";
}

// Retype the residual short conditional branches that only become provably
// data after all analyzer code-recovery passes have completed.  At this point
// both sides use the block topology that will reach function and CFG building,
// avoiding decisions based on the transient partition inside the Delphi pass.
void retypeMasmDataTargetShortBranches(gtirb::Context &Context,
                                       gtirb::Module &Module,
                                       souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return;
    }

    using AddressRange = std::pair<uint64_t, uint64_t>;
    std::vector<AddressRange> AnalyzerInstructionRanges;
    for(auto &Tuple : *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            AnalyzerInstructionRanges.emplace_back(Begin, Begin + Size);
    }
    std::sort(AnalyzerInstructionRanges.begin(),
              AnalyzerInstructionRanges.end());
    const auto HasAnalyzerInstructionOverlap =
        [&](uint64_t Begin, uint64_t End) {
            auto It = std::lower_bound(
                AnalyzerInstructionRanges.begin(),
                AnalyzerInstructionRanges.end(), Begin,
                [](const AddressRange &Range, uint64_t Address) {
                    return Range.second <= Address;
                });
            return It != AnalyzerInstructionRanges.end() && It->first < End;
        };

    csh Handle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Handle) != CS_ERR_OK)
    {
        return;
    }
    cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);

    std::set<gtirb::Addr> RetypeBlocks;
    for(const gtirb::CodeBlock &Block : Module.code_blocks())
    {
        if(!Block.getAddress() || Block.getSize() == 0)
        {
            continue;
        }
        const uint64_t BlockBegin =
            static_cast<uint64_t>(*Block.getAddress());
        if(BlockBegin > std::numeric_limits<uint64_t>::max() - Block.getSize()
           || HasAnalyzerInstructionOverlap(BlockBegin,
                                            BlockBegin + Block.getSize()))
        {
            continue;
        }
        const gtirb::ByteInterval *ByteInterval = Block.getByteInterval();
        if(!ByteInterval || Block.getOffset() > ByteInterval->getSize()
           || Block.getSize() > ByteInterval->getSize() - Block.getOffset())
        {
            continue;
        }

        cs_insn *Instructions = nullptr;
        const size_t Count = cs_disasm(
            Handle, ByteInterval->rawBytes<const uint8_t>() + Block.getOffset(),
            Block.getSize(), static_cast<uint64_t>(*Block.getAddress()), 0,
            &Instructions);
        bool TargetsData = false;
        for(size_t Index = 0; Index < Count && !TargetsData; ++Index)
        {
            const cs_insn &Instruction = Instructions[Index];
            if(!Instruction.detail || Instruction.size < 2)
            {
                continue;
            }

            // A legacy segment prefix can precede a short Jcc.  The opcode and
            // signed displacement are still the final two instruction bytes.
            const uint8_t Opcode = Instruction.bytes[Instruction.size - 2];
            const cs_x86 &X86 = Instruction.detail->x86;
            const bool IsConditionalBranch =
                cs_insn_group(Handle, &Instruction, CS_GRP_JUMP)
                && Instruction.id != X86_INS_JMP;
            if(!IsConditionalBranch || Opcode < 0x70 || Opcode > 0x7f
               || X86.op_count == 0
               || X86.operands[0].type != X86_OP_IMM
               || X86.operands[0].imm < 0)
            {
                continue;
            }

            const gtirb::Addr Target(static_cast<uint64_t>(X86.operands[0].imm));
            bool HasExactData = false;
            for(const gtirb::DataBlock &TargetBlock :
                Module.findDataBlocksOn(Target))
            {
                if(TargetBlock.getAddress() && *TargetBlock.getAddress() == Target
                   && TargetBlock.getSize() != 0)
                {
                    HasExactData = true;
                    break;
                }
            }
            TargetsData = HasExactData && Module.findCodeBlocksOn(Target).empty();
        }
        if(Instructions)
        {
            cs_free(Instructions, Count);
        }
        if(TargetsData)
        {
            RetypeBlocks.insert(*Block.getAddress());
        }
    }
    cs_close(&Handle);

    std::set<gtirb::Addr> HighlowRelocations;
    if(const auto *Relocations = Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section, RelType] :
            *Relocations)
        {
            if(Type == "HIGHLOW")
            {
                HighlowRelocations.insert(gtirb::Addr(RawAddress));
            }
        }
    }

    // Some accidental short-Jcc blocks are not printable strings and their
    // random targets need not begin a DataBlock.  Select those blocks by the
    // ownership of their encoded bytes instead: IDA must cover the complete
    // block with adjacent explicit data directives, Ghidra must report no
    // overlapping instruction, and no relocation/pointer fact may claim any
    // byte.  Requiring an existing one-byte SymAddrConst at the disp8 keeps
    // this rule confined to the exact class which would otherwise print as a
    // numeric MASM jump after the false expression is removed.
    std::vector<AddressRange> ExactDataItems;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_exact_data_item_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            ExactDataItems.emplace_back(Begin, Begin + Size);
    }
    std::sort(ExactDataItems.begin(), ExactDataItems.end());
    std::vector<AddressRange> ExactDataCoverage;
    for(const AddressRange &Item : ExactDataItems)
    {
        if(ExactDataCoverage.empty()
           || ExactDataCoverage.back().second < Item.first)
            ExactDataCoverage.push_back(Item);
        else
            ExactDataCoverage.back().second =
                std::max(ExactDataCoverage.back().second, Item.second);
    }
    const auto IsCoveredByExactDataItems = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            ExactDataCoverage.begin(), ExactDataCoverage.end(), Begin,
            [](const AddressRange &Range, uint64_t Address) {
                return Range.second <= Address;
            });
        return It != ExactDataCoverage.end() && It->first <= Begin
               && End <= It->second;
    };

    std::vector<AddressRange> ExactDataVetoRanges = AnalyzerInstructionRanges;
    const auto AddExactDataVeto = [&](uint64_t Begin, uint64_t Size) {
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            ExactDataVetoRanges.emplace_back(Begin, Begin + Size);
    };
    for(auto &Tuple : *Program.getRelation("analyzer_pointer_slot"))
    {
        gtirb::Addr Address, Value;
        uint64_t Size;
        Tuple >> Address >> Value >> Size;
        (void)Value;
        AddExactDataVeto(static_cast<uint64_t>(Address), Size);
    }
    for(auto &Tuple : *Program.getRelation("analyzer_ida_offset_dword"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        AddExactDataVeto(static_cast<uint64_t>(Address), 4);
    }
    for(gtirb::Addr Address : HighlowRelocations)
        AddExactDataVeto(static_cast<uint64_t>(Address), 4);
    std::sort(ExactDataVetoRanges.begin(), ExactDataVetoRanges.end());
    std::vector<AddressRange> MergedExactDataVetoRanges;
    for(const AddressRange &Item : ExactDataVetoRanges)
    {
        if(MergedExactDataVetoRanges.empty()
           || MergedExactDataVetoRanges.back().second < Item.first)
            MergedExactDataVetoRanges.push_back(Item);
        else
            MergedExactDataVetoRanges.back().second =
                std::max(MergedExactDataVetoRanges.back().second, Item.second);
    }
    const auto HasExactDataVetoOverlap = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            MergedExactDataVetoRanges.begin(),
            MergedExactDataVetoRanges.end(), Begin,
            [](const AddressRange &Range, uint64_t Address) {
                return Range.second <= Address;
            });
        return It != MergedExactDataVetoRanges.end() && It->first < End;
    };

    size_t AnalyzerExactDataBranchBlocks = 0;
    if(auto *Sizes =
           Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
    {
        for(const gtirb::CodeBlock &Block : Module.code_blocks())
        {
            if(!Block.getAddress() || Block.getSize() < 2)
                continue;
            const uint64_t BlockBegin =
                static_cast<uint64_t>(*Block.getAddress());
            if(BlockBegin > std::numeric_limits<uint64_t>::max() - Block.getSize())
                continue;
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            if(!IsCoveredByExactDataItems(BlockBegin, BlockEnd)
               || HasExactDataVetoOverlap(BlockBegin, BlockEnd))
                continue;
            const gtirb::ByteInterval *ByteInterval = Block.getByteInterval();
            if(!ByteInterval || !ByteInterval->getAddress()
               || Block.getOffset() > ByteInterval->getSize()
               || Block.getSize() > ByteInterval->getSize() - Block.getOffset())
                continue;
            const auto Bytes = ByteInterval->rawBytes<const uint8_t>();
            bool HasFalseShortJcc = false;
            for(auto Expression : ByteInterval->findSymbolicExpressionsAtOffset(
                    Block.getOffset(), Block.getOffset() + Block.getSize()))
            {
                const uint64_t Offset = Expression.getOffset();
                auto SizeIt = Sizes->find(
                    gtirb::Offset(ByteInterval->getUUID(), Offset));
                if(SizeIt == Sizes->end() || SizeIt->second != 1
                   || Offset == 0 || Offset <= Block.getOffset()
                   || Offset >= Block.getOffset() + Block.getSize())
                    continue;
                const auto *Value = std::get_if<gtirb::SymAddrConst>(
                    &Expression.getSymbolicExpression());
                if(Value && Value->Sym && Value->Sym->getAddress()
                   && Value->Attributes.empty() && Bytes[Offset - 1] >= 0x70
                   && Bytes[Offset - 1] <= 0x7f)
                {
                    HasFalseShortJcc = true;
                    break;
                }
            }
            if(HasFalseShortJcc
               && RetypeBlocks.insert(*Block.getAddress()).second)
                ++AnalyzerExactDataBranchBlocks;
        }
    }

    std::vector<std::pair<uint64_t, uint64_t>> IdaExplicitDataRuns;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_explicit_data_run_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            const uint64_t Begin = static_cast<uint64_t>(Address);
            IdaExplicitDataRuns.emplace_back(Begin, Begin + Size);
        }
    }
    std::sort(IdaExplicitDataRuns.begin(), IdaExplicitDataRuns.end());
    std::vector<std::pair<uint64_t, uint64_t>> IdaCollapsedFunctionRanges;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_collapsed_function_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            const uint64_t Begin = static_cast<uint64_t>(Address);
            IdaCollapsedFunctionRanges.emplace_back(Begin, Begin + Size);
        }
    }
    std::sort(IdaCollapsedFunctionRanges.begin(), IdaCollapsedFunctionRanges.end());
    const ModuleByteReader DataReader(Module);

    const auto IsInsideIdaDataRun = [&](uint64_t Begin, uint64_t End) {
        auto It = std::upper_bound(
            IdaExplicitDataRuns.begin(), IdaExplicitDataRuns.end(), Begin,
            [](uint64_t Address, const auto &Range) { return Address < Range.first; });
        if(It == IdaExplicitDataRuns.begin())
        {
            return false;
        }
        --It;
        return It->first <= Begin && End <= It->second;
    };
    const auto HasAnalyzerInstruction = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            AnalyzerInstructionRanges.begin(), AnalyzerInstructionRanges.end(), Begin,
            [](const auto &Range, uint64_t Address) {
                return Range.second <= Address;
            });
        return It != AnalyzerInstructionRanges.end() && It->first < End;
    };
    const auto OverlapsIdaCollapsedFunction = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            IdaCollapsedFunctionRanges.begin(), IdaCollapsedFunctionRanges.end(), Begin,
            [](const auto &Range, uint64_t Address) {
                return Range.second <= Address;
            });
        return It != IdaCollapsedFunctionRanges.end() && It->first < End;
    };
    const auto IsInsidePrintableData = [&](uint64_t Begin, uint64_t End) {
        auto It = std::upper_bound(
            IdaExplicitDataRuns.begin(), IdaExplicitDataRuns.end(), Begin,
            [](uint64_t Address, const auto &Range) { return Address < Range.first; });
        if(It == IdaExplicitDataRuns.begin())
        {
            return false;
        }
        --It;
        if(Begin < It->first || It->second < End
           || !DataReader.printable(Begin, End - Begin))
        {
            return false;
        }
        uint64_t PrintableBegin = Begin;
        uint64_t PrintableEnd = End;
        while(PrintableBegin > It->first)
        {
            const auto Byte = DataReader.read(PrintableBegin - 1, 1);
            if(!Byte || *Byte < 0x20 || *Byte >= 0x7f)
            {
                break;
            }
            --PrintableBegin;
        }
        while(PrintableEnd < It->second)
        {
            const auto Byte = DataReader.read(PrintableEnd, 1);
            if(!Byte || *Byte < 0x20 || *Byte >= 0x7f)
            {
                break;
            }
            ++PrintableEnd;
        }
        return PrintableEnd - PrintableBegin >= 10;
    };

    // Printable bytes inside an analyzer data directive can decode as a short
    // Jcc and acquire a synthetic branch expression. Retype the complete
    // selected block only when IDA places all of it inside one explicit data
    // run, Ghidra reports no instruction anywhere in the block, and it does
    // not overlap an IDA-collapsed function. Merely deleting the expression
    // leaves pprinter emitting an unlabelled numeric jump that MASM rejects.
    size_t AnalyzerDataRunBranchBlocks = 0;
    csh DataDecoder = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &DataDecoder) == CS_ERR_OK)
    {
        cs_option(DataDecoder, CS_OPT_DETAIL, CS_OPT_ON);
        for(gtirb::CodeBlock &Block : Module.code_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
            {
                continue;
            }
            gtirb::ByteInterval *ByteInterval = Block.getByteInterval();
            if(!ByteInterval || !ByteInterval->getAddress()
               || Block.getOffset() > ByteInterval->getSize()
               || Block.getSize() > ByteInterval->getSize() - Block.getOffset())
            {
                continue;
            }
            cs_insn *Instructions = nullptr;
            const size_t Count = cs_disasm(
                DataDecoder,
                ByteInterval->rawBytes<const uint8_t>() + Block.getOffset(),
                Block.getSize(), static_cast<uint64_t>(*Block.getAddress()), 0,
                &Instructions);
            const uint64_t BlockBegin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            bool RetypeAnalyzerDataBlock = false;
            for(size_t Index = 0; Index < Count; ++Index)
            {
                const cs_insn &Instruction = Instructions[Index];
                if(!Instruction.detail || Instruction.size < 2)
                {
                    continue;
                }
                const uint8_t Opcode = Instruction.bytes[Instruction.size - 2];
                const bool IsShortConditionalBranch =
                    cs_insn_group(DataDecoder, &Instruction, CS_GRP_JUMP)
                    && Instruction.id != X86_INS_JMP
                    && 0x70 <= Opcode && Opcode <= 0x7f;
                const uint64_t Begin = Instruction.address;
                const uint64_t End = Begin + Instruction.size;
                if(!IsShortConditionalBranch || !IsInsideIdaDataRun(Begin, End)
                   || HasAnalyzerInstruction(Begin, End)
                   || OverlapsIdaCollapsedFunction(Begin, End)
                   || !IsInsidePrintableData(Begin, End))
                {
                    continue;
                }
                if(IsInsideIdaDataRun(BlockBegin, BlockEnd)
                   && !HasAnalyzerInstruction(BlockBegin, BlockEnd)
                   && !OverlapsIdaCollapsedFunction(BlockBegin, BlockEnd))
                {
                    RetypeAnalyzerDataBlock = true;
                    break;
                }
            }
            if(Instructions)
            {
                cs_free(Instructions, Count);
            }
            if(RetypeAnalyzerDataBlock
               && RetypeBlocks.insert(*Block.getAddress()).second)
            {
                ++AnalyzerDataRunBranchBlocks;
            }
        }
        cs_close(&DataDecoder);
    }

    size_t RetypedCount = 0;
    size_t RemovedExpressionCount = 0;
    for(gtirb::Addr Address : RetypeBlocks)
    {
        auto CodeBlocks = Module.findCodeBlocksAt(Address);
        if(CodeBlocks.empty())
        {
            continue;
        }
        gtirb::CodeBlock *CodeBlock = &*CodeBlocks.begin();
        gtirb::ByteInterval *ByteInterval = CodeBlock->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress())
        {
            continue;
        }

        const uint64_t Size = CodeBlock->getSize();
        const uint64_t BlockOffset = CodeBlock->getOffset();
        const gtirb::UUID BlockUuid = CodeBlock->getUUID();
        std::vector<uint64_t> RemoveExpressions;
        for(auto Expression : ByteInterval->findSymbolicExpressionsAtOffset(
                BlockOffset, BlockOffset + Size))
        {
            const uint64_t Offset = Expression.getOffset();
            const gtirb::Addr ExpressionAddress = *ByteInterval->getAddress() + Offset;
            if(!HighlowRelocations.count(ExpressionAddress))
            {
                RemoveExpressions.push_back(Offset);
            }
        }
        for(uint64_t Offset : RemoveExpressions)
        {
            if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            {
                Sizes->erase(gtirb::Offset(ByteInterval->getUUID(), Offset));
            }
            ByteInterval->removeSymbolicExpression(Offset);
            ++RemovedExpressionCount;
        }

        std::vector<gtirb::Symbol *> SymbolsToRebind;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            if(Symbol.getReferent<gtirb::CodeBlock>() == CodeBlock)
            {
                SymbolsToRebind.push_back(&Symbol);
            }
        }

        std::optional<uint64_t> Alignment;
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        if(Alignments)
        {
            if(auto It = Alignments->find(BlockUuid); It != Alignments->end())
            {
                Alignment = It->second;
                Alignments->erase(It);
            }
        }
        std::optional<std::string> Encoding;
        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        if(Encodings)
        {
            if(auto It = Encodings->find(BlockUuid); It != Encodings->end())
            {
                Encoding = It->second;
                Encodings->erase(It);
            }
        }

        std::set<gtirb::UUID> EmptyFunctions;
        auto *FunctionEntries =
            Module.getAuxData<gtirb::schema::FunctionEntries>();
        auto *FunctionBlocks =
            Module.getAuxData<gtirb::schema::FunctionBlocks>();
        auto *FunctionNames =
            Module.getAuxData<gtirb::schema::FunctionNames>();
        if(FunctionEntries)
        {
            for(auto &[FunctionUuid, Entries] : *FunctionEntries)
            {
                Entries.erase(BlockUuid);
                if(Entries.empty())
                {
                    EmptyFunctions.insert(FunctionUuid);
                }
            }
        }
        if(FunctionBlocks)
        {
            for(auto &[FunctionUuid, Blocks] : *FunctionBlocks)
            {
                Blocks.erase(BlockUuid);
            }
        }
        for(const gtirb::UUID &FunctionUuid : EmptyFunctions)
        {
            FunctionEntries->erase(FunctionUuid);
            if(FunctionBlocks)
            {
                FunctionBlocks->erase(FunctionUuid);
            }
            if(FunctionNames)
            {
                FunctionNames->erase(FunctionUuid);
            }
        }

        if(gtirb::IR *Ir = Module.getIR())
        {
            gtirb::removeVertex(CodeBlock, Ir->getCFG());
        }
        ByteInterval->removeBlock(CodeBlock);
        gtirb::DataBlock *DataBlock =
            ByteInterval->addBlock<gtirb::DataBlock>(Context, BlockOffset, Size);
        for(gtirb::Symbol *Symbol : SymbolsToRebind)
        {
            Symbol->setReferent(DataBlock);
        }
        if(Alignment && Alignments)
        {
            (*Alignments)[DataBlock->getUUID()] = *Alignment;
        }
        if(Encoding && Encodings)
        {
            (*Encodings)[DataBlock->getUUID()] = *Encoding;
        }
        ++RetypedCount;
    }
    if(RetypedCount != 0 || AnalyzerDataRunBranchBlocks != 0
       || AnalyzerExactDataBranchBlocks != 0)
    {
        std::cerr << "INFO: Retyped " << RetypedCount
                  << " residual short branches to exact data targets; removed "
                  << RemovedExpressionCount << " non-relocation expressions ("
                  << AnalyzerDataRunBranchBlocks
                  << " analyzer-data short-branch blocks, "
                  << AnalyzerExactDataBranchBlocks
                  << " exact-data pseudo-branch blocks)\n";
    }
}

// Project only the exact E8/E9 contract consumed by the late PE relative-data
// materializer. Native decoding and live ownership are checked by the caller.
static std::map<uint64_t, ddisasm::PeDeferredRel32>
deferredPeRel32Operands(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    std::map<uint64_t, ddisasm::PeDeferredRel32> DeferredRel32;
    std::set<uint64_t> ConflictingRel32;
    if(Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::X64)
        if(auto *Rel32 = Program.getRelation("analyzer_pcrel_operand_final"))
            for(auto &Tuple : *Rel32)
            {
                gtirb::Addr Field, Target, Instruction;
                uint64_t Size;
                std::string Kind;
                Tuple >> Field >> Target >> Instruction >> Size >> Kind;
                const uint64_t Begin = static_cast<uint64_t>(Instruction);
                if(Size != 5 || Begin > UINT64_MAX - 5
                   || Field != Instruction + 1 || (Kind != "call" && Kind != "jump")
                   || ConflictingRel32.count(Begin)) continue;
                const auto [It, New] = DeferredRel32.emplace(
                    Begin, ddisasm::PeDeferredRel32{static_cast<uint64_t>(Target), Kind == "call"});
                if(!New && (It->second.Target != static_cast<uint64_t>(Target)
                            || It->second.Call != (Kind == "call")))
                {
                    DeferredRel32.erase(It);
                    ConflictingRel32.insert(Begin);
                }
            }
    return DeferredRel32;
}

// Recover listing-confirmed spans only when the selected data representation
// is not already handled by the layout-safe relative-data materializer.
// Query live indexes instead of rescanning all owners for every candidate.
void recoverAnalyzerMissingFunctions(gtirb::Context &Context, gtirb::Module &Module,
                                     souffle::SouffleProgram &Program)
{
    auto *MissingSpans = Program.getRelation("analyzer_missing_reached_function_span");
    TransformStageTimer Timer("recoverAnalyzerMissingFunctions", MissingSpans->size());
    size_t Recovered = 0;
    size_t SkippedPartialOverlap = 0;
    size_t PreservedRel32Encodings = 0;
    ddisasm::SymbolicExpressionIntervals Rel32Fields(Module);
    const auto DeferredRel32 = deferredPeRel32Operands(Module, Program);
    for(auto &Tuple : *MissingSpans)
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size == 0)
        {
            continue;
        }

        // A listing describes instructions, not a mandate to replace an
        // already relocatable explicit encoding and its anchor ownership.
        if(ddisasm::canPreservePeRel32DataEncoding(
               Module, Rel32Fields, static_cast<uint64_t>(Address), Size,
               true, &DeferredRel32))
        {
            ddisasm::peIdaTrace().range(Module, "late-functions", "joined-evidence",
                "preserved-rel32", uint64_t(Address), Size);
            ++PreservedRel32Encodings;
            continue;
        }

        auto Intervals = Module.findByteIntervalsOn(Address);
        if(Intervals.empty())
        {
            continue;
        }
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || Address + Size > *ByteInterval.getAddress() + ByteInterval.getSize())
        {
            continue;
        }

        const gtirb::Addr End = Address + Size;
        std::vector<gtirb::CodeBlock *> CodeToRemove;
        std::vector<gtirb::DataBlock *> DataToRemove;
        struct PendingDataFragment
        {
            gtirb::DataBlock *Source;
            gtirb::Addr Begin;
            uint64_t Size;
        };
        std::vector<PendingDataFragment> PendingDataFragments;
        bool PartialOverlap = false;
        for(gtirb::CodeBlock *Block :
            ddisasm::findBlocksIntersectingRange<gtirb::CodeBlock>(ByteInterval, Address, End))
        {
            const gtirb::Addr BlockEnd = *Block->getAddress() + Block->getSize();
            if(*Block->getAddress() < Address || End < BlockEnd)
            {
                PartialOverlap = true;
                break;
            }
            CodeToRemove.push_back(Block);
        }
        if(!PartialOverlap)
        {
            for(gtirb::DataBlock *Block :
                ddisasm::findBlocksIntersectingRange<gtirb::DataBlock>(ByteInterval, Address, End))
            {
                const gtirb::Addr BlockEnd = *Block->getAddress() + Block->getSize();
                DataToRemove.push_back(Block);
                if(*Block->getAddress() < Address)
                {
                    PendingDataFragments.push_back(
                        {Block, *Block->getAddress(),
                         static_cast<uint64_t>(Address - *Block->getAddress())});
                }
                if(End < BlockEnd)
                {
                    PendingDataFragments.push_back(
                        {Block, End, static_cast<uint64_t>(BlockEnd - End)});
                }
            }
        }
        if(PartialOverlap || DataToRemove.empty())
        {
            ddisasm::peIdaTrace().range(Module, "late-functions", "joined-evidence",
                PartialOverlap ? "rejected-partial" : "no-data-owner",
                uint64_t(Address), Size, false);
            SkippedPartialOverlap += PartialOverlap ? 1 : 0;
            continue;
        }

        ddisasm::peIdaTrace().range(Module, "late-functions", "joined-evidence",
            "before", uint64_t(Address), Size);
        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        struct DataFragment
        {
            gtirb::Addr Begin;
            uint64_t Size;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<DataFragment> DataFragments;
        DataFragments.reserve(PendingDataFragments.size());
        for(const PendingDataFragment &Pending : PendingDataFragments)
        {
            DataFragment Fragment{Pending.Begin, Pending.Size, std::nullopt, std::nullopt};
            if(Encodings)
            {
                if(auto It = Encodings->find(Pending.Source->getUUID()); It != Encodings->end())
                {
                    Fragment.Encoding = It->second;
                }
            }
            if(Alignments && Pending.Begin == *Pending.Source->getAddress())
            {
                if(auto It = Alignments->find(Pending.Source->getUUID()); It != Alignments->end())
                {
                    Fragment.Alignment = It->second;
                }
            }
            DataFragments.push_back(std::move(Fragment));
        }
        std::optional<uint64_t> Alignment;
        for(gtirb::CodeBlock *Block : CodeToRemove)
        {
            if(Alignments)
            {
                if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
                {
                    if(*Block->getAddress() == Address)
                    {
                        Alignment = It->second;
                    }
                    Alignments->erase(It);
                }
            }
            ByteInterval.removeBlock(Block);
        }
        for(gtirb::DataBlock *Block : DataToRemove)
        {
            if(Encodings)
            {
                Encodings->erase(Block->getUUID());
            }
            if(Alignments)
            {
                if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
                {
                    if(*Block->getAddress() == Address)
                    {
                        Alignment = It->second;
                    }
                    Alignments->erase(It);
                }
            }
            ByteInterval.removeBlock(Block);
        }
        for(const DataFragment &Fragment : DataFragments)
        {
            const uint64_t FragmentOffset = Fragment.Begin - *ByteInterval.getAddress();
            gtirb::DataBlock *PreservedBlock = ByteInterval.addBlock<gtirb::DataBlock>(
                Context, FragmentOffset, Fragment.Size);
            if(Fragment.Encoding && Encodings)
            {
                (*Encodings)[PreservedBlock->getUUID()] = *Fragment.Encoding;
            }
            if(Fragment.Alignment && Alignments)
            {
                (*Alignments)[PreservedBlock->getUUID()] = *Fragment.Alignment;
            }
        }
        const uint64_t Offset = Address - *ByteInterval.getAddress();
        gtirb::CodeBlock *RecoveredBlock = ByteInterval.addBlock<gtirb::CodeBlock>(
            Context, Offset, Size, gtirb::DecodeMode::Default);
        if(Alignment && Alignments)
        {
            (*Alignments)[RecoveredBlock->getUUID()] = *Alignment;
        }
        ddisasm::peIdaTrace().range(Module, "late-functions", "joined-evidence",
            "after", uint64_t(Address), Size);
        ++Recovered;
    }
    if(Recovered != 0 || SkippedPartialOverlap != 0 || PreservedRel32Encodings != 0)
    {
        std::cerr << "INFO: Recovered " << Recovered
                  << " missing analyzer-reached procedure spans as code; skipped "
                  << SkippedPartialOverlap << " partial overlaps; preserved "
                  << PreservedRel32Encodings << " data encodings for rel32 materialization\n";
    }
}

// Recover complete Ghidra basic-block graphs rooted at a structurally verified
// function-pointer-table entry.  The Datalog relation follows only
// jump/fallthrough edges, never calls.  Process address-contiguous graph runs
// atomically so an accidental surviving instruction which crosses an analyzer
// block boundary cannot prevent recovery of the surrounding real code.
template <typename BlockType>
void rebindIndexedSymbol(gtirb::Module &Module, gtirb::Symbol *Symbol,
                         BlockType *Referent, bool AtEnd,
                         gtirb::Addr ExpectedAddress, const char *Operation);

std::vector<std::pair<uint64_t, uint64_t>>
recoverAnalyzerStrongFlowBlocks(gtirb::Context &Context, gtirb::Module &Module,
                                souffle::SouffleProgram &Program)
{
    struct AnalyzerBlock
    {
        uint64_t Begin;
        uint64_t Size;
        // A raw/analyzer-flow-proved block is already a complete basic block.
        // Keep it atomic instead of coalescing it with an adjacent Datalog
        // candidate: one unrelated partial overlap must not suppress recovery
        // of this independently proved span.
        bool Atomic;
    };
    std::set<std::pair<uint64_t, uint64_t>> AddressTakenCallBlocks;
    for(auto &Tuple : *Program.getRelation("analyzer_address_taken_call_block"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            AddressTakenCallBlocks.emplace(static_cast<uint64_t>(Address), Size);
        }
    }
    // A complete analyzer block may replace mixed data/code coverage only
    // when it has ownership evidence independent of the flow decoder.  Data
    // references originating in analyzer-owned records are exported as target
    // addresses; keeping this relation alive through the native transforms
    // prevents an arbitrary temporary data gap from becoming an atomic code
    // recovery candidate.
    std::set<uint64_t> AnalyzerDataObjectAddresses;
    if(souffle::Relation *Relation =
           Program.getRelation("analyzer_data_object_address_final"))
    {
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Target;
            Tuple >> Target;
            AnalyzerDataObjectAddresses.insert(
                static_cast<uint64_t>(Target));
        }
    }
    std::set<uint64_t> AnalyzerDataXrefTargets;
    if(souffle::Relation *Relation =
           Program.getRelation("analyzer_data_xref_final"))
    {
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Source, Target;
            Tuple >> Source >> Target;
            (void)Source;
            AnalyzerDataXrefTargets.insert(static_cast<uint64_t>(Target));
        }
    }
    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple : *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            AnalyzerInstructions.emplace(static_cast<uint64_t>(Address), Size);
        }
    }
    std::vector<AnalyzerBlock> Blocks;
    for(auto &Tuple : *Program.getRelation("analyzer_missing_strong_flow_block"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            Blocks.push_back({static_cast<uint64_t>(Address), Size, false});
        }
    }

    // The weighted inference can retain pieces of a real basic block as data
    // when absolute operands or a stale resynchronization dominate its score.
    // Recover such a block without relying on that score only when the raw byte
    // stream exactly matches Ghidra's complete instruction lattice and a raw
    // direct control transfer agrees with Ghidra's independently exported flow
    // edge.  An explicit IDA data item is a hard conflict and is never consumed.
    std::map<uint64_t, std::set<uint64_t>> AnalyzerFlowTargets;
    for(auto &Tuple : *Program.getRelation("analyzer_intra_code_edge"))
    {
        gtirb::Addr From, To;
        Tuple >> From >> To;
        AnalyzerFlowTargets[static_cast<uint64_t>(From)].insert(
            static_cast<uint64_t>(To));
    }
    // Keep the instruction-local target proof as well.  The block TSV may
    // omit a flow-destination class even though the operand exporter records
    // the exact direct target.  Requiring the raw Capstone operand to agree
    // with either independent analyzer fact preserves the same invariant and
    // avoids making recovery depend on one exporter column.
    std::map<uint64_t, std::set<uint64_t>> AnalyzerInstructionFlowTargets;
    for(auto &Tuple : *Program.getRelation("analyzer_pcrel_operand_final"))
    {
        gtirb::Addr Operand, Target, Instruction;
        uint64_t InstructionSize;
        std::string Kind;
        Tuple >> Operand >> Target >> Instruction >> InstructionSize >> Kind;
        (void)Operand;
        if(InstructionSize != 0)
            AnalyzerInstructionFlowTargets[
                static_cast<uint64_t>(Instruction)]
                .insert(static_cast<uint64_t>(Target));
    }
    for(auto &Tuple : *Program.getRelation("analyzer_rel32_operand_final"))
    {
        gtirb::Addr Operand, Target;
        std::string Kind;
        Tuple >> Operand >> Target >> Kind;
        const uint64_t OperandAddress = static_cast<uint64_t>(Operand);
        if(OperandAddress != 0 && (Kind == "call" || Kind == "jump"))
            AnalyzerInstructionFlowTargets[OperandAddress - 1].insert(
                static_cast<uint64_t>(Target));
    }
    using AddressRange = std::pair<uint64_t, uint64_t>;
    std::vector<AddressRange> IdaExactDataRanges;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_exact_data_item_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            IdaExactDataRanges.emplace_back(Begin, Begin + Size);
    }
    std::sort(IdaExactDataRanges.begin(), IdaExactDataRanges.end());
    std::vector<AddressRange> IdaCollapsedFunctionRanges;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_collapsed_function_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            IdaCollapsedFunctionRanges.emplace_back(Begin, Begin + Size);
    }
    std::sort(IdaCollapsedFunctionRanges.begin(),
              IdaCollapsedFunctionRanges.end());
    const auto OverlapsIdaExactData = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            IdaExactDataRanges.begin(), IdaExactDataRanges.end(), Begin,
            [](const AddressRange &Item, uint64_t Address) {
                return Item.second <= Address;
            });
        return It != IdaExactDataRanges.end() && It->first < End;
    };
    const auto IsInsideIdaCollapsedFunction = [&](uint64_t Begin,
                                                   uint64_t End) {
        auto It = std::upper_bound(
            IdaCollapsedFunctionRanges.begin(),
            IdaCollapsedFunctionRanges.end(), Begin,
            [](uint64_t Address, const AddressRange &Range) {
                return Address < Range.first;
            });
        if(It == IdaCollapsedFunctionRanges.begin())
            return false;
        --It;
        return It->first <= Begin && End <= It->second;
    };
    std::set<std::pair<uint64_t, uint64_t>> ExistingExactCode;
    std::vector<AddressRange> ExistingCodeRanges;
    std::vector<AddressRange> ExistingDataRanges;
    for(const gtirb::CodeBlock &Block : Module.code_blocks())
    {
        if(Block.getAddress() && Block.getSize() != 0)
        {
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            ExistingExactCode.emplace(
                Begin, Block.getSize());
            if(Begin <= std::numeric_limits<uint64_t>::max() - Block.getSize())
                ExistingCodeRanges.emplace_back(Begin,
                                                Begin + Block.getSize());
        }
    }
    for(const gtirb::DataBlock &Block : Module.data_blocks())
    {
        if(Block.getAddress() && Block.getSize() != 0)
        {
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            if(Begin <= std::numeric_limits<uint64_t>::max() - Block.getSize())
                ExistingDataRanges.emplace_back(Begin, Begin + Block.getSize());
        }
    }
    std::sort(ExistingCodeRanges.begin(), ExistingCodeRanges.end());
    std::sort(ExistingDataRanges.begin(), ExistingDataRanges.end());
    const auto HasDataOverlap = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            ExistingDataRanges.begin(), ExistingDataRanges.end(), Begin,
            [](const AddressRange &Item, uint64_t Address) {
                return Item.second <= Address;
            });
        return It != ExistingDataRanges.end() && It->first < End;
    };
    const auto HasCompleteCodeCoverage = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            ExistingCodeRanges.begin(), ExistingCodeRanges.end(), Begin,
            [](const AddressRange &Item, uint64_t Address) {
                return Item.second <= Address;
            });
        uint64_t CoveredThrough = Begin;
        for(; It != ExistingCodeRanges.end() && It->first <= CoveredThrough;
            ++It)
        {
            CoveredThrough = std::max(CoveredThrough, It->second);
            if(CoveredThrough >= End)
                return true;
        }
        return CoveredThrough >= End;
    };

    std::set<std::pair<uint64_t, uint64_t>> ExistingCandidates;
    for(const AnalyzerBlock &Block : Blocks)
        ExistingCandidates.emplace(Block.Begin, Block.Size);
    std::map<uint64_t, uint64_t> AnalyzerBlockSizes;
    std::set<uint64_t> AmbiguousAnalyzerBlockSizes;
    for(auto &Tuple : *Program.getRelation("analyzer_code_block_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size == 0)
            continue;
        auto [It, Inserted] = AnalyzerBlockSizes.emplace(Begin, Size);
        if(!Inserted && It->second != Size)
            AmbiguousAnalyzerBlockSizes.insert(Begin);
    }
    size_t ExactFlowCandidates = 0;
    csh ProofDecoder = 0;
    if(Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::IA32
       && cs_open(CS_ARCH_X86, CS_MODE_32, &ProofDecoder) == CS_ERR_OK)
    {
        cs_option(ProofDecoder, CS_OPT_DETAIL, CS_OPT_ON);
        for(auto &Tuple : *Program.getRelation("analyzer_code_block_final"))
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Begin = static_cast<uint64_t>(Address);
            if(Size == 0 || Size > 4096
               || Begin > std::numeric_limits<uint64_t>::max() - Size)
                continue;
            const uint64_t End = Begin + Size;
            const bool HasDirectAddressReference =
                AnalyzerDataXrefTargets.count(Begin) != 0
                || AnalyzerDataObjectAddresses.count(Begin) != 0;
            // A compiler-generated thunk can be embedded in a larger IDA
            // record while a sibling pointer table addresses each thunk.
            // Recover the one missing head only when it leads immediately
            // into at least two already-selected, independently addressed
            // analyzer blocks.  This excludes accidental short JMP opcodes
            // in strings/records without relying on project addresses.
            bool HasAddressTakenThunkRun = HasDirectAddressReference;
            uint64_t Successor = End;
            for(size_t Index = 0; HasAddressTakenThunkRun && Index < 2;
                ++Index)
            {
                auto Next = AnalyzerBlockSizes.find(Successor);
                if(Next == AnalyzerBlockSizes.end()
                   || AmbiguousAnalyzerBlockSizes.count(Successor) != 0
                   || Next->second == 0 || Next->second > 16
                   || ExistingExactCode.count({Successor, Next->second}) == 0
                   || (AnalyzerDataXrefTargets.count(Successor) == 0
                       && AnalyzerDataObjectAddresses.count(Successor) == 0))
                {
                    HasAddressTakenThunkRun = false;
                    break;
                }
                Successor += Next->second;
            }
            const bool HasIndependentCodeOwnership =
                IsInsideIdaCollapsedFunction(Begin, End)
                || AddressTakenCallBlocks.count({Begin, Size}) != 0
                || HasAddressTakenThunkRun;
            const bool HasIdaDataConflict = OverlapsIdaExactData(Begin, End);
            // A tiny analyzer basic block whose exported successor is a
            // direct jump may be embedded in an IDA data record (a common
            // compiler thunk form).  Let it reach the raw decoder even when
            // the address-taken relation was folded into the surrounding
            // record.  Acceptance below still requires an exact full-span
            // Ghidra/Capstone lattice and a terminal JMP whose decoded target
            // equals the independently exported block-flow target.
            const bool MayBeAnalyzerTailJump =
                Size <= 16 && HasIndependentCodeOwnership;
            // Do not discard a block merely because the weighted Datalog
            // pass already nominated it.  The nomination is non-atomic and
            // can be lost when an adjacent incomplete run is rejected.  A
            // complete raw/analyzer lattice with independently proved flow
            // upgrades the same span to an atomic candidate below; sorting
            // and de-duplication retain that stronger form.
            if(ExistingExactCode.count({Begin, Size}) != 0
               // A complete selected code partition already carries the same
               // execution semantics.  Replacing it with one analyzer-sized
               // block only destroys valid internal targets/CFG boundaries;
               // atomic recovery is reserved for spans with an actual code
               // coverage gap.
               || HasCompleteCodeCoverage(Begin, End)
               || !HasDataOverlap(Begin, End)
               || (!HasIndependentCodeOwnership && !MayBeAnalyzerTailJump)
               || (HasIdaDataConflict && !MayBeAnalyzerTailJump))
                continue;
            auto Intervals = Module.findByteIntervalsOn(Address);
            if(Intervals.empty())
                continue;
            gtirb::ByteInterval &ByteInterval = *Intervals.begin();
            if(!ByteInterval.getAddress()
               || Begin < static_cast<uint64_t>(*ByteInterval.getAddress())
               || End > static_cast<uint64_t>(*ByteInterval.getAddress())
                            + ByteInterval.getSize())
                continue;
            const uint64_t Offset =
                Begin - static_cast<uint64_t>(*ByteInterval.getAddress());
            cs_insn *Instructions = nullptr;
            const size_t Count = cs_disasm(
                ProofDecoder,
                ByteInterval.rawBytes<const uint8_t>() + Offset, Size, Begin, 0,
                &Instructions);
            bool ExactLattice = Count != 0;
            bool HasProvenDirectFlow = false;
            bool HasProvenTerminalDirectJump = false;
            uint64_t Cursor = Begin;
            for(size_t Index = 0; ExactLattice && Index < Count; ++Index)
            {
                const cs_insn &Instruction = Instructions[Index];
                auto AnalyzerInstruction =
                    AnalyzerInstructions.find(Instruction.address);
                if(Instruction.address != Cursor || Instruction.size == 0
                   || !Instruction.detail
                   || AnalyzerInstruction == AnalyzerInstructions.end()
                   || AnalyzerInstruction->second != Instruction.size)
                {
                    ExactLattice = false;
                    break;
                }
                Cursor += Instruction.size;
                const bool DirectControlTransfer =
                    cs_insn_group(ProofDecoder, &Instruction, CS_GRP_JUMP)
                    || cs_insn_group(ProofDecoder, &Instruction, CS_GRP_CALL);
                const cs_x86 &X86 = Instruction.detail->x86;
                bool InstructionHasProvenDirectFlow = false;
                if(DirectControlTransfer
                   && (X86.encoding.imm_size == 1
                       || X86.encoding.imm_size == 4))
                {
                    for(size_t OperandIndex = 0;
                        OperandIndex < X86.op_count; ++OperandIndex)
                    {
                        if(X86.operands[OperandIndex].type == X86_OP_IMM
                           && X86.operands[OperandIndex].imm >= 0
                            && (AnalyzerFlowTargets[Begin].count(
                                    static_cast<uint64_t>(
                                        X86.operands[OperandIndex].imm))
                                    != 0
                                || AnalyzerInstructionFlowTargets[
                                       Instruction.address]
                                           .count(static_cast<uint64_t>(
                                               X86.operands[OperandIndex].imm))
                                       != 0))
                        {
                            HasProvenDirectFlow = true;
                            InstructionHasProvenDirectFlow = true;
                        }
                    }
                }
                if(Index + 1 == Count && Instruction.id == X86_INS_JMP
                   && InstructionHasProvenDirectFlow)
                    HasProvenTerminalDirectJump = true;
            }
            ExactLattice = ExactLattice && Cursor == End;
            if(Instructions)
                cs_free(Instructions, Count);
            if(!ExactLattice || !HasProvenDirectFlow
               || (HasIdaDataConflict && !HasProvenTerminalDirectJump))
            {
                continue;
            }
            Blocks.push_back({Begin, Size, true});
            ExistingCandidates.emplace(Begin, Size);
            ++ExactFlowCandidates;
        }
        cs_close(&ProofDecoder);
    }
    std::sort(Blocks.begin(), Blocks.end(), [](const auto &Left, const auto &Right) {
        if(Left.Begin != Right.Begin)
        {
            return Left.Begin < Right.Begin;
        }
        if(Left.Size != Right.Size)
            return Left.Size < Right.Size;
        return Left.Atomic > Right.Atomic;
    });
    Blocks.erase(std::unique(Blocks.begin(), Blocks.end(), [](const auto &Left,
                                                              const auto &Right) {
                     return Left.Begin == Right.Begin && Left.Size == Right.Size;
                 }),
                 Blocks.end());

    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    size_t RecoveredBlocks = 0;
    size_t SkippedRuns = 0;
    std::vector<std::pair<uint64_t, uint64_t>> RecoveredRanges;
    for(size_t First = 0; First < Blocks.size();)
    {
        size_t Last = First + 1;
        uint64_t RunBegin = Blocks[First].Begin;
        uint64_t RunEnd = RunBegin + Blocks[First].Size;
        while(!Blocks[First].Atomic && Last < Blocks.size()
              && !Blocks[Last].Atomic && Blocks[Last].Begin == RunEnd)
        {
            RunEnd += Blocks[Last].Size;
            ++Last;
        }

        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(RunBegin));
        if(Intervals.empty())
        {
            ++SkippedRuns;
            First = Last;
            continue;
        }
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || RunEnd > static_cast<uint64_t>(*ByteInterval.getAddress())
                           + ByteInterval.getSize())
        {
            ++SkippedRuns;
            First = Last;
            continue;
        }

        std::vector<gtirb::CodeBlock *> CodeToRemove;
        std::vector<gtirb::DataBlock *> DataToRemove;
        std::vector<std::pair<uint64_t, uint64_t>> Coverage;
        bool PartialCodeOverlap = false;
        for(gtirb::CodeBlock *Candidate :
            ddisasm::findBlocksIntersectingRange<gtirb::CodeBlock>(
                ByteInterval, gtirb::Addr(RunBegin), gtirb::Addr(RunEnd)))
        {
            gtirb::CodeBlock &Block = *Candidate;
            if(!Block.getAddress())
            {
                continue;
            }
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin < RunEnd && RunBegin < End)
            {
                if(Begin < RunBegin || RunEnd < End)
                {
                    PartialCodeOverlap = true;
                    break;
                }
                CodeToRemove.push_back(&Block);
                Coverage.emplace_back(Begin, End);
            }
        }
        if(PartialCodeOverlap)
        {
            ++SkippedRuns;
            First = Last;
            continue;
        }

        struct DataFragment
        {
            uint64_t Begin;
            uint64_t Size;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<DataFragment> Fragments;
        std::optional<uint64_t> RecoveredAlignment;
        for(gtirb::DataBlock *Candidate :
            ddisasm::findBlocksIntersectingRange<gtirb::DataBlock>(
                ByteInterval, gtirb::Addr(RunBegin), gtirb::Addr(RunEnd)))
        {
            gtirb::DataBlock &Block = *Candidate;
            if(!Block.getAddress())
            {
                continue;
            }
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin >= RunEnd || RunBegin >= End)
            {
                continue;
            }
            DataToRemove.push_back(&Block);
            Coverage.emplace_back(std::max(Begin, RunBegin), std::min(End, RunEnd));

            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
            if(Encodings)
            {
                if(auto It = Encodings->find(Block.getUUID()); It != Encodings->end())
                {
                    Encoding = It->second;
                }
            }
            if(Alignments)
            {
                if(auto It = Alignments->find(Block.getUUID()); It != Alignments->end())
                {
                    Alignment = It->second;
                }
            }
            if(Begin < RunBegin)
            {
                Fragments.push_back(
                    {Begin, RunBegin - Begin, Encoding, Alignment});
            }
            else if(Begin == RunBegin && Alignment)
            {
                RecoveredAlignment = Alignment;
            }
            if(RunEnd < End)
            {
                Fragments.push_back(
                    {RunEnd, End - RunEnd, Encoding, std::nullopt});
            }
        }

        std::sort(Coverage.begin(), Coverage.end());
        uint64_t CoveredEnd = RunBegin;
        for(const auto &[Begin, End] : Coverage)
        {
            if(Begin > CoveredEnd)
            {
                break;
            }
            CoveredEnd = std::max(CoveredEnd, End);
        }
        if(CoveredEnd < RunEnd || DataToRemove.empty())
        {
            ++SkippedRuns;
            First = Last;
            continue;
        }

        struct PreservedSymbol
        {
            gtirb::Symbol *Symbol;
            gtirb::Addr Address;
            bool AtEnd;
        };
        std::set<gtirb::UUID> RemovedUuids;
        for(const gtirb::CodeBlock *Block : CodeToRemove)
            RemovedUuids.insert(Block->getUUID());
        for(const gtirb::DataBlock *Block : DataToRemove)
            RemovedUuids.insert(Block->getUUID());
        std::vector<PreservedSymbol> PreservedSymbols;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            const gtirb::Node *Referent =
                Symbol.getReferent<gtirb::CodeBlock>();
            if(!Referent)
                Referent = Symbol.getReferent<gtirb::DataBlock>();
            if(Referent && RemovedUuids.count(Referent->getUUID()) != 0
               && Symbol.getAddress())
            {
                PreservedSymbols.push_back(
                    {&Symbol, *Symbol.getAddress(), Symbol.getAtEnd()});
            }
        }
        // Keep every Symbol node alive and indexed while its old referent is
        // detached.  It is rebound below after the replacement partition is
        // complete; this preserves symbol UUIDs and Module indices.
        for(const PreservedSymbol &Item : PreservedSymbols)
        {
            if(!Module.removeSymbol(Item.Symbol))
                throw std::runtime_error(
                    "strong-flow recovery: failed to detach symbol");
            Item.Symbol->setAtEnd(false);
            Item.Symbol->setAddress(Item.Address);
            Module.addSymbol(Item.Symbol);
        }

        for(gtirb::CodeBlock *Block : CodeToRemove)
        {
            if(Alignments)
            {
                if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
                {
                    if(static_cast<uint64_t>(*Block->getAddress()) == RunBegin)
                    {
                        RecoveredAlignment = It->second;
                    }
                    Alignments->erase(It);
                }
            }
            ByteInterval.removeBlock(Block);
        }
        for(gtirb::DataBlock *Block : DataToRemove)
        {
            if(Encodings)
            {
                Encodings->erase(Block->getUUID());
            }
            if(Alignments)
            {
                Alignments->erase(Block->getUUID());
            }
            ByteInterval.removeBlock(Block);
        }
        std::vector<gtirb::DataBlock *> NewDataBlocks;
        std::vector<gtirb::CodeBlock *> NewCodeBlocks;
        for(const DataFragment &Fragment : Fragments)
        {
            gtirb::DataBlock *Data = ByteInterval.addBlock<gtirb::DataBlock>(
                Context, Fragment.Begin - static_cast<uint64_t>(*ByteInterval.getAddress()),
                Fragment.Size);
            if(Fragment.Encoding && Encodings)
            {
                (*Encodings)[Data->getUUID()] = *Fragment.Encoding;
            }
            if(Fragment.Alignment && Alignments)
            {
                (*Alignments)[Data->getUUID()] = *Fragment.Alignment;
            }
            NewDataBlocks.push_back(Data);
        }
        size_t CreatedBlocks = 0;
        for(size_t Index = First; Index < Last; ++Index)
        {
            const uint64_t BlockBegin = Blocks[Index].Begin;
            const uint64_t BlockEnd = BlockBegin + Blocks[Index].Size;
            std::vector<std::pair<uint64_t, uint64_t>> Partitions;
            if(AddressTakenCallBlocks.count({BlockBegin, Blocks[Index].Size}) != 0)
            {
                uint64_t Cursor = BlockBegin;
                while(Cursor < BlockEnd)
                {
                    auto Instruction = AnalyzerInstructions.find(Cursor);
                    if(Instruction == AnalyzerInstructions.end()
                       || Instruction->second > BlockEnd - Cursor)
                    {
                        Partitions.clear();
                        break;
                    }
                    Partitions.emplace_back(Cursor, Instruction->second);
                    Cursor += Instruction->second;
                }
                if(Cursor != BlockEnd)
                {
                    Partitions.clear();
                }
            }
            if(Partitions.empty())
            {
                Partitions.emplace_back(BlockBegin, Blocks[Index].Size);
            }
            for(const auto &[Begin, Size] : Partitions)
            {
                gtirb::CodeBlock *Code = ByteInterval.addBlock<gtirb::CodeBlock>(
                    Context,
                    Begin - static_cast<uint64_t>(*ByteInterval.getAddress()),
                    Size, gtirb::DecodeMode::Default);
                if(Index == First && Begin == BlockBegin
                   && RecoveredAlignment && Alignments)
                {
                    (*Alignments)[Code->getUUID()] = *RecoveredAlignment;
                }
                NewCodeBlocks.push_back(Code);
                ++CreatedBlocks;
            }
        }

        const auto FindCodeReferent = [&](gtirb::Addr Address, bool AtEnd) {
            gtirb::CodeBlock *Found = nullptr;
            for(gtirb::CodeBlock *Block : NewCodeBlocks)
            {
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block->getAddress());
                const uint64_t End = Begin + Block->getSize();
                if((!AtEnd && Address == gtirb::Addr(Begin))
                   || (AtEnd && Address == gtirb::Addr(End)))
                {
                    if(Found)
                        return static_cast<gtirb::CodeBlock *>(nullptr);
                    Found = Block;
                }
            }
            return Found;
        };
        const auto FindDataReferent = [&](gtirb::Addr Address, bool AtEnd) {
            gtirb::DataBlock *Found = nullptr;
            for(gtirb::DataBlock *Block : NewDataBlocks)
            {
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block->getAddress());
                const uint64_t End = Begin + Block->getSize();
                if((!AtEnd && Address == gtirb::Addr(Begin))
                   || (AtEnd && Address == gtirb::Addr(End)))
                {
                    if(Found)
                        return static_cast<gtirb::DataBlock *>(nullptr);
                    Found = Block;
                }
            }
            return Found;
        };
        for(const PreservedSymbol &Item : PreservedSymbols)
        {
            if(gtirb::CodeBlock *Referent =
                   FindCodeReferent(Item.Address, Item.AtEnd))
            {
                rebindIndexedSymbol(Module, Item.Symbol, Referent, Item.AtEnd,
                                    Item.Address,
                                    "recoverAnalyzerStrongFlowBlocks");
            }
            else if(gtirb::DataBlock *Referent =
                        FindDataReferent(Item.Address, Item.AtEnd))
            {
                rebindIndexedSymbol(Module, Item.Symbol, Referent, Item.AtEnd,
                                    Item.Address,
                                    "recoverAnalyzerStrongFlowBlocks");
            }
        }
        RecoveredBlocks += CreatedBlocks;
        RecoveredRanges.emplace_back(RunBegin, RunEnd);
        First = Last;
    }
    if(RecoveredBlocks != 0 || SkippedRuns != 0)
    {
        std::cerr << "INFO: Recovered " << RecoveredBlocks
                  << " strong-flow analyzer blocks as code; skipped " << SkippedRuns
                  << " incomplete runs\n";
    }
    if(ExactFlowCandidates != 0)
        std::cerr << "INFO: Added " << ExactFlowCandidates
                  << " raw/analyzer-exact control-flow recovery candidates\n";
    return RecoveredRanges;
}

// Preserve an explicit code-label boundary only when IDA references that label
// exactly from an instruction which Ghidra independently decoded with the same
// mnemonic, the raw instruction computes the exact target address, and Ghidra
// also decodes the target address as an instruction.  This only partitions an
// existing positive CodeBlock; it does not change code/data ownership, bytes,
// or expressions.  The ordered children are retained so CFG construction can
// keep the original block's outgoing edges on the final part and connect all
// parts with fallthrough edges.
using SplitCodeBlockChildren =
    std::map<gtirb::UUID, std::vector<gtirb::UUID>>;
using SplitCodeBlockSourceOverrides =
    std::map<gtirb::UUID, gtirb::UUID>;

SplitCodeBlockChildren
splitAnalyzerConfirmedCodeLabels(gtirb::Context &Context,
                                 gtirb::Module &Module,
                                 souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return {};
    }

    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple : *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            AnalyzerInstructions.emplace(static_cast<uint64_t>(Address), Size);
        }
    }

    csh Decoder = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Decoder) != CS_ERR_OK)
    {
        return {};
    }
    cs_option(Decoder, CS_OPT_DETAIL, CS_OPT_ON);
    const ModuleByteReader Reader(Module);
    std::set<uint64_t> Labels;
    size_t CandidateReferences = 0;
    size_t ValidatedReferences = 0;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_exact_code_label_reference_final"))
    {
        gtirb::Addr SourceAddress, TargetAddress;
        uint64_t Size;
        Tuple >> SourceAddress >> TargetAddress >> Size;
        ++CandidateReferences;
        const uint64_t Source = static_cast<uint64_t>(SourceAddress);
        const uint64_t Target = static_cast<uint64_t>(TargetAddress);
        if(Size == 0 || Size > 15 || Target > std::numeric_limits<uint32_t>::max())
        {
            continue;
        }

        bool SourceCovered = false;
        for(const gtirb::CodeBlock &Block : Module.findCodeBlocksOn(SourceAddress))
        {
            if(Block.getAddress() && Block.getSize() != 0)
            {
                const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
                if(Begin <= Source && Source - Begin <= Block.getSize()
                   && Size <= Block.getSize() - (Source - Begin))
                {
                    SourceCovered = true;
                    break;
                }
            }
        }
        if(!SourceCovered)
        {
            continue;
        }

        std::array<uint8_t, 15> Bytes{};
        bool Complete = true;
        for(uint64_t I = 0; I < Size; ++I)
        {
            auto Byte = Reader.read(Source + I, 1);
            if(!Byte)
            {
                Complete = false;
                break;
            }
            Bytes[I] = static_cast<uint8_t>(*Byte);
        }
        if(!Complete)
        {
            continue;
        }

        cs_insn *Decoded = nullptr;
        const size_t Count =
            cs_disasm(Decoder, Bytes.data(), Size, Source, 1, &Decoded);
        bool ExactTarget = false;
        if(Count == 1 && Decoded && Decoded->detail && Decoded->address == Source
           && Decoded->size == Size && Decoded->detail->x86.encoding.imm_size != 0)
        {
            size_t ImmediateOperands = 0;
            uint32_t ImmediateValue = 0;
            const cs_x86 &X86 = Decoded->detail->x86;
            for(size_t I = 0; I < X86.op_count; ++I)
            {
                if(X86.operands[I].type == X86_OP_IMM)
                {
                    ++ImmediateOperands;
                    ImmediateValue = static_cast<uint32_t>(X86.operands[I].imm);
                }
            }
            ExactTarget = ImmediateOperands == 1
                          && ImmediateValue == static_cast<uint32_t>(Target);
        }
        if(Decoded)
        {
            cs_free(Decoded, Count);
        }
        if(ExactTarget)
        {
            Labels.insert(Target);
            ++ValidatedReferences;
        }
    }
    cs_close(&Decoder);

    struct Split
    {
        gtirb::ByteInterval *Interval;
        gtirb::CodeBlock *Block;
        std::vector<uint64_t> Boundaries;
    };
    std::vector<Split> Splits;
    size_t InteriorLabels = 0;
    size_t InstructionLabels = 0;
    size_t ConfirmedInteriorLabels = 0;
    for(gtirb::CodeBlock &Block : Module.code_blocks())
    {
        if(!Block.getAddress() || Block.getSize() == 0 || !Block.getByteInterval())
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
        const uint64_t End = Begin + Block.getSize();
        std::vector<uint64_t> Boundaries;
        for(auto Label = Labels.upper_bound(Begin);
            Label != Labels.end() && *Label < End; ++Label)
        {
            ++InteriorLabels;
            auto Instruction = AnalyzerInstructions.find(*Label);
            if(Instruction != AnalyzerInstructions.end()
               && Instruction->second <= End - *Label)
            {
                ++InstructionLabels;
                Boundaries.push_back(*Label);
                ++ConfirmedInteriorLabels;
            }
        }
        if(!Boundaries.empty())
        {
            Splits.push_back({Block.getByteInterval(), &Block, std::move(Boundaries)});
        }
    }

    size_t SplitBlocks = 0;
    size_t CreatedParts = 0;
    SplitCodeBlockChildren Children;
    for(Split &Item : Splits)
    {
        gtirb::ByteInterval &ByteInterval = *Item.Interval;
        gtirb::CodeBlock &Block = *Item.Block;
        if(!Block.getAddress() || !ByteInterval.getAddress())
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
        const uint64_t End = Begin + Block.getSize();
        const gtirb::DecodeMode DecodeMode = Block.getDecodeMode();
        Item.Boundaries.push_back(End);
        const uint64_t FirstBoundary = Item.Boundaries.front();
        Block.setSize(FirstBoundary - Begin);
        uint64_t Cursor = FirstBoundary;
        ++CreatedParts;
        for(auto Boundary = std::next(Item.Boundaries.begin());
            Boundary != Item.Boundaries.end(); ++Boundary)
        {
            gtirb::CodeBlock *Child = ByteInterval.addBlock<gtirb::CodeBlock>(
                Context,
                Cursor - static_cast<uint64_t>(*ByteInterval.getAddress()),
                *Boundary - Cursor, DecodeMode);
            Children[Block.getUUID()].push_back(Child->getUUID());
            Cursor = *Boundary;
            ++CreatedParts;
        }
        ++SplitBlocks;
    }
    if(SplitBlocks != 0)
    {
        std::cerr << "INFO: Split " << SplitBlocks << " IA32 code blocks into "
                  << CreatedParts
                  << " parts at analyzer-confirmed in-procedure labels\n";
    }
    std::cerr << "INFO: IA32 code-label evidence: " << Labels.size()
              << " labels from " << ValidatedReferences << "/"
              << CandidateReferences << " exact raw references, "
              << AnalyzerInstructions.size() << " instructions, "
              << InteriorLabels << " interior labels, " << InstructionLabels
              << " exact instruction matches, " << ConfirmedInteriorLabels
              << " consensus boundaries\n";
    return Children;
}

void propagateSplitCodeBlockFunctionOwnership(
    gtirb::Context &Context, gtirb::Module &Module,
    const SplitCodeBlockChildren &Children)
{
    auto *FunctionBlocks =
        Module.getAuxData<gtirb::schema::FunctionBlocks>();
    if(!FunctionBlocks)
    {
        return;
    }
    for(auto &[Function, Blocks] : *FunctionBlocks)
    {
        for(const auto &[Parent, ChildBlocks] : Children)
        {
            if(Blocks.count(Parent) != 0)
            {
                for(const gtirb::UUID &ChildUuid : ChildBlocks)
                {
                    auto *Child = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                        gtirb::Node::getByUUID(Context, ChildUuid));
                    // A later, stronger data-record pass may consume one of
                    // the freshly split code tails.  Removed nodes remain in
                    // Context by UUID, so require live module membership
                    // before publishing FunctionBlocks ownership.
                    if(Child && Child->getByteInterval()
                       && Child->getAddress() && Child->getSize() != 0)
                        Blocks.insert(ChildUuid);
                }
            }
        }
    }
}

// Recover a run that recursive descent left as data even though every
// instruction in the run was independently decoded by Ghidra and IDA inside
// an IDA procedure.  The data must form a complete island between two existing
// code blocks; this prevents the recovery from consuming an adjacent table.
void recoverAnalyzerCodeDataIslands(gtirb::Context &Context, gtirb::Module &Module,
                                    souffle::SouffleProgram &Program)
{
    ddisasm::SymbolicExpressionIntervals Rel32Fields(Module);
    const auto DeferredRel32 = deferredPeRel32Operands(Module, Program);
    std::map<gtirb::Addr, uint64_t> ExactProcedureInstructions;
    for(auto &Tuple : *Program.getRelation("analyzer_missing_procedure_instruction"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            ExactProcedureInstructions.emplace(Address, Size);
        }
    }

    std::map<gtirb::Addr, gtirb::DataBlock *> DataByBegin;
    std::set<gtirb::Addr> CodeBegins;
    std::set<gtirb::Addr> CodeEnds;
    for(gtirb::Section &Section : Module.sections())
    {
        for(gtirb::ByteInterval &ByteInterval : Section.byte_intervals())
        {
            for(gtirb::DataBlock &Block : ByteInterval.data_blocks())
            {
                if(Block.getAddress() && Block.getSize())
                {
                    DataByBegin.emplace(*Block.getAddress(), &Block);
                }
            }
            for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
            {
                if(Block.getAddress())
                {
                    CodeBegins.insert(*Block.getAddress());
                    CodeEnds.insert(*Block.getAddress() + Block.getSize());
                }
            }
        }
    }

    struct Candidate
    {
        gtirb::Addr Begin;
        gtirb::Addr End;
        gtirb::ByteInterval *ByteInterval;
        std::vector<gtirb::DataBlock *> Blocks;
    };
    std::vector<Candidate> Candidates;
    for(const auto &[Begin, FirstBlock] : DataByBegin)
    {
        if(CodeEnds.count(Begin) == 0)
        {
            continue;
        }

        gtirb::ByteInterval *ByteInterval = FirstBlock->getByteInterval();
        gtirb::Addr End = Begin;
        std::vector<gtirb::DataBlock *> Blocks;
        while(true)
        {
            auto It = DataByBegin.find(End);
            if(It == DataByBegin.end() || It->second->getByteInterval() != ByteInterval)
            {
                break;
            }
            Blocks.push_back(It->second);
            End += It->second->getSize();
        }
        if(Blocks.empty() || CodeBegins.count(End) == 0)
        {
            continue;
        }

        gtirb::Addr Cursor = Begin;
        while(Cursor < End)
        {
            auto Instruction = ExactProcedureInstructions.find(Cursor);
            if(Instruction == ExactProcedureInstructions.end()
               || Cursor + Instruction->second > End)
            {
                break;
            }
            Cursor += Instruction->second;
        }
        if(Cursor == End)
        {
            Candidates.push_back({Begin, End, ByteInterval, std::move(Blocks)});
        }
    }

    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    size_t Recovered = 0;
    for(const Candidate &Item : Candidates)
    {
        if(ddisasm::canPreservePeRel32DataEncoding(
               Module, Rel32Fields, static_cast<uint64_t>(Item.Begin),
               static_cast<uint64_t>(Item.End - Item.Begin), true, &DeferredRel32))
        {
            ddisasm::peIdaTrace().range(Module, "late-islands", "ida-procedure-instructions",
                "preserved-rel32", uint64_t(Item.Begin), uint64_t(Item.End - Item.Begin));
            continue;
        }
        ddisasm::peIdaTrace().range(Module, "late-islands", "ida-procedure-instructions",
            "before", uint64_t(Item.Begin), uint64_t(Item.End - Item.Begin));
        std::optional<uint64_t> Alignment;
        for(gtirb::DataBlock *Block : Item.Blocks)
        {
            if(Encodings)
            {
                Encodings->erase(Block->getUUID());
            }
            if(Alignments)
            {
                if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
                {
                    if(*Block->getAddress() == Item.Begin)
                    {
                        Alignment = It->second;
                    }
                    Alignments->erase(It);
                }
            }
            Item.ByteInterval->removeBlock(Block);
        }
        const uint64_t Offset = Item.Begin - *Item.ByteInterval->getAddress();
        gtirb::CodeBlock *Block = Item.ByteInterval->addBlock<gtirb::CodeBlock>(
            Context, Offset, Item.End - Item.Begin, gtirb::DecodeMode::Default);
        if(Alignment && Alignments)
        {
            (*Alignments)[Block->getUUID()] = *Alignment;
        }
        ddisasm::peIdaTrace().range(Module, "late-islands", "ida-procedure-instructions",
            "after", uint64_t(Item.Begin), uint64_t(Item.End - Item.Begin));
        ++Recovered;
    }
    if(Recovered != 0)
    {
        std::cerr << "INFO: Recovered " << Recovered
                  << " analyzer-confirmed data islands as code\n";
    }
}

// Recover maximal instruction runs for which Ghidra and IDA independently
// agree on every instruction boundary inside a procedure.  Unlike the older
// bounded-island recovery, a run may touch a data-region edge; safety comes
// from requiring complete DataBlock coverage and rejecting any surviving code
// overlap.  Partial DataBlocks are split so adjacent tables remain data.
void recoverAnalyzerConsensusDataRuns(gtirb::Context &Context,
                                      gtirb::Module &Module,
                                      souffle::SouffleProgram &Program)
{
    ddisasm::SymbolicExpressionIntervals Rel32Fields(Module);
    const auto DeferredRel32 = deferredPeRel32Operands(Module, Program);
    std::map<gtirb::Addr, uint64_t> Instructions;
    for(auto &Tuple : *Program.getRelation("analyzer_missing_consensus_instruction"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
            Instructions.emplace(Address, Size);
    }

    struct Run
    {
        gtirb::Addr Begin;
        gtirb::Addr End;
    };
    std::vector<Run> Runs;
    for(auto It = Instructions.begin(); It != Instructions.end();)
    {
        const gtirb::Addr Begin = It->first;
        gtirb::Addr End = It->first + It->second;
        ++It;
        while(It != Instructions.end() && It->first == End)
        {
            End += It->second;
            ++It;
        }
        Runs.push_back({Begin, End});
    }

    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    size_t Recovered = 0;
    size_t SkippedCodeOverlap = 0;
    size_t SkippedIncompleteCoverage = 0;
    for(const Run &Item : Runs)
    {
        if(ddisasm::canPreservePeRel32DataEncoding(
               Module, Rel32Fields, static_cast<uint64_t>(Item.Begin),
               static_cast<uint64_t>(Item.End - Item.Begin), true, &DeferredRel32))
        {
            ddisasm::peIdaTrace().range(Module, "late-consensus", "ida-ghidra-instructions",
                "preserved-rel32", uint64_t(Item.Begin), uint64_t(Item.End - Item.Begin));
            continue;
        }
        auto Intervals = Module.findByteIntervalsOn(Item.Begin);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || Item.End > *ByteInterval.getAddress() + ByteInterval.getSize())
            continue;

        bool CodeOverlap = false;
        for(gtirb::CodeBlock *Candidate :
            ddisasm::findBlocksIntersectingRange<gtirb::CodeBlock>(
                ByteInterval, Item.Begin, Item.End))
        {
            gtirb::CodeBlock &Block = *Candidate;
            if(!Block.getAddress())
                continue;
            const gtirb::Addr BlockEnd = *Block.getAddress() + Block.getSize();
            if(*Block.getAddress() < Item.End && Item.Begin < BlockEnd)
            {
                CodeOverlap = true;
                break;
            }
        }
        if(CodeOverlap)
        {
            ddisasm::peIdaTrace().range(Module, "late-consensus", "ida-ghidra-instructions",
                "rejected-code-overlap", uint64_t(Item.Begin), uint64_t(Item.End - Item.Begin), false);
            ++SkippedCodeOverlap;
            continue;
        }

        std::vector<gtirb::DataBlock *> Overlaps;
        for(gtirb::DataBlock *Candidate :
            ddisasm::findBlocksIntersectingRange<gtirb::DataBlock>(
                ByteInterval, Item.Begin, Item.End))
        {
            gtirb::DataBlock &Block = *Candidate;
            if(!Block.getAddress())
                continue;
            const gtirb::Addr BlockEnd = *Block.getAddress() + Block.getSize();
            if(*Block.getAddress() < Item.End && Item.Begin < BlockEnd)
                Overlaps.push_back(&Block);
        }
        std::sort(Overlaps.begin(), Overlaps.end(), [](const auto *Left, const auto *Right) {
            return *Left->getAddress() < *Right->getAddress();
        });
        gtirb::Addr Cursor = Item.Begin;
        for(const gtirb::DataBlock *Block : Overlaps)
        {
            const gtirb::Addr BlockBegin = std::max(Item.Begin, *Block->getAddress());
            const gtirb::Addr BlockEnd =
                std::min(Item.End, *Block->getAddress() + Block->getSize());
            if(BlockBegin > Cursor)
                break;
            Cursor = std::max(Cursor, BlockEnd);
        }
        if(Cursor != Item.End)
        {
            ddisasm::peIdaTrace().range(Module, "late-consensus", "ida-ghidra-instructions",
                "rejected-incomplete", uint64_t(Item.Begin), uint64_t(Item.End - Item.Begin), false);
            ++SkippedIncompleteCoverage;
            continue;
        }

        ddisasm::peIdaTrace().range(Module, "late-consensus", "ida-ghidra-instructions",
            "before", uint64_t(Item.Begin), uint64_t(Item.End - Item.Begin));
        struct Fragment
        {
            gtirb::Addr Begin;
            uint64_t Size;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<Fragment> Fragments;
        std::optional<uint64_t> RecoveredAlignment;
        for(gtirb::DataBlock *Block : Overlaps)
        {
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
            if(Encodings)
            {
                if(auto It = Encodings->find(Block->getUUID()); It != Encodings->end())
                    Encoding = It->second;
            }
            if(Alignments)
            {
                if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
                    Alignment = It->second;
            }
            const gtirb::Addr BlockBegin = *Block->getAddress();
            const gtirb::Addr BlockEnd = BlockBegin + Block->getSize();
            if(BlockBegin < Item.Begin)
                Fragments.push_back(
                    {BlockBegin, static_cast<uint64_t>(Item.Begin - BlockBegin),
                     Encoding, Alignment});
            else if(BlockBegin == Item.Begin && Alignment)
                RecoveredAlignment = Alignment;
            if(Item.End < BlockEnd)
                Fragments.push_back(
                    {Item.End, static_cast<uint64_t>(BlockEnd - Item.End),
                     Encoding, std::nullopt});
            if(Encodings)
                Encodings->erase(Block->getUUID());
            if(Alignments)
                Alignments->erase(Block->getUUID());
            ByteInterval.removeBlock(Block);
        }

        for(const Fragment &Fragment : Fragments)
        {
            auto *Block = ByteInterval.addBlock<gtirb::DataBlock>(
                Context, Fragment.Begin - *ByteInterval.getAddress(), Fragment.Size);
            if(Fragment.Encoding && Encodings)
                (*Encodings)[Block->getUUID()] = *Fragment.Encoding;
            if(Fragment.Alignment && Alignments)
                (*Alignments)[Block->getUUID()] = *Fragment.Alignment;
        }
        // Preserve the independently confirmed instruction boundaries.  A
        // recovered run did not participate in Datalog's normal basic-block
        // construction, so coalescing the complete run here would hide every
        // internal transfer boundary from the CFG builder.  Exact instruction
        // blocks are conservative and give the later CFG pass all boundaries
        // needed to coalesce or connect the recovered code correctly.
        bool FirstInstruction = true;
        for(auto It = Instructions.lower_bound(Item.Begin);
            It != Instructions.end() && It->first < Item.End; ++It)
        {
            auto *Code = ByteInterval.addBlock<gtirb::CodeBlock>(
                Context, It->first - *ByteInterval.getAddress(), It->second,
                gtirb::DecodeMode::Default);
            if(FirstInstruction && RecoveredAlignment && Alignments)
                (*Alignments)[Code->getUUID()] = *RecoveredAlignment;
            FirstInstruction = false;
        }
        ddisasm::peIdaTrace().range(Module, "late-consensus", "ida-ghidra-instructions",
            "after", uint64_t(Item.Begin), uint64_t(Item.End - Item.Begin));
        ++Recovered;
    }
    if(Recovered != 0 || SkippedCodeOverlap != 0 || SkippedIncompleteCoverage != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " analyzer-consensus data runs as code; skipped "
                  << SkippedCodeOverlap << " code overlaps and "
                  << SkippedIncompleteCoverage << " incomplete data ranges\n";
}

// A Ghidra block reached by fallthrough from the preceding block in the same
// function is executable even when interval selection retained its bytes as
// data.  An isolated exact DataBlock remains the cheapest safe case.  Also
// recover a complete contiguous run when its two ends touch already selected
// code and its raw control flow proves that the run is executable: it must
// contain both a direct call to an independently known function entry and an
// exact direct branch back into selected code at the right boundary. This
// permits symbolic operands to have split the run into small data blocks while
// rejecting analyzer-only interpretations of ordinary data.
std::vector<std::pair<uint64_t, uint64_t>>
recoverAnalyzerFunctionFallthroughBlocks(gtirb::Context &Context,
                                          gtirb::Module &Module,
                                          souffle::SouffleProgram &Program,
                                          bool RecoverBoundedRuns,
                                          std::map<gtirb::UUID, uint64_t>
                                              *RecoveredBlockOwners = nullptr)
{
    struct AnalyzerBlock
    {
        uint64_t Begin;
        uint64_t Size;
        uint64_t Function;
    };
    std::vector<AnalyzerBlock> Blocks;
    for(auto &Tuple : *Program.getRelation("analyzer_missing_function_fallthrough_block"))
    {
        gtirb::Addr Address, Function;
        uint64_t Size;
        Tuple >> Address >> Size >> Function;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            Blocks.push_back({Begin, Size, static_cast<uint64_t>(Function)});
    }
    std::sort(Blocks.begin(), Blocks.end(), [](const auto &Left, const auto &Right) {
        return std::tie(Left.Begin, Left.Size, Left.Function)
             < std::tie(Right.Begin, Right.Size, Right.Function);
    });
    Blocks.erase(std::unique(Blocks.begin(), Blocks.end(), [](const auto &Left,
                                                              const auto &Right) {
                     return Left.Begin == Right.Begin && Left.Size == Right.Size
                            && Left.Function == Right.Function;
                 }),
                 Blocks.end());

    std::multimap<uint64_t, AnalyzerBlock> AnalyzerBlocksByBegin;
    for(auto &Tuple : *Program.getRelation("analyzer_code_block_function_final"))
    {
        gtirb::Addr Address, Function;
        uint64_t Size;
        Tuple >> Address >> Size >> Function;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            AnalyzerBlocksByBegin.emplace(
                Begin, AnalyzerBlock{Begin, Size,
                                     static_cast<uint64_t>(Function)});
    }
    // Some analyzer exports omit function_entry on individual basic-block
    // rows even though IDA and Ghidra agree on every instruction and IDA gives
    // the enclosing procedure explicitly.  Recover that owner only when it is
    // unique at the exact first instruction; this keeps the bounded proof
    // usable without inventing a project-specific function address.
    std::map<uint64_t, uint64_t> IdaInstructionOwners;
    std::set<uint64_t> AmbiguousIdaInstructionOwners;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_function_instruction_owner"))
    {
        gtirb::Addr Address, Owner;
        uint64_t Size;
        Tuple >> Address >> Size >> Owner;
        if(Size == 0)
            continue;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        const uint64_t Function = static_cast<uint64_t>(Owner);
        auto [It, Inserted] = IdaInstructionOwners.emplace(Begin, Function);
        if(!Inserted && It->second != Function)
            AmbiguousIdaInstructionOwners.insert(Begin);
    }

    // Prefer the owner exported directly with each Ghidra instruction.  This
    // covers analyzer basic-block rows whose function_entry column is empty
    // (or was discarded by an earlier projection) while retaining an exact,
    // address-based owner from the original analyzer input.
    std::map<uint64_t, uint64_t> GhidraInstructionOwners;
    std::set<uint64_t> AmbiguousGhidraInstructionOwners;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ghidra_instruction_function_final"))
    {
        gtirb::Addr Address, Owner;
        uint64_t Size;
        Tuple >> Address >> Size >> Owner;
        if(Size == 0)
            continue;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        const uint64_t Function = static_cast<uint64_t>(Owner);
        auto [It, Inserted] =
            GhidraInstructionOwners.emplace(Begin, Function);
        if(!Inserted && It->second != Function)
            AmbiguousGhidraInstructionOwners.insert(Begin);
    }
    for(auto &Tuple : *Program.getRelation("analyzer_code_block_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size == 0 || AnalyzerBlocksByBegin.count(Begin) != 0)
            continue;
        auto GhidraOwner = GhidraInstructionOwners.find(Begin);
        if(GhidraOwner != GhidraInstructionOwners.end()
           && AmbiguousGhidraInstructionOwners.count(Begin) == 0)
            AnalyzerBlocksByBegin.emplace(
                Begin, AnalyzerBlock{Begin, Size, GhidraOwner->second});
        else if(AmbiguousIdaInstructionOwners.count(Begin) == 0)
        {
            auto IdaOwner = IdaInstructionOwners.find(Begin);
            if(IdaOwner != IdaInstructionOwners.end())
                AnalyzerBlocksByBegin.emplace(
                    Begin, AnalyzerBlock{Begin, Size, IdaOwner->second});
        }
    }
    std::set<std::pair<uint64_t, uint64_t>> AnalyzerFallthroughs;
    std::multimap<uint64_t, uint64_t> AnalyzerFallthroughSources;
    for(auto &Tuple : *Program.getRelation("analyzer_code_block_fallthrough_final"))
    {
        gtirb::Addr From, To;
        Tuple >> From >> To;
        const uint64_t Source = static_cast<uint64_t>(From);
        const uint64_t Target = static_cast<uint64_t>(To);
        AnalyzerFallthroughs.emplace(Source, Target);
        AnalyzerFallthroughSources.emplace(Target, Source);
    }
    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple : *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size == 0)
            continue;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        auto [It, Inserted] = AnalyzerInstructions.emplace(Begin, Size);
        if(!Inserted && It->second != Size)
            It->second = 0;
    }

    std::set<uint64_t> AnalyzerFunctionEntries;
    if(auto *Relation = Program.getRelation("analyzer_function_entry_final"))
    {
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Address;
            Tuple >> Address;
            AnalyzerFunctionEntries.insert(static_cast<uint64_t>(Address));
        }
    }
    struct DirectCall
    {
        uint64_t Operand;
        uint64_t Target;
    };
    std::vector<DirectCall> DirectCalls;
    if(auto *Relation = Program.getRelation("analyzer_rel32_operand_final"))
    {
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Operand, Target;
            std::string Kind;
            Tuple >> Operand >> Target >> Kind;
            const uint64_t TargetAddress = static_cast<uint64_t>(Target);
            if(Kind == "call"
               && AnalyzerFunctionEntries.count(TargetAddress) != 0)
                DirectCalls.push_back(
                    {static_cast<uint64_t>(Operand), TargetAddress});
        }
    }
    struct ExactBranch
    {
        uint64_t Instruction;
        uint64_t Size;
        uint64_t Target;
    };
    std::vector<ExactBranch> ExactBranches;
    if(auto *Relation = Program.getRelation("analyzer_pcrel_operand_final"))
    {
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Operand, Target, Instruction;
            uint64_t Size;
            std::string Kind;
            Tuple >> Operand >> Target >> Instruction >> Size >> Kind;
            (void)Operand;
            if(Kind == "jne8" || Kind == "jne32" || Kind == "je8"
               || Kind == "je32" || Kind == "jcc8" || Kind == "jcc32"
               || Kind == "jmp8" || Kind == "jmp32")
                ExactBranches.push_back({static_cast<uint64_t>(Instruction),
                                         Size,
                                         static_cast<uint64_t>(Target)});
        }
    }

    std::set<uint64_t> CodeBegins;
    std::set<uint64_t> CodeEnds;
    std::map<gtirb::UUID, uint64_t> CodeBlockAddresses;
    for(gtirb::CodeBlock &Block : Module.code_blocks())
    {
        if(!Block.getAddress() || Block.getSize() == 0)
            continue;
        const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
        if(Begin <= std::numeric_limits<uint64_t>::max() - Block.getSize())
        {
            CodeBegins.insert(Begin);
            CodeEnds.insert(Begin + Block.getSize());
            CodeBlockAddresses.emplace(Block.getUUID(), Begin);
        }
    }
    // The Datalog-side "missing" relation deliberately vetoes analyzer blocks
    // which happen to start at pointer-sized operands.  That is appropriate for
    // speculative recovery, but it also hides complete instruction chains when
    // a relocation falls inside a real MOV/CMP instruction.  The bounded path
    // below has a substantially stronger proof (same-function typed
    // fallthroughs on both sides plus an exact raw/AnalyzerInstructions
    // lattice), so seed it from all analyzer blocks which do not already have
    // an exact selected CodeBlock start.
    if(RecoverBoundedRuns)
    {
        Blocks.clear();
        for(auto It = AnalyzerBlocksByBegin.begin();
            It != AnalyzerBlocksByBegin.end();)
        {
            const uint64_t Begin = It->first;
            auto End = AnalyzerBlocksByBegin.upper_bound(Begin);
            std::set<std::pair<uint64_t, uint64_t>> UniqueBlocks;
            for(auto Item = It; Item != End; ++Item)
            {
                if(Item->second.Size != 0 && Item->second.Function != 0)
                    UniqueBlocks.emplace(Item->second.Size,
                                         Item->second.Function);
            }
            // A bounded repair must have one unambiguous analyzer block and
            // owner at every start.  Multiple projections of the same row are
            // harmless; competing sizes/owners are not.
            if(CodeBegins.count(Begin) == 0 && UniqueBlocks.size() == 1)
                Blocks.push_back(
                    {Begin, UniqueBlocks.begin()->first,
                     UniqueBlocks.begin()->second});
            It = End;
        }
        std::sort(Blocks.begin(), Blocks.end(), [](const auto &Left,
                                                   const auto &Right) {
            return std::tie(Left.Begin, Left.Size, Left.Function)
                 < std::tie(Right.Begin, Right.Size, Right.Function);
        });
        Blocks.erase(
            std::unique(Blocks.begin(), Blocks.end(), [](const auto &Left,
                                                         const auto &Right) {
                return Left.Begin == Right.Begin && Left.Size == Right.Size
                       && Left.Function == Right.Function;
            }),
            Blocks.end());
    }
    std::set<uint64_t> IncomingFlowTargets;
    for(const auto &[Source, Target] : AnalyzerFallthroughs)
    {
        (void)Source;
        IncomingFlowTargets.insert(Target);
    }
    for(auto &Tuple : *Program.getRelation("analyzer_intra_code_edge"))
    {
        gtirb::Addr Source, Target;
        Tuple >> Source >> Target;
        (void)Source;
        IncomingFlowTargets.insert(static_cast<uint64_t>(Target));
    }
    std::set<uint64_t> HighlowRelocations;
    if(const auto *Relocations =
           Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[Address, Type, Name, Addend, SymbolIndex, Section,
                         RelType] : *Relocations)
        {
            (void)Name;
            (void)Addend;
            (void)SymbolIndex;
            (void)Section;
            (void)RelType;
            if(Type == "HIGHLOW")
                HighlowRelocations.insert(Address);
        }
    }

    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    std::set<uint64_t> RecoveredBlockBegins;
    std::vector<std::pair<uint64_t, uint64_t>> RecoveredRanges;
    size_t RecoveredRuns = 0;
    size_t RecoveredBlocks = 0;
    size_t RelocatedBlocks = 0;
    size_t RelocationBackedDataBlocks = 0;
    size_t RejectedCoverage = 0;
    size_t RejectedSymbols = 0;
    size_t RejectedOwnership = 0;
    size_t ConsideredBoundedStarts = 0;
    size_t AcceptedBoundedEvidence = 0;
    auto *FunctionEntries =
        RecoverBoundedRuns
            ? Module.getAuxData<gtirb::schema::FunctionEntries>()
            : nullptr;
    auto *FunctionBlocks =
        RecoverBoundedRuns
            ? Module.getAuxData<gtirb::schema::FunctionBlocks>()
            : nullptr;

    csh Decoder = 0;
    if(RecoverBoundedRuns
       && (Module.getISA() != gtirb::ISA::IA32
           && Module.getISA() != gtirb::ISA::X64))
        return RecoveredRanges;
    if(RecoverBoundedRuns
       && cs_open(CS_ARCH_X86,
                  Module.getISA() == gtirb::ISA::X64 ? CS_MODE_64 : CS_MODE_32,
                  &Decoder)
              != CS_ERR_OK)
        return RecoveredRanges;
    if(RecoverBoundedRuns)
        cs_option(Decoder, CS_OPT_DETAIL, CS_OPT_ON);

    if(RecoverBoundedRuns)
    for(size_t First = 0; First < Blocks.size(); ++First)
    {
        if(RecoveredBlockBegins.count(Blocks[First].Begin) != 0)
            continue;
        ++ConsideredBoundedStarts;

        size_t Last = First + 1;
        const uint64_t RunBegin = Blocks[First].Begin;
        uint64_t RunEnd = RunBegin + Blocks[First].Size;
        while(CodeBegins.count(RunEnd) == 0 && Last < Blocks.size()
              && Blocks[Last].Begin == RunEnd)
        {
            RunEnd += Blocks[Last].Size;
            ++Last;
        }
        if(CodeBegins.count(RunEnd) == 0)
            continue;

        const uint64_t RunOwner = Blocks[First].Function;
        bool ConsistentOwner = RunOwner != 0;
        for(size_t Index = First; Index < Last; ++Index)
        {
            ConsistentOwner =
                ConsistentOwner && Blocks[Index].Function == RunOwner;
        }

        auto HasAnalyzerBlock = [&](uint64_t Begin, uint64_t Size,
                                    uint64_t Function) {
            auto [It, End] = AnalyzerBlocksByBegin.equal_range(Begin);
            return std::any_of(It, End, [&](const auto &Entry) {
                return Entry.second.Size == Size
                       && Entry.second.Function == Function;
            });
        };
        auto HasSelectedCodeEndingAt = [&](uint64_t Begin, uint64_t End) {
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Begin)))
            {
                if(Block.getAddress() && Block.getSize() != 0
                   && static_cast<uint64_t>(*Block.getAddress()) <= Begin
                   && static_cast<uint64_t>(*Block.getAddress())
                              + Block.getSize()
                          == End)
                    return true;
            }
            return false;
        };
        bool HasAnalyzerFallthroughChain = ConsistentOwner;
        for(size_t Index = First;
            HasAnalyzerFallthroughChain && Index < Last; ++Index)
        {
            const AnalyzerBlock &Block = Blocks[Index];
            const uint64_t Next = Block.Begin + Block.Size;
            HasAnalyzerFallthroughChain =
                HasAnalyzerBlock(Block.Begin, Block.Size, RunOwner)
                && AnalyzerFallthroughs.count({Block.Begin, Next}) != 0;
        }
        bool HasIncomingAnalyzerFallthrough = false;
        auto [Source, SourceEnd] =
            AnalyzerFallthroughSources.equal_range(RunBegin);
        for(; Source != SourceEnd && !HasIncomingAnalyzerFallthrough; ++Source)
        {
            const uint64_t SourceAddress = Source->second;
            auto [Block, BlockEnd] =
                AnalyzerBlocksByBegin.equal_range(SourceAddress);
            for(; Block != BlockEnd; ++Block)
            {
                const AnalyzerBlock &Candidate = Block->second;
                if(Candidate.Function == RunOwner
                   && Candidate.Begin + Candidate.Size == RunBegin
                   && HasSelectedCodeEndingAt(Candidate.Begin, RunBegin))
                {
                    HasIncomingAnalyzerFallthrough = true;
                    break;
                }
            }
        }
        bool HasSameFunctionSuccessor = false;
        auto [Successor, SuccessorEnd] =
            AnalyzerBlocksByBegin.equal_range(RunEnd);
        for(; Successor != SuccessorEnd; ++Successor)
        {
            if(Successor->second.Function == RunOwner)
            {
                HasSameFunctionSuccessor = true;
                break;
            }
        }
        HasAnalyzerFallthroughChain =
            HasAnalyzerFallthroughChain && HasIncomingAnalyzerFallthrough
            && HasSameFunctionSuccessor;

        // The older call+branch heuristic admitted unrelated mixed ranges and
        // still missed ordinary conditional-fallthrough chains.  The typed
        // analyzer chain proves every block and both boundaries directly, so
        // it is now the only authorization for bounded recovery.
        if(!HasAnalyzerFallthroughChain)
            continue;
        ++AcceptedBoundedEvidence;

        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(RunBegin));
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || RunEnd > static_cast<uint64_t>(*ByteInterval.getAddress())
                           + ByteInterval.getSize())
            continue;

        std::vector<gtirb::CodeBlock *> CodeToRemove;
        std::vector<gtirb::DataBlock *> DataToRemove;
        std::vector<std::pair<uint64_t, uint64_t>> Coverage;
        bool InvalidCoverage = false;
        for(gtirb::CodeBlock *Candidate :
            ddisasm::findBlocksIntersectingRange<gtirb::CodeBlock>(
                ByteInterval, gtirb::Addr(RunBegin), gtirb::Addr(RunEnd)))
        {
            gtirb::CodeBlock &Block = *Candidate;
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin >= RunEnd || RunBegin >= End)
                continue;
            if(Begin < RunBegin || RunEnd < End)
            {
                InvalidCoverage = true;
                break;
            }
            CodeToRemove.push_back(&Block);
            Coverage.emplace_back(Begin, End);
        }
        if(InvalidCoverage)
        {
            ++RejectedCoverage;
            continue;
        }
        for(gtirb::DataBlock *Candidate :
            ddisasm::findBlocksIntersectingRange<gtirb::DataBlock>(
                ByteInterval, gtirb::Addr(RunBegin), gtirb::Addr(RunEnd)))
        {
            gtirb::DataBlock &Block = *Candidate;
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin >= RunEnd || RunBegin >= End)
                continue;
            DataToRemove.push_back(&Block);
            Coverage.emplace_back(std::max(Begin, RunBegin),
                                  std::min(End, RunEnd));
        }
        std::sort(Coverage.begin(), Coverage.end());
        uint64_t CoveredEnd = RunBegin;
        for(const auto &[Begin, End] : Coverage)
        {
            if(Begin > CoveredEnd)
                break;
            CoveredEnd = std::max(CoveredEnd, End);
        }
        if(CoveredEnd != RunEnd || DataToRemove.empty())
        {
            ++RejectedCoverage;
            continue;
        }

        // Retain every independently selected CodeBlock. Fill only the gaps
        // with exact instruction spans from a complete raw-byte decode; a
        // coarse analyzer basic block would lose the natural expression and
        // instruction partition. This also works when IDA represents the whole
        // function as one collapsed item and publishes no instruction rows.
        constexpr uint64_t MaxValidatedRunSize = 1024 * 1024;
        if(RunEnd - RunBegin > MaxValidatedRunSize
           || RunBegin < static_cast<uint64_t>(*ByteInterval.getAddress())
           || RunEnd
                  > static_cast<uint64_t>(*ByteInterval.getAddress())
                        + ByteInterval.getInitializedSize())
        {
            ++RejectedCoverage;
            continue;
        }
        const uint64_t ByteOffset =
            RunBegin - static_cast<uint64_t>(*ByteInterval.getAddress());
        const uint64_t ByteCount = RunEnd - RunBegin;
        const auto Bytes = ByteInterval.rawBytes<const uint8_t>();
        cs_insn *Decoded = nullptr;
        const size_t DecodedCount =
            cs_disasm(Decoder, Bytes + ByteOffset, static_cast<size_t>(ByteCount),
                      RunBegin, 0, &Decoded);
        std::vector<AnalyzerBlock> DecodedInstructions;
        std::set<uint64_t> ExactFourByteOperandSlots;
        uint64_t DecodedEnd = RunBegin;
        for(size_t Index = 0; Index < DecodedCount; ++Index)
        {
            if(Decoded[Index].address != DecodedEnd || Decoded[Index].size == 0
               || Decoded[Index].size > RunEnd - DecodedEnd)
                break;
            DecodedInstructions.push_back(
                {Decoded[Index].address, Decoded[Index].size});
            if(Decoded[Index].detail)
            {
                const cs_x86 &X86 = Decoded[Index].detail->x86;
                if(X86.encoding.imm_size == 4)
                    ExactFourByteOperandSlots.insert(
                        Decoded[Index].address + X86.encoding.imm_offset);
                if(X86.encoding.disp_size == 4)
                    ExactFourByteOperandSlots.insert(
                        Decoded[Index].address + X86.encoding.disp_offset);
            }
            DecodedEnd += Decoded[Index].size;
        }
        cs_free(Decoded, DecodedCount);
        if(DecodedEnd != RunEnd)
        {
            ++RejectedCoverage;
            continue;
        }

        if(HasAnalyzerFallthroughChain)
        {
            const bool MatchesAnalyzerInstructions = std::all_of(
                DecodedInstructions.begin(), DecodedInstructions.end(),
                [&](const AnalyzerBlock &Instruction) {
                    auto It = AnalyzerInstructions.find(Instruction.Begin);
                    return It != AnalyzerInstructions.end()
                           && It->second == Instruction.Size;
                });
            if(!MatchesAnalyzerInstructions)
            {
                ++RejectedCoverage;
                continue;
            }
        }

        // A complete same-function analyzer basic block can be selected as
        // DataBlock solely because a PE HIGHLOW slot lies inside an absolute
        // MOV/CMP operand.  In that shape there is no stale CodeBlock to move:
        // the loader relocation, exact raw instruction lattice and typed
        // fallthroughs on both sides jointly prove that the complete physical
        // span is code.  Requiring the relocation DWORD to be strictly inside
        // one decoded instruction avoids treating ordinary relocated data as
        // executable bytes.
        bool HasRelocationBackedCodeData = false;
        if(CodeToRemove.empty())
        {
            // A relocation is enough to recover the small, common shape in
            // which one complete absolute-address instruction was selected
            // as data.  It is not sufficient evidence for turning a long
            // relocation-rich data run into code: tables routinely satisfy
            // the same broad predicate.  Keep this exception atomic.
            const bool IsSingleInstructionBlock =
                Last == First + 1 && DecodedInstructions.size() == 1
                && DecodedInstructions.front().Begin == RunBegin
                && DecodedInstructions.front().Size == RunEnd - RunBegin;
            size_t ContainedHighlowCount = 0;
            auto Relocation = HighlowRelocations.lower_bound(RunBegin);
            for(; Relocation != HighlowRelocations.end()
                  && *Relocation < RunEnd;
                ++Relocation)
            {
                if(*Relocation > std::numeric_limits<uint64_t>::max() - 4
                   || *Relocation + 4 > RunEnd)
                    continue;
                if(ExactFourByteOperandSlots.count(*Relocation) != 0)
                    ++ContainedHighlowCount;
            }
            HasRelocationBackedCodeData =
                IsSingleInstructionBlock && ContainedHighlowCount == 1;
            if(!HasRelocationBackedCodeData)
            {
                ++RejectedCoverage;
                continue;
            }
        }

        struct Relocation
        {
            gtirb::CodeBlock *Block;
            uint64_t Begin;
            uint64_t Size;
            uint64_t OldEnd;
        };
        std::vector<Relocation> Relocations;
        bool InvalidResynchronization = false;
        if(HasAnalyzerFallthroughChain)
        {
            for(gtirb::CodeBlock *Code : CodeToRemove)
            {
                const uint64_t Begin =
                    static_cast<uint64_t>(*Code->getAddress());
                const uint64_t End = Begin + Code->getSize();
                const bool ExactInstructionStart = std::any_of(
                    DecodedInstructions.begin(), DecodedInstructions.end(),
                    [&](const AnalyzerBlock &Instruction) {
                        return Instruction.Begin == Begin;
                    });
                if(ExactInstructionStart)
                    continue;

                const bool BeginsInsideInstruction = std::any_of(
                    DecodedInstructions.begin(), DecodedInstructions.end(),
                    [&](const AnalyzerBlock &Instruction) {
                        return Instruction.Begin < Begin
                               && Begin < Instruction.Begin + Instruction.Size;
                    });
                auto Replacement = std::find_if(
                    DecodedInstructions.begin(), DecodedInstructions.end(),
                    [&](const AnalyzerBlock &Instruction) {
                        return Begin < Instruction.Begin
                               && Instruction.Begin < End;
                    });
                bool IsFunctionEntry = false;
                if(FunctionEntries)
                {
                    for(const auto &[Function, Entries] : *FunctionEntries)
                    {
                        (void)Function;
                        if(Entries.count(Code->getUUID()) != 0)
                        {
                            IsFunctionEntry = true;
                            break;
                        }
                    }
                }
                bool HasNonEndSymbol = false;
                for(gtirb::Symbol &Symbol : Module.findSymbols(*Code))
                {
                    if(Symbol.getReferent<gtirb::CodeBlock>() == Code
                       && !Symbol.getAtEnd())
                    {
                        HasNonEndSymbol = true;
                        break;
                    }
                }
                const bool HasAlignment =
                    Alignments && Alignments->count(Code->getUUID()) != 0;
                const bool IsIncomingTarget =
                    IncomingFlowTargets.count(Begin) != 0;
                const bool IsAnalyzerBlockStart =
                    AnalyzerBlocksByBegin.count(Begin) != 0;
                if(!BeginsInsideInstruction
                   || Replacement == DecodedInstructions.end()
                   || IsFunctionEntry || HasNonEndSymbol || HasAlignment
                   || IsIncomingTarget || IsAnalyzerBlockStart)
                {
                    InvalidResynchronization = true;
                    break;
                }
                const uint64_t ReplacementBegin = Replacement->Begin;
                const uint64_t ReplacementEnd = End;
                const bool EndsOnInstructionBoundary = std::any_of(
                    DecodedInstructions.begin(), DecodedInstructions.end(),
                    [&](const AnalyzerBlock &Instruction) {
                        return Instruction.Begin + Instruction.Size == End;
                    });
                bool HasInteriorIdentity = false;
                for(const AnalyzerBlock &Instruction : DecodedInstructions)
                {
                    if(Instruction.Begin <= ReplacementBegin
                       || Instruction.Begin >= End)
                        continue;
                    if(IncomingFlowTargets.count(Instruction.Begin) != 0
                       || AnalyzerBlocksByBegin.count(Instruction.Begin) != 0)
                    {
                        HasInteriorIdentity = true;
                        break;
                    }
                    for(gtirb::Symbol &Symbol :
                        Module.findSymbols(gtirb::Addr(Instruction.Begin)))
                    {
                        (void)Symbol;
                        HasInteriorIdentity = true;
                        break;
                    }
                    if(HasInteriorIdentity)
                        break;
                }
                if(!EndsOnInstructionBoundary || HasInteriorIdentity)
                {
                    InvalidResynchronization = true;
                    break;
                }
                const bool OverlapsOtherCode = std::any_of(
                    CodeToRemove.begin(), CodeToRemove.end(),
                    [&](const gtirb::CodeBlock *Other) {
                        if(Other == Code || !Other->getAddress()
                           || Other->getSize() == 0)
                            return false;
                        const uint64_t OtherBegin =
                            static_cast<uint64_t>(*Other->getAddress());
                        const uint64_t OtherEnd = OtherBegin + Other->getSize();
                        return ReplacementBegin < OtherEnd
                               && OtherBegin < ReplacementEnd;
                    });
                if(OverlapsOtherCode)
                {
                    InvalidResynchronization = true;
                    break;
                }
                Relocations.push_back(
                    {Code, ReplacementBegin, ReplacementEnd - ReplacementBegin,
                     End});
            }
        }
        if(InvalidResynchronization)
        {
            ++RejectedCoverage;
            continue;
        }
        // The bounded functional defect is a stale recursive-descent
        // resynchronization at the right edge: data consumed the real
        // instruction stream and the surviving tail CodeBlock begins in the
        // middle of its final instruction.  A plain analyzer partition with
        // no such stale tail is representation evidence only and must not be
        // converted wholesale.  Requiring one unique tail also prevents a
        // large neighboring analyzer chain from authorizing unrelated code.
        if(HasAnalyzerFallthroughChain && !CodeToRemove.empty()
           && (Relocations.size() != 1
               || Relocations.front().OldEnd != RunEnd))
        {
            ++RejectedCoverage;
            continue;
        }
        // Validate the instruction fill against the partition we are about to
        // materialize, not against stale CodeBlock extents.  In the recovery
        // shape which motivated this pass the selected tail begins in the
        // middle of a real instruction (for example, an RVA operand byte) and
        // is moved forward to the final exact instruction.  Treating its old
        // range as retained code makes that preceding real instruction appear
        // to overlap code and rejects every otherwise-complete bounded run.
        std::vector<std::pair<uint64_t, uint64_t>> PlannedCodeCoverage;
        PlannedCodeCoverage.reserve(CodeToRemove.size());
        for(gtirb::CodeBlock *Code : CodeToRemove)
        {
            auto RelocationIt = std::find_if(
                Relocations.begin(), Relocations.end(),
                [&](const Relocation &Item) { return Item.Block == Code; });
            if(RelocationIt != Relocations.end())
            {
                PlannedCodeCoverage.emplace_back(
                    RelocationIt->Begin,
                    RelocationIt->Begin + RelocationIt->Size);
            }
            else
            {
                const uint64_t Begin =
                    static_cast<uint64_t>(*Code->getAddress());
                PlannedCodeCoverage.emplace_back(Begin,
                                                  Begin + Code->getSize());
            }
        }
        std::vector<AnalyzerBlock> InstructionsToAdd;
        uint64_t CodeEnd = RunBegin;
        bool CompleteInstructionCoverage = true;
        while(CodeEnd < RunEnd)
        {
            uint64_t ExistingEnd = CodeEnd;
            for(const auto &[Begin, End] : PlannedCodeCoverage)
            {
                if(Begin <= CodeEnd && CodeEnd < End)
                    ExistingEnd = std::max(ExistingEnd, End);
            }
            if(ExistingEnd != CodeEnd)
            {
                CodeEnd = ExistingEnd;
                continue;
            }

            auto Instruction = std::lower_bound(
                DecodedInstructions.begin(), DecodedInstructions.end(), CodeEnd,
                [](const AnalyzerBlock &Item, uint64_t Address) {
                    return Item.Begin < Address;
                });
            if(Instruction == DecodedInstructions.end()
               || Instruction->Begin != CodeEnd
               || Instruction->Size > RunEnd - CodeEnd)
            {
                CompleteInstructionCoverage = false;
                break;
            }
            const uint64_t InstructionEnd = CodeEnd + Instruction->Size;
            const bool OverlapsExistingCode = std::any_of(
                PlannedCodeCoverage.begin(), PlannedCodeCoverage.end(),
                [&](const auto &Range) {
                    const uint64_t Begin = Range.first;
                    const uint64_t End = Range.second;
                    return CodeEnd < End && Begin < InstructionEnd;
                });
            if(OverlapsExistingCode)
            {
                CompleteInstructionCoverage = false;
                break;
            }
            InstructionsToAdd.push_back(*Instruction);
            CodeEnd = InstructionEnd;
        }
        if(!CompleteInstructionCoverage || InstructionsToAdd.empty())
        {
            ++RejectedCoverage;
            continue;
        }

        // buildFunctions() has already run for bounded recovery. Use the
        // analyzer's explicit per-block function owner to keep the recovered
        // instructions in their actual function. FunctionInferencePass runs
        // later and consumes the per-block evidence recorded below to prevent
        // these blocks from becoming separate inferred functions.
        std::optional<gtirb::UUID> OwningFunction;
        if(ConsistentOwner && FunctionEntries && FunctionBlocks)
        {
            std::set<gtirb::UUID> LeftBoundaryBlocks;
            auto [SourceIt, SourceEnd] =
                AnalyzerFallthroughSources.equal_range(RunBegin);
            for(; SourceIt != SourceEnd; ++SourceIt)
            {
                const uint64_t SourceAddress = SourceIt->second;
                auto [AnalyzerIt, AnalyzerEnd] =
                    AnalyzerBlocksByBegin.equal_range(SourceAddress);
                bool SameOwnerPredecessor = false;
                for(; AnalyzerIt != AnalyzerEnd; ++AnalyzerIt)
                {
                    const AnalyzerBlock &Analyzer = AnalyzerIt->second;
                    if(Analyzer.Function == RunOwner
                       && Analyzer.Begin + Analyzer.Size == RunBegin)
                    {
                        SameOwnerPredecessor = true;
                        break;
                    }
                }
                if(!SameOwnerPredecessor)
                    continue;
                for(gtirb::CodeBlock &Block :
                    Module.findCodeBlocksOn(gtirb::Addr(SourceAddress)))
                {
                    if(Block.getAddress() && Block.getSize() != 0
                       && static_cast<uint64_t>(*Block.getAddress())
                                  + Block.getSize()
                              == RunBegin)
                        LeftBoundaryBlocks.insert(Block.getUUID());
                }
            }
            std::set<gtirb::UUID> RightBoundaryBlocks;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksAt(gtirb::Addr(RunEnd)))
            {
                if(Block.getAddress() && Block.getSize() != 0
                   && static_cast<uint64_t>(*Block.getAddress()) == RunEnd)
                    RightBoundaryBlocks.insert(Block.getUUID());
            }
            std::set<gtirb::UUID> BoundaryFunctions;
            for(const auto &[FunctionUuid, FunctionBlockUuids] :
                *FunctionBlocks)
            {
                const bool HasLeft = std::any_of(
                    LeftBoundaryBlocks.begin(), LeftBoundaryBlocks.end(),
                    [&](const gtirb::UUID &Uuid) {
                        return FunctionBlockUuids.count(Uuid) != 0;
                    });
                const bool HasRight = std::any_of(
                    RightBoundaryBlocks.begin(), RightBoundaryBlocks.end(),
                    [&](const gtirb::UUID &Uuid) {
                        return FunctionBlockUuids.count(Uuid) != 0;
                    });
                if(HasLeft && HasRight)
                    BoundaryFunctions.insert(FunctionUuid);
            }
            if(BoundaryFunctions.size() == 1)
                OwningFunction = *BoundaryFunctions.begin();

            // Some producers omit non-entry blocks from FunctionBlocks.  Fall
            // back to the unique function whose explicit entry equals the
            // analyzer owner, but never guess between multiple functions.
            std::set<gtirb::UUID> OwnerEntryBlocks;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksAt(gtirb::Addr(RunOwner)))
            {
                if(Block.getAddress()
                   && static_cast<uint64_t>(*Block.getAddress()) == RunOwner)
                    OwnerEntryBlocks.insert(Block.getUUID());
            }
            std::set<gtirb::UUID> OwnerFunctions;
            for(const auto &[FunctionUuid, Entries] : *FunctionEntries)
            {
                if(std::any_of(OwnerEntryBlocks.begin(), OwnerEntryBlocks.end(),
                               [&](const gtirb::UUID &BlockUuid) {
                                   return Entries.count(BlockUuid) != 0;
                               }))
                    OwnerFunctions.insert(FunctionUuid);
            }
            if(!OwningFunction && OwnerFunctions.size() == 1)
                OwningFunction = *OwnerFunctions.begin();
        }
        bool HasAttachedSymbol = false;
        for(const gtirb::DataBlock *Data : DataToRemove)
        {
            if(!Module.findSymbols(*Data).empty())
            {
                HasAttachedSymbol = true;
                break;
            }
        }
        if(HasAttachedSymbol)
        {
            ++RejectedSymbols;
            continue;
        }

        // Everything above is validation only.  In particular, never move a
        // stale CodeBlock before coverage, symbol ownership and the complete
        // instruction plan have succeeded: a rejected candidate must leave the
        // module byte-for-byte and UUID-for-UUID unchanged.  A temporary
        // FunctionBlocks owner is optional here because FunctionInferencePass
        // rebuilds ownership later from the analyzer-owner proof recorded
        // below; absence of the early coarse function must not suppress a
        // fully proved code recovery.
        if(!OwningFunction)
            ++RejectedOwnership;
        for(const Relocation &Item : Relocations)
        {
            if(ByteInterval.removeBlock(Item.Block)
               != gtirb::ChangeStatus::Accepted)
                throw std::runtime_error(
                    "failed to detach stale analyzer fallthrough block");
            Item.Block->setSize(Item.Size);
            if(ByteInterval.addBlock(
                   Item.Begin
                       - static_cast<uint64_t>(*ByteInterval.getAddress()),
                   Item.Block)
               != gtirb::ChangeStatus::Accepted)
                throw std::runtime_error(
                    "failed to relocate stale analyzer fallthrough block");
            CodeBlockAddresses[Item.Block->getUUID()] = Item.Begin;
            ++RelocatedBlocks;
        }

        struct DataFragment
        {
            uint64_t Begin;
            uint64_t Size;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<DataFragment> Fragments;
        std::optional<uint64_t> RecoveredAlignment;
        for(gtirb::DataBlock *Block : DataToRemove)
        {
            const uint64_t Begin = static_cast<uint64_t>(*Block->getAddress());
            const uint64_t End = Begin + Block->getSize();
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
            if(Encodings)
            {
                if(auto It = Encodings->find(Block->getUUID()); It != Encodings->end())
                    Encoding = It->second;
            }
            if(Alignments)
            {
                if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
                    Alignment = It->second;
            }
            if(Begin < RunBegin)
                Fragments.push_back(
                    {Begin, RunBegin - Begin, Encoding, Alignment});
            else if(Begin == RunBegin && Alignment)
                RecoveredAlignment = Alignment;
            if(RunEnd < End)
                Fragments.push_back(
                    {RunEnd, End - RunEnd, Encoding, std::nullopt});
        }
        for(gtirb::DataBlock *Block : DataToRemove)
        {
            if(Encodings)
                Encodings->erase(Block->getUUID());
            if(Alignments)
                Alignments->erase(Block->getUUID());
            ByteInterval.removeBlock(Block);
        }
        for(const DataFragment &Fragment : Fragments)
        {
            auto *Data = ByteInterval.addBlock<gtirb::DataBlock>(
                Context,
                Fragment.Begin - static_cast<uint64_t>(*ByteInterval.getAddress()),
                Fragment.Size);
            if(Fragment.Encoding && Encodings)
                (*Encodings)[Data->getUUID()] = *Fragment.Encoding;
            if(Fragment.Alignment && Alignments)
                (*Alignments)[Data->getUUID()] = *Fragment.Alignment;
        }
        if(OwningFunction && FunctionBlocks)
            for(gtirb::CodeBlock *Code : CodeToRemove)
                (*FunctionBlocks)[*OwningFunction].insert(Code->getUUID());
        for(size_t Index = 0; Index < InstructionsToAdd.size(); ++Index)
        {
            auto *Code = ByteInterval.addBlock<gtirb::CodeBlock>(
                Context,
                InstructionsToAdd[Index].Begin
                    - static_cast<uint64_t>(*ByteInterval.getAddress()),
                InstructionsToAdd[Index].Size, gtirb::DecodeMode::Default);
            if(Index == 0 && RecoveredAlignment && Alignments)
                (*Alignments)[Code->getUUID()] = *RecoveredAlignment;
            if(OwningFunction && FunctionBlocks)
                (*FunctionBlocks)[*OwningFunction].insert(Code->getUUID());
            CodeBlockAddresses.emplace(Code->getUUID(),
                                       InstructionsToAdd[Index].Begin);
            RecoveredBlockBegins.insert(InstructionsToAdd[Index].Begin);
        }
        RecoveredRanges.emplace_back(RunBegin, RunEnd);
        if(HasRelocationBackedCodeData)
            ++RelocationBackedDataBlocks;
        if(RecoveredBlockOwners)
        {
            std::vector<const AnalyzerBlock *> RunAnalyzerBlocks;
            for(size_t Index = First; Index < Last; ++Index)
                RunAnalyzerBlocks.push_back(&Blocks[Index]);
            for(const auto &[BlockUuid, Address] : CodeBlockAddresses)
            {
                if(Address < RunBegin || Address >= RunEnd)
                    continue;
                std::set<uint64_t> Owners;
                for(const AnalyzerBlock *Item : RunAnalyzerBlocks)
                {
                    if(Item->Begin <= Address
                       && Address < Item->Begin + Item->Size)
                        Owners.insert(Item->Function);
                }
                if(Owners.size() == 1 && *Owners.begin() == RunOwner)
                    RecoveredBlockOwners->emplace(BlockUuid, RunOwner);
            }
        }
        ++RecoveredRuns;
        RecoveredBlocks += InstructionsToAdd.size();
        First = Last - 1;
    }

    if(Decoder != 0)
        cs_close(&Decoder);

    // Preserve the original narrow fallback for a single analyzer block whose
    // complete bytes are already represented by one exact DataBlock.
    if(!RecoverBoundedRuns)
    for(const AnalyzerBlock &Item : Blocks)
    {
        if(RecoveredBlockBegins.count(Item.Begin) != 0
           || !Module.findCodeBlocksOn(gtirb::Addr(Item.Begin)).empty())
            continue;

        gtirb::DataBlock *Data = nullptr;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Item.Begin)))
        {
            if(Block.getAddress()
               && static_cast<uint64_t>(*Block.getAddress()) == Item.Begin
               && Block.getSize() == Item.Size)
            {
                Data = &Block;
                break;
            }
        }
        if(!Data)
            continue;

        gtirb::ByteInterval *ByteInterval = Data->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress())
            continue;
        const uint64_t Offset =
            Item.Begin - static_cast<uint64_t>(*ByteInterval->getAddress());
        std::optional<uint64_t> Alignment;
        if(Encodings)
            Encodings->erase(Data->getUUID());
        if(Alignments)
        {
            if(auto It = Alignments->find(Data->getUUID()); It != Alignments->end())
            {
                Alignment = It->second;
                Alignments->erase(It);
            }
        }
        ByteInterval->removeBlock(Data);
        gtirb::CodeBlock *Code = ByteInterval->addBlock<gtirb::CodeBlock>(
            Context, Offset, Item.Size, gtirb::DecodeMode::Default);
        if(Alignment && Alignments)
            (*Alignments)[Code->getUUID()] = *Alignment;
        ++RecoveredBlocks;
    }
    if(RecoverBoundedRuns || RecoveredBlocks != 0 || RejectedCoverage != 0
       || RejectedSymbols != 0 || RejectedOwnership != 0)
        std::cerr << "INFO: Recovered " << RecoveredBlocks
                  << " analyzer intra-function fallthrough blocks as code in "
                  << RecoveredRuns << " bounded runs; relocated "
                  << RelocatedBlocks << " stale code blocks; rejected "
                  << RejectedCoverage << " incomplete runs and "
                  << RejectedSymbols << " symbol-owning runs and "
                  << RejectedOwnership << " ownership-ambiguous runs; considered "
                  << ConsideredBoundedStarts << ", accepted evidence "
                  << AcceptedBoundedEvidence << ", relocation-backed data blocks "
                  << RelocationBackedDataBlocks << "\n";
    return RecoveredRanges;
}

// Recursive descent can leave a real x64 fallthrough path in a DataBlock.
// That becomes a functional defect after reassembly when a raw PC-relative
// operand's source and target move by different amounts. Recover this case
// from native PE evidence only: a completely decoded contiguous CodeBlock
// chain ends in a conditional branch back to the chain's start, so the
// following byte is a proven executable fallthrough, and a unique
// IMAGE_RUNTIME_FUNCTION_ENTRY bounds recursive decoding. A chain is needed
// because calls split an otherwise contiguous loop into adjacent CodeBlocks.
// Same-section operands remain data and use a link-stable symbol difference.
// Cross-section operands become exact instruction-sized CodeBlocks so MASM
// emits a real REL32 relocation. No target block, boundary, or byte is
// invented.
struct NativePeX64LoopFallthroughCodeInstruction
{
    uint64_t Address;
    uint64_t Size;
    std::optional<uint64_t> Function;
};

void recoverNativePeX64LoopFallthroughPcRelativeCode(
    gtirb::Context &Context, gtirb::Module &Module, souffle::SouffleProgram &Program,
    const std::vector<std::pair<uint64_t, uint64_t>> &PeRuntimeFunctions,
    std::vector<NativePeX64LoopFallthroughCodeInstruction> &LateCodeInstructions,
    std::set<gtirb::UUID> &NativeTargetSymbols)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE || Module.getISA() != gtirb::ISA::X64)
        return;

    struct RuntimeRange
    {
        uint64_t Begin;
        uint64_t End;
    };
    std::vector<RuntimeRange> RuntimeRanges;
    RuntimeRanges.reserve(PeRuntimeFunctions.size());
    for(const auto &[Begin, End] : PeRuntimeFunctions)
        if(Begin < End)
            RuntimeRanges.push_back({Begin, End});
    std::sort(RuntimeRanges.begin(), RuntimeRanges.end(),
              [](const RuntimeRange &Left, const RuntimeRange &Right)
              { return std::tie(Left.Begin, Left.End) < std::tie(Right.Begin, Right.End); });
    if(RuntimeRanges.empty())
        return;

    std::map<uint64_t, uint64_t> FunctionByBlock;
    std::set<uint64_t> AmbiguousFunctionBlocks;
    if(souffle::Relation *InFunction = Program.getRelation("function_inference.in_function"))
    {
        for(auto &Tuple : *InFunction)
        {
            gtirb::Addr BlockAddress, FunctionAddress;
            Tuple >> BlockAddress >> FunctionAddress;
            const uint64_t Block = static_cast<uint64_t>(BlockAddress);
            const uint64_t Function = static_cast<uint64_t>(FunctionAddress);
            auto [It, Inserted] = FunctionByBlock.emplace(Block, Function);
            if(!Inserted && It->second != Function)
                AmbiguousFunctionBlocks.insert(Block);
        }
    }

    csh Handle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_64, &Handle) != CS_ERR_OK)
    {
        std::cerr << "Native PE x64 loop-fallthrough recovery: "
                     "Capstone unavailable\n";
        return;
    }
    cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);
    const ModuleByteReader Reader(Module);

    // Module's address indexes may retain nodes from detached intervals while
    // the disassembly graph is being rebuilt.  Only intervals reachable from
    // a Section are serialized, so every proof and mutation in this recovery
    // must use that same ownership boundary.
    std::set<const gtirb::ByteInterval *> AttachedIntervals;
    for(const gtirb::Section &Section : Module.sections())
        for(const gtirb::ByteInterval &Interval : Section.byte_intervals())
            AttachedIntervals.insert(&Interval);
    auto IsAttachedInterval = [&](const gtirb::ByteInterval *Interval)
    {
        return Interval && AttachedIntervals.count(Interval) != 0;
    };

    constexpr size_t MaxCandidates = 10000;
    constexpr size_t MaxInstructionsPerCandidate = 65536;
    constexpr size_t MaxDecodedInstructions = 1000000;
    constexpr uint64_t MaxRuntimeRangeSize = 1024 * 1024;

    struct PcRelativeOperand
    {
        uint64_t Instruction;
        uint64_t InstructionSize;
        uint64_t Operand;
        uint64_t OperandSize;
        uint64_t Target;
        gtirb::ByteInterval *Interval;
        gtirb::DataBlock *Owner;
        gtirb::Section *SourceSection;
        bool DirectControl;
        unsigned int InstructionId;
        std::optional<uint64_t> Function;
    };
    struct DecodedInstruction
    {
        uint64_t Address;
        uint64_t Size;
        gtirb::ByteInterval *Interval;
        gtirb::DataBlock *Owner;
        std::optional<PcRelativeOperand> Operand;
    };

    auto IsExecutableInitialized = [](const gtirb::Section *Section)
    {
        return Section && Section->isFlagSet(gtirb::SectionFlag::Loaded)
               && Section->isFlagSet(gtirb::SectionFlag::Initialized)
               && Section->isFlagSet(gtirb::SectionFlag::Executable);
    };
    auto FindUniqueDataOwner = [&](uint64_t Address, uint64_t Size) -> gtirb::DataBlock *
    {
        gtirb::DataBlock *Owner = nullptr;
        for(gtirb::DataBlock &Block : Module.findDataBlocksOn(gtirb::Addr(Address)))
        {
            if(!IsAttachedInterval(Block.getByteInterval()) || !Block.getAddress()
               || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            if(Begin > Address || Address - Begin > Block.getSize()
               || Size > Block.getSize() - (Address - Begin))
                continue;
            if(Owner && Owner != &Block)
                return nullptr;
            Owner = &Block;
        }
        return Owner;
    };
    auto HasCodeOverlap = [&](uint64_t Address, uint64_t Size)
    {
        for(uint64_t Byte = 0; Byte < Size; ++Byte)
        {
            for(const gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Address + Byte)))
            {
                if(IsAttachedInterval(Block.getByteInterval()))
                    return true;
            }
        }
        return false;
    };
    auto UniqueSection = [&](uint64_t Address) -> gtirb::Section *
    {
        gtirb::Section *Result = nullptr;
        for(gtirb::Section &Section : Module.findSectionsOn(gtirb::Addr(Address)))
        {
            if(Result && Result != &Section)
                return nullptr;
            Result = &Section;
        }
        return Result;
    };
    auto CheckedRelativeTarget = [](uint64_t Next, int64_t Displacement, uint64_t &Target)
    {
        if(Displacement >= 0)
        {
            const uint64_t Delta = static_cast<uint64_t>(Displacement);
            if(Next > std::numeric_limits<uint64_t>::max() - Delta)
                return false;
            Target = Next + Delta;
            return true;
        }
        const uint64_t Delta = static_cast<uint64_t>(-(Displacement + 1)) + 1;
        if(Next < Delta)
            return false;
        Target = Next - Delta;
        return true;
    };
    auto FindRuntimeRange = [&](uint64_t Address,
                                uint64_t Fallthrough) -> std::optional<RuntimeRange>
    {
        std::optional<RuntimeRange> Best;
        for(const RuntimeRange &Range : RuntimeRanges)
        {
            if(Range.Begin > Address)
                break;
            if(Address < Range.End && Fallthrough < Range.End
               && Range.End - Range.Begin <= MaxRuntimeRangeSize
               && (!Best || Range.End - Range.Begin < Best->End - Best->Begin))
                Best = Range;
        }
        return Best;
    };
    auto HasExactPositiveCodeStart = [&](uint64_t Address)
    {
        for(const gtirb::CodeBlock &Block : Module.findCodeBlocksAt(gtirb::Addr(Address)))
        {
            if(IsAttachedInterval(Block.getByteInterval()) && Block.getAddress()
               && Block.getSize() != 0
               && static_cast<uint64_t>(*Block.getAddress()) == Address)
                return true;
        }
        return false;
    };
    auto HasPositiveCodeCoverage = [&](uint64_t Address)
    {
        for(const gtirb::CodeBlock &Block : Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(IsAttachedInterval(Block.getByteInterval()) && Block.getAddress()
               && Block.getSize() != 0)
                return true;
        }
        return false;
    };
    auto IsExactCodeInstructionBoundary = [&](uint64_t Address)
    {
        constexpr uint64_t MaxBoundaryProofBytes = 4096;
        for(const gtirb::CodeBlock &Block : Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(!IsAttachedInterval(Block.getByteInterval()) || !Block.getAddress()
               || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            if(Begin == Address)
                return true;
            if(Begin > Address || Address - Begin >= Block.getSize()
               || Address - Begin > MaxBoundaryProofBytes)
                continue;
            std::vector<uint8_t> Bytes(Address - Begin);
            bool ReadComplete = true;
            for(uint64_t Index = 0; Index < Address - Begin; ++Index)
            {
                const auto Byte = Reader.read(Begin + Index, 1);
                if(!Byte)
                {
                    ReadComplete = false;
                    break;
                }
                Bytes[Index] = static_cast<uint8_t>(*Byte);
            }
            if(!ReadComplete)
                continue;
            cs_insn *Decoded = nullptr;
            const size_t Count = cs_disasm(Handle, Bytes.data(), Bytes.size(), Begin, 0, &Decoded);
            uint64_t Cursor = Begin;
            for(size_t Index = 0; Index < Count && Cursor < Address; ++Index)
            {
                if(Decoded[Index].address != Cursor || Decoded[Index].size == 0)
                    break;
                Cursor += Decoded[Index].size;
            }
            if(Decoded)
                cs_free(Decoded, Count);
            if(Cursor == Address)
                return true;
        }
        return false;
    };
    auto DecodeCompleteCodeChain =
        [&](uint64_t Begin, uint64_t End, uint64_t ExpectedBranch, uint64_t ExpectedTarget)
    {
        if(Begin >= End || End - Begin > 4096 || !HasExactPositiveCodeStart(Begin))
            return false;
        std::vector<uint8_t> Bytes(End - Begin);
        for(uint64_t Index = 0; Index < End - Begin; ++Index)
        {
            if(!HasPositiveCodeCoverage(Begin + Index))
                return false;
            const auto Byte = Reader.read(Begin + Index, 1);
            if(!Byte)
                return false;
            Bytes[Index] = static_cast<uint8_t>(*Byte);
        }
        cs_insn *Instructions = nullptr;
        const size_t Count = cs_disasm(Handle, Bytes.data(), Bytes.size(), Begin, 0, &Instructions);
        bool Complete = Count != 0;
        uint64_t Cursor = Begin;
        for(size_t Index = 0; Complete && Index < Count; ++Index)
        {
            const cs_insn &Instruction = Instructions[Index];
            Complete = Instruction.address == Cursor && Instruction.size != 0
                       && Instruction.size <= End - Cursor;
            Cursor += Instruction.size;
        }
        if(Complete)
        {
            Complete = Cursor == End && Instructions[Count - 1].address == ExpectedBranch
                       && Instructions[Count - 1].detail
                       && cs_insn_group(Handle, &Instructions[Count - 1], CS_GRP_JUMP)
                       && Instructions[Count - 1].id != X86_INS_JMP;
            if(Complete)
            {
                const cs_x86 &X86 = Instructions[Count - 1].detail->x86;
                Complete = X86.op_count != 0 && X86.operands[0].type == X86_OP_IMM
                           && static_cast<uint64_t>(X86.operands[0].imm) == ExpectedTarget;
            }
        }
        if(Instructions)
            cs_free(Instructions, Count);
        return Complete;
    };

    std::vector<const gtirb::CodeBlock *> CodeBlocks;
    for(const gtirb::CodeBlock &Block : Module.code_blocks())
        if(IsAttachedInterval(Block.getByteInterval()))
            CodeBlocks.push_back(&Block);

    std::map<uint64_t, DecodedInstruction> AcceptedInstructions;
    std::map<uint64_t, PcRelativeOperand> AcceptedOperands;
    std::set<uint64_t> AcceptedCandidates;
    size_t CandidateCount = 0;
    size_t RejectedCandidates = 0;
    size_t DecodedCount = 0;
    bool BudgetExceeded = false;

    for(const gtirb::CodeBlock *Predecessor : CodeBlocks)
    {
        if(!Predecessor || !Predecessor->getAddress() || Predecessor->getSize() < 2
           || !Predecessor->getByteInterval()
           || !IsExecutableInitialized(Predecessor->getByteInterval()->getSection()))
            continue;
        const uint64_t Begin = static_cast<uint64_t>(*Predecessor->getAddress());
        if(Begin > std::numeric_limits<uint64_t>::max() - Predecessor->getSize())
            continue;
        const uint64_t Fallthrough = Begin + Predecessor->getSize();
        uint64_t BranchAddress = 0;
        uint64_t LoopBegin = 0;
        bool BackwardLoop = false;
        const auto ShortOpcode = Reader.read(Fallthrough - 2, 1);
        const auto ShortDisp = Reader.read(Fallthrough - 1, 1);
        if(ShortOpcode && ShortDisp && *ShortOpcode >= 0x70 && *ShortOpcode <= 0x7f)
        {
            uint64_t Target = 0;
            if(CheckedRelativeTarget(Fallthrough,
                                     static_cast<int8_t>(static_cast<uint8_t>(*ShortDisp)), Target)
               && Target < Fallthrough - 2)
            {
                BranchAddress = Fallthrough - 2;
                LoopBegin = Target;
                BackwardLoop = true;
            }
        }
        if(!BackwardLoop && Predecessor->getSize() >= 6)
        {
            const auto Prefix = Reader.read(Fallthrough - 6, 1);
            const auto NearOpcode = Reader.read(Fallthrough - 5, 1);
            const auto NearDisp = Reader.read(Fallthrough - 4, 4);
            if(Prefix && NearOpcode && NearDisp && *Prefix == 0x0f && *NearOpcode >= 0x80
               && *NearOpcode <= 0x8f)
            {
                uint64_t Target = 0;
                if(CheckedRelativeTarget(
                       Fallthrough, static_cast<int32_t>(static_cast<uint32_t>(*NearDisp)), Target)
                   && Target < Fallthrough - 6)
                {
                    BranchAddress = Fallthrough - 6;
                    LoopBegin = Target;
                    BackwardLoop = true;
                }
            }
        }
        constexpr uint64_t MaxLoopChainSize = 64;
        if(!BackwardLoop || LoopBegin >= Fallthrough || Fallthrough - LoopBegin > MaxLoopChainSize
           || HasCodeOverlap(Fallthrough, 1) || !FindUniqueDataOwner(Fallthrough, 1)
           || !DecodeCompleteCodeChain(LoopBegin, Fallthrough, BranchAddress, LoopBegin))
            continue;
        const auto RuntimeRange = FindRuntimeRange(LoopBegin, Fallthrough);
        if(!RuntimeRange)
            continue;
        if(++CandidateCount > MaxCandidates)
        {
            BudgetExceeded = true;
            break;
        }

        std::optional<uint64_t> Function;
        if(AmbiguousFunctionBlocks.count(LoopBegin) == 0)
        {
            if(auto It = FunctionByBlock.find(LoopBegin); It != FunctionByBlock.end())
                Function = It->second;
        }

        std::map<uint64_t, DecodedInstruction> Instructions;
        std::map<uint64_t, PcRelativeOperand> Operands;
        std::vector<uint64_t> Pending{Fallthrough};
        bool Rejected = false;
        bool HasDirectCall = false;
        bool HasCrossSectionRipMemory = false;
        while(!Pending.empty() && !Rejected)
        {
            uint64_t Cursor = Pending.back();
            Pending.pop_back();
            while(Cursor < RuntimeRange->End)
            {
                if(Instructions.count(Cursor) != 0)
                    break;
                if(auto It = Instructions.upper_bound(Cursor); It != Instructions.begin())
                {
                    --It;
                    if(It->first < Cursor && Cursor < It->first + It->second.Size)
                    {
                        Rejected = true;
                        break;
                    }
                }
                bool CodeAtCursor = false;
                bool CodeInterior = false;
                for(const gtirb::CodeBlock &Block : Module.findCodeBlocksOn(gtirb::Addr(Cursor)))
                {
                    if(!Block.getAddress() || Block.getSize() == 0)
                        continue;
                    if(static_cast<uint64_t>(*Block.getAddress()) == Cursor)
                        CodeAtCursor = true;
                    else
                        CodeInterior = true;
                }
                if(CodeInterior)
                {
                    // CodeBlocks do not start at every instruction.  Accept
                    // an interior edge only after independently decoding from
                    // the owning block's start to this exact boundary.
                    if(IsExactCodeInstructionBoundary(Cursor))
                        break;
                    Rejected = true;
                    break;
                }
                if(CodeAtCursor)
                    break;

                const size_t Available =
                    static_cast<size_t>(std::min<uint64_t>(15, RuntimeRange->End - Cursor));
                std::array<uint8_t, 15> Bytes{};
                size_t Read = 0;
                for(; Read < Available; ++Read)
                {
                    const auto Byte = Reader.read(Cursor + Read, 1);
                    if(!Byte)
                        break;
                    Bytes[Read] = static_cast<uint8_t>(*Byte);
                }
                cs_insn *Decoded = nullptr;
                const size_t Count =
                    Read == 0 ? 0 : cs_disasm(Handle, Bytes.data(), Read, Cursor, 1, &Decoded);
                if(Count != 1 || !Decoded || !Decoded->detail || Decoded->address != Cursor
                   || Decoded->size == 0 || Decoded->size > Read)
                {
                    if(Decoded)
                        cs_free(Decoded, Count);
                    Rejected = true;
                    break;
                }
                if(++DecodedCount > MaxDecodedInstructions
                   || Instructions.size() >= MaxInstructionsPerCandidate)
                {
                    cs_free(Decoded, Count);
                    BudgetExceeded = true;
                    Rejected = true;
                    break;
                }
                gtirb::DataBlock *Owner = FindUniqueDataOwner(Cursor, Decoded->size);
                if(!Owner || HasCodeOverlap(Cursor, Decoded->size) || !Owner->getByteInterval()
                   || !IsExecutableInitialized(Owner->getByteInterval()->getSection()))
                {
                    cs_free(Decoded, Count);
                    Rejected = true;
                    break;
                }

                const uint64_t Next = Cursor + Decoded->size;
                const bool IsCall = cs_insn_group(Handle, Decoded, CS_GRP_CALL);
                const bool IsJump = cs_insn_group(Handle, Decoded, CS_GRP_JUMP);
                const bool IsReturn = cs_insn_group(Handle, Decoded, CS_GRP_RET);
                const bool IsBarrier = IsReturn || cs_insn_group(Handle, Decoded, CS_GRP_INT)
                                       || Decoded->id == X86_INS_HLT || Decoded->id == X86_INS_UD2
                                       || Decoded->id == X86_INS_SYSCALL
                                       || Decoded->id == X86_INS_SYSENTER;
                const cs_x86 &X86 = Decoded->detail->x86;
                std::optional<uint64_t> DirectTarget;
                std::optional<PcRelativeOperand> Operand;
                if((IsCall || IsJump) && X86.op_count != 0 && X86.operands[0].type == X86_OP_IMM
                   && (X86.encoding.imm_size == 1 || X86.encoding.imm_size == 4)
                   && X86.encoding.imm_offset + X86.encoding.imm_size <= Decoded->size)
                {
                    DirectTarget = static_cast<uint64_t>(X86.operands[0].imm);
                    if(X86.encoding.imm_size == 4 && Reader.mapped(*DirectTarget))
                    {
                        Operand = PcRelativeOperand{Cursor,
                                                    Decoded->size,
                                                    Cursor + X86.encoding.imm_offset,
                                                    X86.encoding.imm_size,
                                                    *DirectTarget,
                                                    Owner->getByteInterval(),
                                                    Owner,
                                                    Owner->getByteInterval()->getSection(),
                                                    true,
                                                    Decoded->id,
                                                    Function};
                        HasDirectCall |= IsCall;
                    }
                }
                for(uint8_t Index = 0; Index < X86.op_count; ++Index)
                {
                    const cs_x86_op &Op = X86.operands[Index];
                    if(Op.type != X86_OP_MEM || Op.mem.base != X86_REG_RIP
                       || X86.encoding.disp_size != 4
                       || X86.encoding.disp_offset + 4 > Decoded->size)
                        continue;
                    uint64_t Target = 0;
                    if(!CheckedRelativeTarget(Next, Op.mem.disp, Target) || !Reader.mapped(Target))
                        continue;
                    Operand = PcRelativeOperand{Cursor,
                                                Decoded->size,
                                                Cursor + X86.encoding.disp_offset,
                                                4,
                                                Target,
                                                Owner->getByteInterval(),
                                                Owner,
                                                Owner->getByteInterval()->getSection(),
                                                false,
                                                Decoded->id,
                                                Function};
                    gtirb::Section *TargetSection = UniqueSection(Target);
                    HasCrossSectionRipMemory |=
                        TargetSection && TargetSection != Owner->getByteInterval()->getSection();
                    break;
                }

                Instructions.emplace(
                    Cursor, DecodedInstruction{Cursor, Decoded->size, Owner->getByteInterval(),
                                               Owner, Operand});
                if(Operand)
                    Operands.emplace(Operand->Operand, *Operand);

                const bool UnconditionalJump = IsJump && Decoded->id == X86_INS_JMP;
                cs_free(Decoded, Count);
                if(IsJump)
                {
                    if(DirectTarget && RuntimeRange->Begin <= *DirectTarget
                       && *DirectTarget < RuntimeRange->End)
                        Pending.push_back(*DirectTarget);
                    if(UnconditionalJump || !DirectTarget)
                        break;
                }
                if(IsBarrier || Next == RuntimeRange->End)
                    break;
                if(Next > RuntimeRange->End)
                {
                    Rejected = true;
                    break;
                }
                Cursor = Next;
            }
        }
        if(BudgetExceeded)
            break;
        // This conjunction describes the compiler-generated path present in
        // both affected clients and rejects ordinary loop-adjacent data.
        if(Rejected || Instructions.size() < 8 || !HasDirectCall || !HasCrossSectionRipMemory)
        {
            ++RejectedCandidates;
            continue;
        }

        bool Conflict = false;
        for(const auto &[Address, Instruction] : Instructions)
        {
            if(auto It = AcceptedInstructions.find(Address);
               It != AcceptedInstructions.end()
               && (It->second.Size != Instruction.Size
                   || It->second.Interval != Instruction.Interval))
            {
                Conflict = true;
                break;
            }
        }
        if(Conflict)
        {
            ++RejectedCandidates;
            continue;
        }
        AcceptedInstructions.insert(Instructions.begin(), Instructions.end());
        AcceptedOperands.insert(Operands.begin(), Operands.end());
        AcceptedCandidates.insert(Fallthrough);
    }
    cs_close(&Handle);

    if(BudgetExceeded)
    {
        std::cerr << "Native PE x64 loop-fallthrough recovery: decode budget "
                     "exceeded; no changes applied\n";
        return;
    }

    std::map<uint64_t, PcRelativeOperand> PlannedOperands;
    std::map<gtirb::DataBlock *, std::vector<std::pair<uint64_t, uint64_t>>> CodeSpansByOwner;
    std::set<uint64_t> CodeInstructions;
    size_t RejectedOperands = 0;
    size_t ExistingOperands = 0;
    for(const auto &[OperandAddress, Operand] : AcceptedOperands)
    {
        gtirb::Section *TargetSection = UniqueSection(Operand.Target);
        if(Operand.OperandSize != 4 || !Operand.SourceSection || !TargetSection)
        {
            ++RejectedOperands;
            continue;
        }
        if(!Operand.Interval || !Operand.Interval->getAddress())
        {
            ++RejectedOperands;
            continue;
        }
        const uint64_t Offset =
            OperandAddress - static_cast<uint64_t>(*Operand.Interval->getAddress());
        if(!Operand.Interval->findSymbolicExpressionsAtOffset(Offset).empty())
        {
            ++ExistingOperands;
            continue;
        }
        PlannedOperands.emplace(OperandAddress, Operand);
        if(TargetSection != Operand.SourceSection)
        {
            CodeInstructions.insert(Operand.Instruction);
            CodeSpansByOwner[Operand.Owner].push_back(
                {Operand.Instruction, Operand.Instruction + Operand.InstructionSize});
        }
    }
    if(PlannedOperands.empty())
    {
        if(CandidateCount != 0)
            std::cerr << "INFO: Native PE x64 loop-fallthrough recovery: "
                      << "candidates " << AcceptedCandidates.size() << '/' << CandidateCount
                      << ", no relocatable operands\n";
        return;
    }

    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    std::map<uint64_t, uint64_t> CodeAlignments;
    for(auto &[Owner, Spans] : CodeSpansByOwner)
    {
        if(!Owner || !Owner->getAddress() || !Owner->getByteInterval())
            continue;
        std::sort(Spans.begin(), Spans.end());
        Spans.erase(std::unique(Spans.begin(), Spans.end()), Spans.end());
        const uint64_t Begin = static_cast<uint64_t>(*Owner->getAddress());
        const uint64_t End = Begin + Owner->getSize();
        uint64_t Cursor = Begin;
        std::vector<std::pair<uint64_t, uint64_t>> Fragments;
        for(const auto &[SpanBegin, SpanEnd] : Spans)
        {
            if(SpanBegin < Cursor || SpanEnd <= SpanBegin || SpanEnd > End)
                continue;
            if(Cursor < SpanBegin)
                Fragments.push_back({Cursor, SpanBegin - Cursor});
            Cursor = SpanEnd;
        }
        if(Cursor < End)
            Fragments.push_back({Cursor, End - Cursor});

        std::optional<std::string> Encoding;
        std::optional<uint64_t> Alignment;
        if(Encodings)
        {
            if(auto It = Encodings->find(Owner->getUUID()); It != Encodings->end())
            {
                Encoding = It->second;
                Encodings->erase(It);
            }
        }
        if(Alignments)
        {
            if(auto It = Alignments->find(Owner->getUUID()); It != Alignments->end())
            {
                Alignment = It->second;
                Alignments->erase(It);
            }
        }
        gtirb::ByteInterval *Interval = Owner->getByteInterval();
        Interval->removeBlock(Owner);
        for(const auto &[FragmentBegin, FragmentSize] : Fragments)
        {
            gtirb::DataBlock *Block = Interval->addBlock<gtirb::DataBlock>(
                Context, FragmentBegin - static_cast<uint64_t>(*Interval->getAddress()),
                FragmentSize);
            if(Encoding && Encodings)
                (*Encodings)[Block->getUUID()] = *Encoding;
            if(Alignment && Alignments && FragmentBegin == Begin)
                (*Alignments)[Block->getUUID()] = *Alignment;
        }
        if(Alignment && (Fragments.empty() || Fragments.front().first != Begin))
            CodeAlignments.emplace(Spans.front().first, *Alignment);
    }

    std::map<uint64_t, gtirb::CodeBlock *> NewCodeBlocks;
    for(uint64_t Address : CodeInstructions)
    {
        auto Instruction = AcceptedInstructions.find(Address);
        if(Instruction == AcceptedInstructions.end() || Instruction->second.Size == 0)
            continue;
        if(!Instruction->second.Interval || !Instruction->second.Interval->getAddress())
            continue;
        gtirb::CodeBlock *Block = Instruction->second.Interval->addBlock<gtirb::CodeBlock>(
            Context, Address - static_cast<uint64_t>(*Instruction->second.Interval->getAddress()),
            Instruction->second.Size, gtirb::DecodeMode::Default);
        NewCodeBlocks.emplace(Address, Block);
        if(Alignments)
        {
            if(auto It = CodeAlignments.find(Address); It != CodeAlignments.end())
                (*Alignments)[Block->getUUID()] = It->second;
        }
    }

    if(souffle::Relation *InFunction = Program.getRelation("function_inference.in_function"))
    {
        for(const auto &[Address, Block] : NewCodeBlocks)
        {
            (void)Block;
            std::optional<uint64_t> Function;
            for(const auto &[OperandAddress, Operand] : PlannedOperands)
            {
                (void)OperandAddress;
                if(Operand.Instruction == Address && Operand.Function)
                {
                    Function = Operand.Function;
                    break;
                }
            }
            if(!Function)
                continue;
            souffle::tuple Row(InFunction);
            Row << gtirb::Addr(Address) << gtirb::Addr(*Function);
            InFunction->insert(Row);
        }
    }

    struct AnchorPlan
    {
        uint64_t SourceBase;
        uint64_t TargetBase;
        bool CrossSection;
    };
    std::map<uint64_t, AnchorPlan> Anchors;
    std::set<uint64_t> RequiredSymbolAddresses;
    auto FindOwnerBase = [&](uint64_t Address) -> std::optional<uint64_t>
    {
        std::optional<uint64_t> Best;
        auto Inspect = [&](const auto &Blocks)
        {
            for(const auto &Block : Blocks)
            {
                if(!IsAttachedInterval(Block.getByteInterval()) || !Block.getAddress()
                   || Block.getSize() == 0)
                    continue;
                const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
                if(Begin <= Address && Address - Begin < Block.getSize()
                   && (!Best || Begin > *Best))
                    Best = Begin;
            }
        };
        Inspect(Module.findCodeBlocksOn(gtirb::Addr(Address)));
        Inspect(Module.findDataBlocksOn(gtirb::Addr(Address)));
        return Best;
    };
    for(auto It = PlannedOperands.begin(); It != PlannedOperands.end();)
    {
        const PcRelativeOperand &Operand = It->second;
        const bool CrossSection = CodeInstructions.count(Operand.Instruction) != 0;
        const auto TargetBase = FindOwnerBase(Operand.Target);
        const auto SourceBase = CrossSection ? std::optional<uint64_t>(Operand.Instruction)
                                             : FindOwnerBase(Operand.Instruction);
        if(!TargetBase || !SourceBase)
        {
            ++RejectedOperands;
            It = PlannedOperands.erase(It);
            continue;
        }
        Anchors.emplace(It->first, AnchorPlan{*SourceBase, *TargetBase, CrossSection});
        RequiredSymbolAddresses.insert(*TargetBase);
        if(!CrossSection)
            RequiredSymbolAddresses.insert(*SourceBase);
        ++It;
    }

    // Dedicated global base symbols avoid local-label PROC scope and AtEnd
    // ambiguity. connectSymbolsToBlocks binds them after all blocks exist.
    std::map<uint64_t, gtirb::Symbol *> SymbolsAtAddress;
    for(uint64_t Address : RequiredSymbolAddresses)
    {
        std::ostringstream BaseName;
        BaseName << "L_" << std::hex << std::nouppercase << Address << "_native_pcrel";
        std::string Name = BaseName.str();
        uint64_t Suffix = 0;
        while(Module.findSymbols(Name))
        {
            std::ostringstream Candidate;
            Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
            Name = Candidate.str();
        }
        gtirb::Symbol *Symbol = Module.addSymbol(Context, gtirb::Addr(Address), Name);
        SymbolsAtAddress.emplace(Address, Symbol);
        if(Symbol)
            NativeTargetSymbols.insert(Symbol->getUUID());
    }

    auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!Sizes)
    {
        Module.addAuxData<gtirb::schema::SymbolicExpressionSizes>(
            gtirb::schema::SymbolicExpressionSizes::Type{});
        Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    }
    auto *MasmBranches = Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    if(!MasmBranches)
    {
        Module.addAuxData<gtirb::schema::MasmPCRelativeBranches>(
            gtirb::schema::MasmPCRelativeBranches::Type{});
        MasmBranches = Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    }

    size_t SameSectionExpressions = 0;
    size_t CrossSectionInstructions = 0;
    for(const auto &[OperandAddress, Operand] : PlannedOperands)
    {
        auto AnchorIt = Anchors.find(OperandAddress);
        if(AnchorIt == Anchors.end() || !Operand.Interval || !Operand.Interval->getAddress())
            continue;
        const AnchorPlan &Plan = AnchorIt->second;
        gtirb::Symbol *TargetSymbol = SymbolsAtAddress[Plan.TargetBase];
        if(!TargetSymbol)
        {
            ++RejectedOperands;
            continue;
        }
        const uint64_t Offset =
            OperandAddress - static_cast<uint64_t>(*Operand.Interval->getAddress());
        if(!Operand.Interval->findSymbolicExpressionsAtOffset(Offset).empty())
        {
            ++RejectedOperands;
            continue;
        }

        const uint64_t TargetDelta = Operand.Target - Plan.TargetBase;
        if(TargetDelta > static_cast<uint64_t>(std::numeric_limits<int64_t>::max()))
        {
            ++RejectedOperands;
            continue;
        }
        if(Plan.CrossSection)
        {
            const auto InstructionIt = AcceptedInstructions.find(Operand.Instruction);
            if(InstructionIt == AcceptedInstructions.end()
               || InstructionIt->second.Size != Operand.InstructionSize)
            {
                ++RejectedOperands;
                continue;
            }
            Operand.Interval->addSymbolicExpression<gtirb::SymAddrConst>(
                Offset, static_cast<int64_t>(TargetDelta), TargetSymbol,
                gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
            // Record the exact instruction only after its expression was
            // materialized successfully.  The earlier CodeInstructions set
            // also contains plans whose target/source anchor validation can
            // fail, so using it as the final atomicity list can validate a
            // different instruction from the expression that survives.
            LateCodeInstructions.push_back(
                {Operand.Instruction, Operand.InstructionSize, Operand.Function});
            ++CrossSectionInstructions;
            if(MasmBranches && Operand.DirectControl)
            {
                const bool SupportedNearBranch =
                    ((Operand.InstructionId == X86_INS_JNE || Operand.InstructionId == X86_INS_JE)
                     && Operand.InstructionSize == 6)
                    || (Operand.InstructionId == X86_INS_JMP && Operand.InstructionSize == 5);
                if(SupportedNearBranch)
                {
                    (*MasmBranches)[gtirb::Offset(
                        Operand.Interval->getUUID(),
                        Operand.Instruction
                            - static_cast<uint64_t>(*Operand.Interval->getAddress()))] = 4;
                }
            }
        }
        else
        {
            gtirb::Symbol *SourceSymbol = SymbolsAtAddress[Plan.SourceBase];
            const uint64_t Next = Operand.Instruction + Operand.InstructionSize;
            if(!SourceSymbol || Next < Plan.SourceBase
               || Next - Plan.SourceBase
                      > static_cast<uint64_t>(std::numeric_limits<int64_t>::max()))
            {
                ++RejectedOperands;
                continue;
            }
            const int64_t RelativeAddend =
                static_cast<int64_t>(TargetDelta) - static_cast<int64_t>(Next - Plan.SourceBase);
            Operand.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
                Offset, int64_t{1}, RelativeAddend, TargetSymbol, SourceSymbol,
                gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
            ++SameSectionExpressions;
        }
        if(Sizes)
            (*Sizes)[gtirb::Offset(Operand.Interval->getUUID(), Offset)] = 4;
    }

    std::cerr << "INFO: Native PE x64 loop-fallthrough recovery: candidates "
              << AcceptedCandidates.size() << '/' << CandidateCount << ", decoded instructions "
              << AcceptedInstructions.size() << ", same-section expressions "
              << SameSectionExpressions << ", cross-section instructions "
              << CrossSectionInstructions << ", rejected candidates " << RejectedCandidates
              << ", rejected operands " << RejectedOperands << ", existing operands "
              << ExistingOperands << '\n';
}

// The native detector above runs while the instruction and function relations
// still exist. Revalidate the small set of proven cross-section instructions
// after every later block-recovery pass, using the live final geometry rather
// than stored DataBlock pointers. A PCREL SymAddrConst in a surviving DataBlock
// is printed as an absolute DWORD by MASM, so accepting the expression without
// accepting its instruction block is not atomic.
void finalizeNativePeX64LoopFallthroughPcRelativeCode(
    gtirb::Context &Context, gtirb::Module &Module, souffle::SouffleProgram &Program,
    std::vector<NativePeX64LoopFallthroughCodeInstruction> Instructions,
    bool RepairGeometry)
{
    if(Instructions.empty())
        return;

    std::sort(Instructions.begin(), Instructions.end(),
              [](const auto &Left, const auto &Right)
              {
                  return std::tie(Left.Address, Left.Size, Left.Function)
                         < std::tie(Right.Address, Right.Size, Right.Function);
              });
    Instructions.erase(std::unique(Instructions.begin(), Instructions.end(),
                                   [](const auto &Left, const auto &Right)
                                   {
                                       return Left.Address == Right.Address
                                              && Left.Size == Right.Size
                                              && Left.Function == Right.Function;
                                   }),
                       Instructions.end());

    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    souffle::Relation *InFunction = Program.getRelation("function_inference.in_function");
    size_t Retained = 0;
    size_t Recovered = 0;
    size_t RejectedGeometry = 0;

    for(const auto &Instruction : Instructions)
    {
        std::set<uint64_t> FunctionAddresses{Instruction.Address};
        if(Instruction.Size == 0
           || Instruction.Address > std::numeric_limits<uint64_t>::max() - Instruction.Size)
        {
            ++RejectedGeometry;
            continue;
        }
        const uint64_t End = Instruction.Address + Instruction.Size;

        // Query the ByteInterval child collections directly. Module's address
        // index can still contain detached blocks after removePreviousModuleContent(),
        // but detached nodes are not serialized and cannot make pprinter treat
        // these bytes as code.
        std::vector<gtirb::CodeBlock *> LiveCode;
        std::vector<gtirb::DataBlock *> LiveData;
        auto IntersectsInstruction = [&](uint64_t Begin, uint64_t Size)
        {
            return Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size
                   && Begin < End && Instruction.Address < Begin + Size;
        };
        auto ContainsInstruction = [&](uint64_t Begin, uint64_t Size)
        {
            return Size != 0 && Begin <= Instruction.Address
                   && Instruction.Address - Begin <= Size
                   && Instruction.Size <= Size - (Instruction.Address - Begin);
        };
        auto CollectLiveGeometry = [&]
        {
            LiveCode.clear();
            LiveData.clear();
            for(gtirb::Section &Section : Module.sections())
            {
                for(gtirb::ByteInterval &Interval : Section.byte_intervals())
                {
                    for(gtirb::CodeBlock *Candidate :
                        ddisasm::findBlocksIntersectingRange<gtirb::CodeBlock>(
                            Interval, gtirb::Addr(Instruction.Address), gtirb::Addr(End)))
                    {
                        gtirb::CodeBlock &Block = *Candidate;
                        if(Block.getAddress()
                           && IntersectsInstruction(
                               static_cast<uint64_t>(*Block.getAddress()), Block.getSize()))
                        {
                            LiveCode.push_back(&Block);
                        }
                    }
                    for(gtirb::DataBlock *Candidate :
                        ddisasm::findBlocksIntersectingRange<gtirb::DataBlock>(
                            Interval, gtirb::Addr(Instruction.Address), gtirb::Addr(End)))
                    {
                        gtirb::DataBlock &Block = *Candidate;
                        if(Block.getAddress()
                           && IntersectsInstruction(
                               static_cast<uint64_t>(*Block.getAddress()), Block.getSize()))
                        {
                            LiveData.push_back(&Block);
                        }
                    }
                }
            }
        };
        CollectLiveGeometry();

        gtirb::CodeBlock *CompleteCode = nullptr;
        bool AmbiguousCode = false;
        for(gtirb::CodeBlock *Block : LiveCode)
        {
            const uint64_t Begin = static_cast<uint64_t>(*Block->getAddress());
            if(!ContainsInstruction(Begin, Block->getSize()))
            {
                AmbiguousCode = true;
                continue;
            }
            if(CompleteCode && CompleteCode != Block)
                AmbiguousCode = true;
            else
                CompleteCode = Block;
        }
        const auto IsExactInstructionBlock = [&](const gtirb::CodeBlock *Block)
        {
            return Block && Block->getAddress()
                   && static_cast<uint64_t>(*Block->getAddress()) == Instruction.Address
                   && Block->getSize() == Instruction.Size;
        };
        if(IsExactInstructionBlock(CompleteCode) && !AmbiguousCode && LiveData.empty())
        {
            ++Retained;
        }
        else
        {
            if(AmbiguousCode || (!CompleteCode && !LiveCode.empty()) || !RepairGeometry)
            {
                ++RejectedGeometry;
                continue;
            }

            gtirb::DataBlock *Owner = nullptr;
            bool AmbiguousOwner = false;
            for(gtirb::DataBlock *Block : LiveData)
            {
                const uint64_t Begin = static_cast<uint64_t>(*Block->getAddress());
                if(!ContainsInstruction(Begin, Block->getSize()))
                {
                    AmbiguousOwner = true;
                    continue;
                }
                if(Owner && Owner != Block)
                    AmbiguousOwner = true;
                else
                    Owner = Block;
            }
            if(AmbiguousOwner || LiveData.size() > 1
               || (!CompleteCode && LiveData.size() != 1)
               || (Owner && (!Owner->getAddress() || !Owner->getByteInterval()
                             || !Owner->getByteInterval()->getAddress())))
            {
                ++RejectedGeometry;
                continue;
            }

            // A containing CodeBlock is not sufficient for pprinter. If bytes
            // before the proven instruction cannot be decoded, pprinter emits
            // the whole block as BYTE/DWORD data and turns the PCREL operand
            // into an absolute ADDR32 relocation. Partition the block while
            // functions, symbol referents, and the CFG are still address-based.
            // The late validation call is deliberately non-mutating.
            gtirb::ByteInterval *CodeInterval = nullptr;
            uint64_t CodeBegin = 0;
            uint64_t CodeEnd = 0;
            gtirb::DecodeMode DecodeMode = gtirb::DecodeMode::Default;
            std::optional<uint64_t> CodeAlignment;
            if(CompleteCode && !IsExactInstructionBlock(CompleteCode))
            {
                CodeInterval = CompleteCode->getByteInterval();
                if(!CompleteCode->getAddress() || !CodeInterval
                   || !CodeInterval->getAddress())
                {
                    ++RejectedGeometry;
                    continue;
                }
                CodeBegin = static_cast<uint64_t>(*CompleteCode->getAddress());
                CodeEnd = CodeBegin + CompleteCode->getSize();
                DecodeMode = CompleteCode->getDecodeMode();
                // Splitting a block which already owns a symbol would require
                // re-indexing that symbol. This recovery runs before
                // connectSymbolsToBlocks(), so encountering one is an ordering
                // violation and must fail without modifying geometry.
                bool HasAttachedSymbol = false;
                for(gtirb::Symbol &Symbol : Module.findSymbols(*CompleteCode))
                {
                    if(Symbol.getReferent<gtirb::CodeBlock>() == CompleteCode)
                    {
                        HasAttachedSymbol = true;
                        break;
                    }
                }
                if(HasAttachedSymbol)
                {
                    ++RejectedGeometry;
                    continue;
                }
                if(Alignments)
                {
                    if(auto It = Alignments->find(CompleteCode->getUUID());
                       It != Alignments->end())
                        CodeAlignment = It->second;
                }
            }

            gtirb::ByteInterval *DataInterval = Owner ? Owner->getByteInterval() : nullptr;
            uint64_t OwnerBegin = 0;
            uint64_t OwnerEnd = 0;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> DataAlignment;
            if(Owner)
            {
                OwnerBegin = static_cast<uint64_t>(*Owner->getAddress());
                OwnerEnd = OwnerBegin + Owner->getSize();
                if(Encodings)
                {
                    if(auto It = Encodings->find(Owner->getUUID()); It != Encodings->end())
                        Encoding = It->second;
                }
                if(Alignments)
                {
                    if(auto It = Alignments->find(Owner->getUUID()); It != Alignments->end())
                        DataAlignment = It->second;
                }
            }

            if(Owner)
            {
                const uint64_t IntervalBegin =
                    static_cast<uint64_t>(*DataInterval->getAddress());
                if(Encodings)
                    Encodings->erase(Owner->getUUID());
                if(Alignments)
                    Alignments->erase(Owner->getUUID());
                DataInterval->removeBlock(Owner);
                auto AddData = [&](uint64_t Begin, uint64_t Limit,
                                   bool PreserveAlignment)
                {
                    if(Begin >= Limit)
                        return;
                    gtirb::DataBlock *Block = DataInterval->addBlock<gtirb::DataBlock>(
                        Context, Begin - IntervalBegin, Limit - Begin);
                    if(Encoding && Encodings)
                        (*Encodings)[Block->getUUID()] = *Encoding;
                    if(PreserveAlignment && DataAlignment && Alignments)
                        (*Alignments)[Block->getUUID()] = *DataAlignment;
                };
                AddData(OwnerBegin, Instruction.Address, true);
                AddData(End, OwnerEnd, false);
            }

            if(CompleteCode && !IsExactInstructionBlock(CompleteCode))
            {
                const uint64_t IntervalBegin =
                    static_cast<uint64_t>(*CodeInterval->getAddress());
                if(Alignments)
                    Alignments->erase(CompleteCode->getUUID());
                CodeInterval->removeBlock(CompleteCode);
                auto AddCode = [&](uint64_t Begin, uint64_t Limit,
                                   bool PreserveAlignment)
                {
                    if(Begin >= Limit)
                        return;
                    gtirb::CodeBlock *Block = CodeInterval->addBlock<gtirb::CodeBlock>(
                        Context, Begin - IntervalBegin, Limit - Begin, DecodeMode);
                    if(PreserveAlignment && CodeAlignment && Alignments)
                        (*Alignments)[Block->getUUID()] = *CodeAlignment;
                    FunctionAddresses.insert(Begin);
                };
                AddCode(CodeBegin, Instruction.Address, true);
                AddCode(Instruction.Address, End, CodeBegin == Instruction.Address);
                AddCode(End, CodeEnd, false);
            }
            else if(!CompleteCode)
            {
                gtirb::ByteInterval *Interval = DataInterval;
                const uint64_t IntervalBegin =
                    static_cast<uint64_t>(*Interval->getAddress());
                gtirb::CodeBlock *Code = Interval->addBlock<gtirb::CodeBlock>(
                    Context, Instruction.Address - IntervalBegin, Instruction.Size,
                    gtirb::DecodeMode::Default);
                if(Instruction.Address == OwnerBegin && DataAlignment && Alignments)
                    (*Alignments)[Code->getUUID()] = *DataAlignment;
            }

            CollectLiveGeometry();
            bool FinalCode = LiveCode.size() == 1
                             && IsExactInstructionBlock(LiveCode.front());
            if(!FinalCode || !LiveData.empty())
            {
                ++RejectedGeometry;
                continue;
            }
            ++Recovered;
        }

        if(InFunction && Instruction.Function)
        {
            for(uint64_t Address : FunctionAddresses)
            {
                souffle::tuple Row(InFunction);
                Row << gtirb::Addr(Address) << gtirb::Addr(*Instruction.Function);
                InFunction->insert(Row);
            }
        }
    }

    std::cerr << "INFO: Finalized native PE x64 loop-fallthrough code: " << Recovered
              << " recovered, " << Retained << " retained, " << RejectedGeometry
              << " rejected geometry\n";
    if(RejectedGeometry != 0)
    {
        throw std::runtime_error(
            "native PE x64 loop-fallthrough expressions were not atomically represented as code");
    }
}

// Materialize exact two-byte UD2 instructions which both analyzers decoded but
// recursive descent retained as data.  The full-block equality requirement is
// important: it prevents carving the byte pair out of a larger data object.
void recoverAnalyzerUd2Blocks(gtirb::Context &Context, gtirb::Module &Module,
                              souffle::SouffleProgram &Program)
{
    size_t Recovered = 0;
    for(auto &Tuple : *Program.getRelation("analyzer_missing_exact_ud2"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        if(!Module.findCodeBlocksOn(Address).empty())
            continue;

        gtirb::DataBlock *Data = nullptr;
        for(gtirb::DataBlock &Block : Module.findDataBlocksOn(Address))
        {
            if(Block.getAddress() && *Block.getAddress() == Address && Block.getSize() == 2)
            {
                Data = &Block;
                break;
            }
        }
        if(!Data)
            continue;
        gtirb::ByteInterval *ByteInterval = Data->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress())
            continue;
        const uint64_t Offset = Address - *ByteInterval->getAddress();
        if(Offset + 2 > ByteInterval->getInitializedSize())
            continue;
        const uint8_t *Bytes = ByteInterval->rawBytes<const uint8_t>();
        if(Bytes[Offset] != 0x0f || Bytes[Offset + 1] != 0x0b)
            continue;

        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        if(Encodings)
            Encodings->erase(Data->getUUID());
        if(Alignments)
            Alignments->erase(Data->getUUID());
        ByteInterval->removeBlock(Data);
        ByteInterval->addBlock<gtirb::CodeBlock>(Context, Offset, 2,
                                                 gtirb::DecodeMode::Default);
        ++Recovered;
    }
    if(Recovered != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " analyzer-confirmed UD2 blocks as code\n";
}

// An absolute address stored in PE32 data must be covered by a HIGHLOW base
// relocation when the image has a relocation table.  This remains true for
// Delphi metadata and literal pools placed in executable sections: the loader
// relocates addresses, not section permissions.  Pointer inference can
// otherwise mistake ordinary integer fields for addresses.  Keep code
// operands, resource-directory fields, and attributed expressions intact;
// remove only plain SymAddrConst expressions which live exclusively in final
// data blocks.
void removeUnrelocatedWritableDataExpressions(gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return;
    }

    const auto *Relocations = Module.getAuxData<gtirb::schema::Relocations>();
    if(!Relocations)
    {
        return;
    }
    std::set<uint64_t> HighlowRelocations;
    for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section, RelType] :
        *Relocations)
    {
        if(Type == "HIGHLOW")
        {
            HighlowRelocations.insert(RawAddress);
        }
    }
    if(HighlowRelocations.empty())
    {
        return;
    }

    size_t Removed = 0;
    for(gtirb::Section &Section : Module.sections())
    {
        if(Section.getName() == ".rsrc")
        {
            continue;
        }
        for(gtirb::ByteInterval &ByteInterval : Section.byte_intervals())
        {
            if(!ByteInterval.getAddress())
            {
                continue;
            }
            std::vector<uint64_t> RemoveOffsets;
            for(auto Expression : ByteInterval.symbolic_expressions())
            {
                const uint64_t Offset = Expression.getOffset();
                const gtirb::Addr Address = *ByteInterval.getAddress() + Offset;
                if(HighlowRelocations.count(static_cast<uint64_t>(Address)) != 0
                   || Module.findDataBlocksOn(Address).empty()
                   || !Module.findCodeBlocksOn(Address).empty())
                {
                    continue;
                }
                const auto *Value =
                    std::get_if<gtirb::SymAddrConst>(&Expression.getSymbolicExpression());
                if(Value && Value->Attributes.empty())
                {
                    RemoveOffsets.push_back(Offset);
                }
            }
            for(uint64_t Offset : RemoveOffsets)
            {
                if(auto *Sizes =
                       Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
                {
                    Sizes->erase(gtirb::Offset(ByteInterval.getUUID(), Offset));
                }
                ByteInterval.removeSymbolicExpression(Offset);
                ++Removed;
            }
        }
    }
    if(Removed != 0)
    {
        std::cerr << "INFO: Removed " << Removed
                  << " unrelocated symbolic expressions from writable PE data\n";
    }
}

// Analyzer exports can mistake an immediate bit mask whose numeric value is
// the preferred PE image base for an address.  This is particularly damaging
// for TEST/OR/AND/XOR: turning the literal into ___ImageBase makes the branch
// layout-dependent after relinking.  The PE loader provides an authoritative
// discriminator.  In a relocatable IA32 image, a real absolute address operand
// has a HIGHLOW relocation at its exact four-byte field; a literal mask does
// not.  Apply this check to the final GTIRB as well as the Datalog candidate,
// because analyzer-specific late materializers can bypass symbolic_operand.
void removeUnrelocatedPeImageBaseLogicalImmediateExpressions(
    gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return;
    }

    auto *Sizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    const auto *Relocations =
        Module.getAuxData<gtirb::schema::Relocations>();
    if(!Sizes || !Relocations)
    {
        return;
    }

    std::set<uint64_t> HighlowRelocations;
    for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section,
                     RelType] : *Relocations)
    {
        if(Type == "HIGHLOW")
        {
            HighlowRelocations.insert(RawAddress);
        }
    }
    // Without any base-relocation table there is no loader contract by which
    // to distinguish a fixed-base pointer from an integer of the same value.
    if(HighlowRelocations.empty())
    {
        return;
    }

    struct Candidate
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        uint64_t Address;
    };
    std::vector<Candidate> Candidates;
    const uint64_t ImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    for(gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        if(!ByteInterval.getAddress())
        {
            continue;
        }
        const uint64_t IntervalAddress =
            static_cast<uint64_t>(*ByteInterval.getAddress());
        for(auto Expression : ByteInterval.symbolic_expressions())
        {
            const uint64_t Offset = Expression.getOffset();
            auto SizeIt = Sizes->find(
                gtirb::Offset(ByteInterval.getUUID(), Offset));
            // Late analyzer materializers may conservatively record a size of
            // one even for a four-byte immediate.  Do not trust that value to
            // prove the operand width here: Capstone below must identify this
            // exact slot as an imm32 in a logical instruction.
            if(SizeIt == Sizes->end()
               || Offset > ByteInterval.getInitializedSize()
               || 4 > ByteInterval.getInitializedSize() - Offset)
            {
                continue;
            }
            const auto *Value = std::get_if<gtirb::SymAddrConst>(
                &Expression.getSymbolicExpression());
            if(!Value || !Value->Sym || !Value->Attributes.empty())
            {
                continue;
            }

            bool ResolvesToImageBase = false;
            if(Value->Sym->getAddress())
            {
                const uint64_t SymbolAddress =
                    static_cast<uint64_t>(*Value->Sym->getAddress());
                if(Value->Offset >= 0)
                {
                    const uint64_t Delta =
                        static_cast<uint64_t>(Value->Offset);
                    ResolvesToImageBase =
                        SymbolAddress <= std::numeric_limits<uint64_t>::max()
                                             - Delta
                        && SymbolAddress + Delta == ImageBase;
                }
                else
                {
                    const uint64_t Delta =
                        static_cast<uint64_t>(-(Value->Offset + 1)) + 1;
                    ResolvesToImageBase = SymbolAddress >= Delta
                                          && SymbolAddress - Delta == ImageBase;
                }
            }
            if(!ResolvesToImageBase
               && !(Value->Offset == 0
                    && (Value->Sym->getName() == "___ImageBase"
                        || Value->Sym->getName() == "__ImageBase")))
            {
                continue;
            }

            const uint64_t Address = IntervalAddress + Offset;
            if(Address < IntervalAddress
               || HighlowRelocations.count(Address) != 0)
            {
                continue;
            }
            Candidates.push_back({&ByteInterval, Offset, Address});
        }
    }
    if(Candidates.empty())
    {
        return;
    }

    csh Handle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Handle) != CS_ERR_OK)
    {
        return;
    }
    cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);

    std::set<std::pair<gtirb::ByteInterval *, uint64_t>> Remove;
    for(const Candidate &Item : Candidates)
    {
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Item.Address)))
        {
            const gtirb::ByteInterval *ByteInterval = Block.getByteInterval();
            if(ByteInterval != Item.Interval || !Block.getAddress()
               || Block.getSize() == 0
               || Block.getOffset() > ByteInterval->getInitializedSize()
               || Block.getSize()
                      > ByteInterval->getInitializedSize() - Block.getOffset())
            {
                continue;
            }
            const uint64_t BlockAddress =
                static_cast<uint64_t>(*Block.getAddress());
            if(Item.Address < BlockAddress
               || Item.Address - BlockAddress > Block.getSize()
               || 4 > Block.getSize() - (Item.Address - BlockAddress))
            {
                continue;
            }

            cs_insn *Instructions = nullptr;
            const size_t Count = cs_disasm(
                Handle,
                ByteInterval->rawBytes<const uint8_t>() + Block.getOffset(),
                static_cast<size_t>(Block.getSize()), BlockAddress, 0,
                &Instructions);
            bool ProvenMask = false;
            for(size_t Index = 0; Index < Count && !ProvenMask; ++Index)
            {
                const cs_insn &Instruction = Instructions[Index];
                if(!Instruction.detail)
                {
                    continue;
                }
                switch(Instruction.id)
                {
                case X86_INS_AND:
                case X86_INS_OR:
                case X86_INS_TEST:
                case X86_INS_XOR:
                    break;
                default:
                    continue;
                }
                const cs_x86 &X86 = Instruction.detail->x86;
                if(X86.encoding.imm_size != 4
                   || Instruction.address + X86.encoding.imm_offset
                          != Item.Address)
                {
                    continue;
                }
                for(uint8_t OperandIndex = 0;
                    OperandIndex < X86.op_count; ++OperandIndex)
                {
                    if(X86.operands[OperandIndex].type == X86_OP_IMM
                       && static_cast<uint32_t>(
                              X86.operands[OperandIndex].imm)
                              == static_cast<uint32_t>(ImageBase))
                    {
                        ProvenMask = true;
                        break;
                    }
                }
            }
            if(Instructions)
            {
                cs_free(Instructions, Count);
            }
            if(ProvenMask)
            {
                Remove.emplace(Item.Interval, Item.Offset);
                break;
            }
        }
    }
    cs_close(&Handle);

    for(const auto &[ByteInterval, Offset] : Remove)
    {
        ByteInterval->removeSymbolicExpression(Offset);
        Sizes->erase(gtirb::Offset(ByteInterval->getUUID(), Offset));
    }
    if(!Remove.empty())
    {
        std::cerr << "INFO: Removed " << Remove.size()
                  << " unrelocated PE image-base logical mask expressions\n";
    }
}

// Remove an address expression only when IDA identifies the complete operand
// slot as an explicit data item and Ghidra independently confirms that no
// instruction overlaps it.  This catches accidental short-Jcc decodes inside
// strings and serialized metadata.  Relocations and analyzer pointer facts are
// hard vetoes: those slots carry real layout-dependent address semantics even
// when IDA chose a data presentation.
void removeAnalyzerConfirmedFalseDataExpressions(
    gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return;
    }

    using Range = std::pair<uint64_t, uint64_t>;
    std::vector<Range> ExactDataItems;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_exact_data_item_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            ExactDataItems.emplace_back(Begin, Begin + Size);
    }
    std::sort(ExactDataItems.begin(), ExactDataItems.end());
    std::vector<Range> ExactDataCoverage;
    ExactDataCoverage.reserve(ExactDataItems.size());
    for(const Range &Item : ExactDataItems)
    {
        // Adjacent IDA directives form one continuous data proof.  This is
        // needed when a false short-Jcc consumes the last byte of a string
        // directive as its opcode and the first byte of the following DW as
        // its displacement.
        if(ExactDataCoverage.empty()
           || ExactDataCoverage.back().second < Item.first)
            ExactDataCoverage.push_back(Item);
        else
            ExactDataCoverage.back().second =
                std::max(ExactDataCoverage.back().second, Item.second);
    }
    const auto IsCoveredByExactDataItems = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            ExactDataCoverage.begin(), ExactDataCoverage.end(), Begin,
            [](const Range &Item, uint64_t Address) {
                return Item.second <= Address;
            });
        return It != ExactDataCoverage.end() && It->first <= Begin
               && End <= It->second;
    };

    if(ExactDataItems.empty())
        return;

    std::vector<Range> VetoRanges;
    const auto AddVeto = [&](uint64_t Begin, uint64_t Size) {
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            VetoRanges.emplace_back(Begin, Begin + Size);
    };
    for(auto &Tuple : *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        AddVeto(Begin, Size);
    }
    for(auto &Tuple : *Program.getRelation("analyzer_pointer_slot"))
    {
        gtirb::Addr Address, Value;
        uint64_t Size;
        Tuple >> Address >> Value >> Size;
        (void)Value;
        AddVeto(static_cast<uint64_t>(Address), Size);
    }
    for(auto &Tuple : *Program.getRelation("analyzer_ida_offset_dword"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        AddVeto(static_cast<uint64_t>(Address), 4);
    }
    if(const auto *Relocations = Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section,
                         RelType] : *Relocations)
        {
            if(Type == "HIGHLOW")
                AddVeto(RawAddress, 4);
        }
    }
    std::sort(VetoRanges.begin(), VetoRanges.end());
    std::vector<Range> MergedVetoRanges;
    for(const Range &Item : VetoRanges)
    {
        if(MergedVetoRanges.empty()
           || MergedVetoRanges.back().second < Item.first)
            MergedVetoRanges.push_back(Item);
        else
            MergedVetoRanges.back().second =
                std::max(MergedVetoRanges.back().second, Item.second);
    }
    const auto HasVetoOverlap = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            MergedVetoRanges.begin(), MergedVetoRanges.end(), Begin,
            [](const Range &Item, uint64_t Address) {
                return Item.second <= Address;
            });
        return It != MergedVetoRanges.end() && It->first < End;
    };
    auto *Sizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!Sizes)
        return;
    size_t Removed = 0;
    for(gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        if(!ByteInterval.getAddress())
            continue;
        const uint64_t IntervalBegin =
            static_cast<uint64_t>(*ByteInterval.getAddress());
        std::vector<uint64_t> RemoveOffsets;
        const auto Bytes = ByteInterval.rawBytes<const uint8_t>();
        for(auto Expression : ByteInterval.symbolic_expressions())
        {
            const uint64_t Offset = Expression.getOffset();
            auto SizeIt = Sizes->find(
                gtirb::Offset(ByteInterval.getUUID(), Offset));
            if(SizeIt == Sizes->end() || SizeIt->second == 0
               || Offset > ByteInterval.getSize()
               || SizeIt->second > ByteInterval.getSize() - Offset)
                continue;
            const auto *Value = std::get_if<gtirb::SymAddrConst>(
                &Expression.getSymbolicExpression());
            if(!Value || !Value->Sym || !Value->Sym->getAddress()
               || !Value->Attributes.empty())
                continue;
            const uint64_t Begin = IntervalBegin + Offset;
            const uint64_t End = Begin + SizeIt->second;
            // The proven false-positive class is an accidental short Jcc:
            // one opcode byte (70..7f) followed by the one-byte displacement
            // represented by this expression.  Requiring that exact encoding
            // prevents ordinary four-byte metadata pointers inside the same
            // IDA data items from being discarded.
            // The slot is proved false by ownership of the encoded source,
            // not by where its accidental disp8 happens to land.  Requiring a
            // particular target class misses the same bogus Jcc whenever its
            // random byte lands in metadata instead of code.  Genuine Jcc
            // instructions remain protected by the analyzer-instruction veto.
            if(SizeIt->second == 1 && Offset != 0
               && Bytes[Offset - 1] >= 0x70 && Bytes[Offset - 1] <= 0x7f
               && IsCoveredByExactDataItems(Begin - 1, End)
               && !HasVetoOverlap(Begin - 1, End))
                RemoveOffsets.push_back(Offset);
        }
        for(uint64_t Offset : RemoveOffsets)
        {
            ByteInterval.removeSymbolicExpression(Offset);
            Sizes->erase(gtirb::Offset(ByteInterval.getUUID(), Offset));
            ++Removed;
        }
    }
    if(Removed != 0)
        std::cerr << "INFO: Removed " << Removed
                  << " analyzer-confirmed false data expressions\n";
}

// A symbolic expression inside selected code is live only when it occupies the
// complete immediate/displacement slot of the final raw instruction lattice.
// Late recovery passes can otherwise leave an expression from an overlapping
// rejected decode in the middle of a surviving instruction.  Remove only a
// slot independently confirmed by Ghidra and Capstone, and never remove a PE
// relocation or analyzer-declared pointer field.
// Remove only a proven short-Jcc expression from a rejected overlapping decode.
// SymbolicExpressionSizes is not sufficient evidence for deleting other code
// expressions: imported imm32 operands can carry a one-byte size annotation.
// Require the raw branch target (including the symbol addend) and the actual
// selected instruction lattice, not merely an analyzer instruction inside code.
void removeOverlappingShortBranchExpressions(
    gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return;

    auto *Sizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!Sizes)
        return;

    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple : *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size == 0 || Begin > std::numeric_limits<uint64_t>::max() - Size)
            continue;
        auto [It, Inserted] = AnalyzerInstructions.emplace(Begin, Size);
        if(!Inserted && It->second != Size)
            It->second = 0;
    }

    using AddressRange = std::pair<uint64_t, uint64_t>;
    std::vector<AddressRange> VetoRanges;
    const auto AddVeto = [&](uint64_t Begin, uint64_t Size) {
        if(Size != 0 && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            VetoRanges.emplace_back(Begin, Begin + Size);
    };
    if(const auto *Relocations =
           Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section,
                         RelType] : *Relocations)
        {
            if(Type == "HIGHLOW")
                AddVeto(RawAddress, 4);
        }
    }
    if(souffle::Relation *PointerSlots =
           Program.getRelation("analyzer_pointer_slot"))
    {
        for(auto &Tuple : *PointerSlots)
        {
            gtirb::Addr Address, Value;
            uint64_t Size;
            Tuple >> Address >> Value >> Size;
            (void)Value;
            AddVeto(static_cast<uint64_t>(Address), Size);
        }
    }
    if(souffle::Relation *Offsets =
           Program.getRelation("analyzer_ida_offset_dword"))
    {
        for(auto &Tuple : *Offsets)
        {
            gtirb::Addr Address;
            Tuple >> Address;
            AddVeto(static_cast<uint64_t>(Address), 4);
        }
    }
    std::sort(VetoRanges.begin(), VetoRanges.end());
    std::vector<AddressRange> MergedVetoRanges;
    for(const AddressRange &Range : VetoRanges)
    {
        if(MergedVetoRanges.empty()
           || MergedVetoRanges.back().second < Range.first)
            MergedVetoRanges.push_back(Range);
        else
            MergedVetoRanges.back().second =
                std::max(MergedVetoRanges.back().second, Range.second);
    }
    const auto HasVetoOverlap = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            MergedVetoRanges.begin(), MergedVetoRanges.end(), Begin,
            [](const AddressRange &Range, uint64_t Address) {
                return Range.second <= Address;
            });
        return It != MergedVetoRanges.end() && It->first < End;
    };

    csh Decoder = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Decoder) != CS_ERR_OK)
        return;
    cs_option(Decoder, CS_OPT_DETAIL, CS_OPT_ON);
    ModuleByteReader Reader(Module);
    size_t Removed = 0;
    for(gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        if(!ByteInterval.getAddress())
            continue;
        const uint64_t IntervalBegin =
            static_cast<uint64_t>(*ByteInterval.getAddress());
        std::vector<uint64_t> RemoveOffsets;
        for(auto Expression : ByteInterval.symbolic_expressions())
        {
            const uint64_t Offset = Expression.getOffset();
            auto SizeIt = Sizes->find(
                gtirb::Offset(ByteInterval.getUUID(), Offset));
            if(SizeIt == Sizes->end() || SizeIt->second != 1 || Offset == 0
               || Offset >= ByteInterval.getInitializedSize()
               || IntervalBegin > UINT32_MAX
               || Offset >= UINT32_MAX - IntervalBegin)
                continue;
            const uint64_t Begin = IntervalBegin + Offset;
            const uint64_t End = Begin + 1;
            const auto *Value = std::get_if<gtirb::SymAddrConst>(
                &Expression.getSymbolicExpression());
            if(!Value || !Value->Sym || !Value->Sym->getAddress()
               || !Value->Attributes.empty())
                continue;
            const uint64_t SymbolAddress =
                static_cast<uint64_t>(*Value->Sym->getAddress());
            const auto Opcode = Reader.read(Begin - 1, 1);
            const auto Displacement = Reader.read(Begin, 1);
            if(SymbolAddress > UINT32_MAX || !Opcode || !Displacement
               || *Opcode < 0x70 || *Opcode > 0x7f)
                continue;
            const uint32_t RawTarget = static_cast<uint32_t>(
                static_cast<int64_t>(End)
                + static_cast<int8_t>(*Displacement));
            if(Value->Offset != static_cast<int64_t>(RawTarget)
                                    - static_cast<int64_t>(SymbolAddress))
                continue;
            auto Instruction = AnalyzerInstructions.upper_bound(Begin);
            if(Instruction == AnalyzerInstructions.begin())
                continue;
            --Instruction;
            const uint64_t InstructionBegin = Instruction->first;
            const uint64_t InstructionSize = Instruction->second;
            if(InstructionSize == 0 || InstructionSize > 15
               || InstructionBegin
                      > std::numeric_limits<uint64_t>::max() - InstructionSize)
                continue;
            const uint64_t InstructionEnd = InstructionBegin + InstructionSize;
            if(Begin - 1 <= InstructionBegin || End > InstructionEnd
               || HasVetoOverlap(Begin, End))
                continue;

            const gtirb::CodeBlock *Selected = nullptr;
            bool Ambiguous = false;
            for(uint64_t Address = InstructionBegin; Address < InstructionEnd;
                ++Address)
            {
                for(const gtirb::CodeBlock &Block :
                    Module.findCodeBlocksOn(gtirb::Addr(Address)))
                {
                    if(Block.getSize() == 0)
                        continue;
                    if(Selected && Selected != &Block)
                        Ambiguous = true;
                    Selected = &Block;
                }
            }
            if(!Selected || Ambiguous || !Selected->getAddress()
               || Selected->getByteInterval() != &ByteInterval
               || Selected->getDecodeMode() != gtirb::DecodeMode::Default)
                continue;
            const uint64_t BlockBegin =
                static_cast<uint64_t>(*Selected->getAddress());
            if(BlockBegin > InstructionBegin || InstructionEnd < IntervalBegin
               || InstructionEnd - BlockBegin > Selected->getSize()
               || InstructionEnd - IntervalBegin
                      > ByteInterval.getInitializedSize())
                continue;

            // Decode from the surviving block start. An analyzer row alone does
            // not prove that this instruction belongs to the selected lattice.
            const uint8_t *Cursor = ByteInterval.rawBytes<const uint8_t>()
                                    + Selected->getOffset();
            size_t Remaining =
                static_cast<size_t>(InstructionEnd - BlockBegin);
            uint64_t Address = BlockBegin;
            cs_insn *Decoded = cs_malloc(Decoder);
            if(!Decoded)
                continue;
            bool Complete = true;
            while(Address < InstructionEnd)
            {
                if(!cs_disasm_iter(Decoder, &Cursor, &Remaining, &Address,
                                   Decoded))
                {
                    Complete = false;
                    break;
                }
            }
            bool ExactInstruction =
                Complete && Address == InstructionEnd
                && Decoded->address == InstructionBegin
                && Decoded->size == InstructionSize && Decoded->detail;
            bool ExactOperand = false;
            if(ExactInstruction)
            {
                const cs_x86 &X86 = Decoded[0].detail->x86;
                ExactOperand =
                    (X86.encoding.imm_size == SizeIt->second
                     && InstructionBegin + X86.encoding.imm_offset == Begin)
                    || (X86.encoding.disp_size == SizeIt->second
                        && InstructionBegin + X86.encoding.disp_offset == Begin);
            }
            cs_free(Decoded, 1);
            if(ExactInstruction && !ExactOperand)
                RemoveOffsets.push_back(Offset);
        }
        for(uint64_t Offset : RemoveOffsets)
        {
            ByteInterval.removeSymbolicExpression(Offset);
            Sizes->erase(gtirb::Offset(ByteInterval.getUUID(), Offset));
            ++Removed;
        }
    }
    cs_close(&Decoder);
    if(Removed != 0)
        std::cerr << "INFO: Removed " << Removed
                  << " proven overlapping short-branch expressions\n";
}

// A symbolic operand can survive when an accidental instruction is retyped as
// Delphi metadata.  If that operand begins at a real PE32 HIGHLOW relocation,
// the loader contract and the original four bytes are authoritative: the
// expression must resolve to the stored preferred-image VA.  Repair only an
// already-existing SymAddrConst and only when an exact address-named local
// symbol for the stored target already exists.  This changes neither block
// classification nor the set of symbolic fields.
void repairMismatchedPeHighlowExpressions(gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return;
    }

    const auto *Relocations = Module.getAuxData<gtirb::schema::Relocations>();
    if(!Relocations)
    {
        return;
    }
    std::set<uint64_t> HighlowRelocations;
    for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section, RelType] :
        *Relocations)
    {
        if(Type == "HIGHLOW")
        {
            HighlowRelocations.insert(RawAddress);
        }
    }
    if(HighlowRelocations.empty())
    {
        return;
    }

    struct Repair
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        gtirb::Symbol *Target;
        gtirb::SymAttributeSet Attributes;
    };
    std::vector<Repair> Repairs;
    const ModuleByteReader Reader(Module);
    for(gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        if(!ByteInterval.getAddress())
        {
            continue;
        }
        const uint64_t IntervalAddress =
            static_cast<uint64_t>(*ByteInterval.getAddress());
        for(auto Expression : ByteInterval.symbolic_expressions())
        {
            const uint64_t Offset = Expression.getOffset();
            const uint64_t Address = IntervalAddress + Offset;
            if(HighlowRelocations.count(Address) == 0)
            {
                continue;
            }
            const auto *Value =
                std::get_if<gtirb::SymAddrConst>(&Expression.getSymbolicExpression());
            if(!Value || !Value->Sym || !Value->Sym->getAddress())
            {
                continue;
            }
            const auto StoredTarget = Reader.read(Address, 4);
            if(!StoredTarget)
            {
                continue;
            }
            const int64_t CurrentTarget =
                static_cast<int64_t>(static_cast<uint64_t>(*Value->Sym->getAddress()))
                + Value->Offset;
            if(CurrentTarget == static_cast<int64_t>(*StoredTarget))
            {
                continue;
            }

            std::ostringstream LocalName;
            LocalName << ".L_" << std::hex << *StoredTarget;
            gtirb::Symbol *Target =
                findSymbol(Module, gtirb::Addr(*StoredTarget), LocalName.str());
            if(!Target)
            {
                continue;
            }
            Repairs.push_back(
                Repair{&ByteInterval, Offset, Target, Value->Attributes});
        }
    }

    for(const Repair &Item : Repairs)
    {
        Item.Interval->removeSymbolicExpression(Item.Offset);
        Item.Interval->addSymbolicExpression<gtirb::SymAddrConst>(
            Item.Offset, 0, Item.Target, Item.Attributes);
    }
    if(!Repairs.empty())
    {
        std::cerr << "INFO: Repaired " << Repairs.size()
                  << " PE HIGHLOW expressions whose targets disagreed with raw DWORDs\n";
    }
}

// A four-byte PE HIGHLOW expression can inherit accidental x86 instruction
// boundaries when code is later retyped as data.  A symbolic DWORD split over
// multiple DataBlocks is not useful to the printer and can preserve a stale
// one-byte opcode boundary inside the relocation field.  Repartition only
// fields which already have a four-byte symbolic expression, contain no final
// code, and are covered by multiple contiguous DataBlocks.  When the split
// blocks exactly cover the DWORD, preserve symbols at their original addresses:
// the field-start symbols remain attached to the enlarged owner and interior
// symbols become integral aliases.  The relocation itself supplies both exact
// boundaries; no analyzer address or byte signature is involved.
void normalizeSplitPeHighlowDataBlocks(gtirb::Context &Context, gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return;
    }
    const auto *Relocations = Module.getAuxData<gtirb::schema::Relocations>();
    auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!Relocations || !Sizes)
    {
        return;
    }

    std::map<gtirb::UUID, std::vector<gtirb::Symbol *>> SymbolsByDataBlock;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        if(auto *Block = Symbol.getReferent<gtirb::DataBlock>())
        {
            SymbolsByDataBlock[Block->getUUID()].push_back(&Symbol);
        }
    }
    const auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    const auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();

    std::vector<uint64_t> HighlowRelocations;
    for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section, RelType] :
        *Relocations)
    {
        if(Type == "HIGHLOW")
        {
            HighlowRelocations.push_back(RawAddress);
        }
    }
    std::sort(HighlowRelocations.begin(), HighlowRelocations.end());

    size_t Normalized = 0;
    for(uint64_t Address : HighlowRelocations)
    {
        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(Address));
        if(Intervals.empty())
        {
            continue;
        }
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || gtirb::Addr(Address + 4)
                  > *ByteInterval.getAddress() + ByteInterval.getSize())
        {
            continue;
        }
        const uint64_t ExpressionOffset =
            Address - static_cast<uint64_t>(*ByteInterval.getAddress());
        auto Expressions = ByteInterval.findSymbolicExpressionsAtOffset(
            ExpressionOffset, ExpressionOffset + 1);
        bool HasAddressExpression = false;
        for(auto Expression : Expressions)
        {
            if(Expression.getOffset() != ExpressionOffset)
            {
                continue;
            }
            if(std::get_if<gtirb::SymAddrConst>(
                   &Expression.getSymbolicExpression()))
            {
                HasAddressExpression = true;
                break;
            }
        }
        if(!HasAddressExpression)
        {
            continue;
        }
        (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), ExpressionOffset)] = 4;

        std::set<gtirb::DataBlock *> CoveredBlocks;
        bool Valid = true;
        for(uint64_t Byte = Address; Byte < Address + 4; ++Byte)
        {
            if(!Module.findCodeBlocksOn(gtirb::Addr(Byte)).empty())
            {
                Valid = false;
                break;
            }
            auto Data = Module.findDataBlocksOn(gtirb::Addr(Byte));
            if(Data.begin() == Data.end())
            {
                Valid = false;
                break;
            }
            gtirb::DataBlock *Only = nullptr;
            for(gtirb::DataBlock &Block : Data)
            {
                if(Block.getByteInterval() != &ByteInterval || Only)
                {
                    Valid = false;
                    break;
                }
                Only = &Block;
            }
            if(!Valid || !Only)
            {
                Valid = false;
                break;
            }
            CoveredBlocks.insert(Only);
        }
        if(!Valid || CoveredBlocks.size() <= 1)
        {
            continue;
        }

        std::vector<gtirb::DataBlock *> Blocks(CoveredBlocks.begin(),
                                                CoveredBlocks.end());
        std::sort(Blocks.begin(), Blocks.end(), [](const auto *Left, const auto *Right) {
            return *Left->getAddress() < *Right->getAddress();
        });
        uint64_t WindowBegin = static_cast<uint64_t>(*Blocks.front()->getAddress());
        uint64_t Cursor = WindowBegin;
        bool HasMetadata = false;
        bool HasReferents = false;
        bool HasAtEndReferent = false;
        for(const gtirb::DataBlock *Block : Blocks)
        {
            if(!Block->getAddress()
               || static_cast<uint64_t>(*Block->getAddress()) != Cursor
               || (Alignments && Alignments->count(Block->getUUID()) != 0)
               || (Encodings && Encodings->count(Block->getUUID()) != 0))
            {
                HasMetadata = true;
                break;
            }
            if(auto Symbols = SymbolsByDataBlock.find(Block->getUUID());
               Symbols != SymbolsByDataBlock.end())
            {
                HasReferents = true;
                for(const gtirb::Symbol *Symbol : Symbols->second)
                {
                    if(Symbol->getAtEnd() || !Symbol->getAddress())
                    {
                        HasAtEndReferent = true;
                        break;
                    }
                }
            }
            Cursor += Block->getSize();
        }
        if(HasMetadata || HasAtEndReferent || WindowBegin > Address
           || Cursor < Address + 4)
        {
            continue;
        }

        // A common late-recovery case is a DWORD divided into 1+3 bytes by an
        // inferred label.  Keep every symbol and UUID, but make the relocation
        // field one positive DataBlock.  Interior labels remain at the same VA
        // as integral aliases; pprinter can materialize their zero-sized
        // referents without splitting the DWORD again.
        if(WindowBegin == Address && Cursor == Address + 4)
        {
            struct PreservedSymbol
            {
                gtirb::Symbol *Symbol;
                gtirb::Addr Address;
            };
            std::vector<PreservedSymbol> PreservedSymbols;
            for(gtirb::DataBlock *Block : Blocks)
            {
                if(auto Symbols = SymbolsByDataBlock.find(Block->getUUID());
                   Symbols != SymbolsByDataBlock.end())
                {
                    for(gtirb::Symbol *Symbol : Symbols->second)
                    {
                        PreservedSymbols.push_back(
                            PreservedSymbol{Symbol, *Symbol->getAddress()});
                    }
                }
            }
            for(const PreservedSymbol &Item : PreservedSymbols)
            {
                if(!Module.removeSymbol(Item.Symbol))
                {
                    throw std::runtime_error(
                        "normalizeSplitPeHighlowDataBlocks: failed to detach symbol");
                }
                Item.Symbol->setAddress(Item.Address);
                Module.addSymbol(Item.Symbol);
            }
            for(gtirb::DataBlock *Block : Blocks)
            {
                ByteInterval.removeBlock(Block);
            }
            gtirb::DataBlock *Owner = Blocks.front();
            Owner->setSize(4);
            ByteInterval.addBlock(ExpressionOffset, Owner);
            for(const PreservedSymbol &Item : PreservedSymbols)
            {
                if(Item.Address != gtirb::Addr(Address))
                {
                    continue;
                }
                if(!Module.removeSymbol(Item.Symbol))
                {
                    throw std::runtime_error(
                        "normalizeSplitPeHighlowDataBlocks: failed to rebind symbol");
                }
                Item.Symbol->setReferent(Owner);
                Module.addSymbol(Item.Symbol);
            }
            ++Normalized;
            continue;
        }

        // Repartitioning a wider window would move the boundaries of referenced
        // blocks.  Keep the conservative historical behaviour for that case.
        if(HasReferents)
        {
            continue;
        }

        for(gtirb::DataBlock *Block : Blocks)
        {
            ByteInterval.removeBlock(Block);
        }
        const uint64_t IntervalAddress =
            static_cast<uint64_t>(*ByteInterval.getAddress());
        auto AddData = [&](uint64_t Begin, uint64_t End) {
            if(Begin < End)
            {
                ByteInterval.addBlock<gtirb::DataBlock>(
                    Context, Begin - IntervalAddress, End - Begin);
            }
        };
        AddData(WindowBegin, Address);
        AddData(Address, Address + 4);
        AddData(Address + 4, Cursor);
        ++Normalized;
    }
    if(Normalized != 0)
    {
        std::cerr << "INFO: Normalized " << Normalized
                  << " PE HIGHLOW DWORDs split across final data blocks\n";
    }
}

// Some PE32 images reserve a handful of trailing BSS slots which are addressed
// by code but lie just beyond the materialized zero-fill ByteInterval.  When an
// analyzer independently identifies the exact absolute operand bytes, keep the
// assembly relocatable by anchoring the target to the final BSS object plus an
// addend.  This does not expand BSS or invent a project-specific address.
void recoverAnalyzerTrailingBssOperands(gtirb::Module &Module,
                                        souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return;

    struct Anchor
    {
        uint64_t NamedAddress;
        gtirb::Symbol *Symbol;
    };
    std::map<gtirb::UUID, std::vector<Anchor>> Anchors;
    const std::regex LocalLabelPattern(R"(^\.L_([0-9a-fA-F]+)$)");
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        std::smatch Match;
        const std::string Name = Symbol.getName();
        auto *Block = Symbol.getReferent<gtirb::DataBlock>();
        if(!Block || !Block->getAddress()
           || !std::regex_match(Name, Match, LocalLabelPattern))
            continue;
        const uint64_t NamedAddress = std::stoull(Match[1].str(), nullptr, 16);
        Anchors[Block->getUUID()].push_back({NamedAddress, &Symbol});
    }

    std::set<uint64_t> Existing;
    for(const gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        if(!ByteInterval.getAddress())
            continue;
        for(auto Expression : ByteInterval.symbolic_expressions())
            Existing.insert(static_cast<uint64_t>(*ByteInterval.getAddress())
                            + Expression.getOffset());
    }

    size_t Recovered = 0;
    for(auto &Tuple : *Program.getRelation("analyzer_absolute_operand_final"))
    {
        gtirb::Addr Address, Target;
        Tuple >> Address >> Target;
        if(Existing.count(static_cast<uint64_t>(Address)) != 0
           || Module.findCodeBlocksOn(Address).empty())
            continue;

        gtirb::ByteInterval *BssInterval = nullptr;
        for(gtirb::Section &Section : Module.sections())
        {
            if(Section.getName() != ".bss")
                continue;
            for(gtirb::ByteInterval &ByteInterval : Section.byte_intervals())
            {
                if(!ByteInterval.getAddress())
                    continue;
                const gtirb::Addr End = *ByteInterval.getAddress() + ByteInterval.getSize();
                if(End <= Target && Target < End + 4 * 4)
                {
                    BssInterval = &ByteInterval;
                    break;
                }
            }
        }
        if(!BssInterval || !BssInterval->getAddress())
            continue;

        const gtirb::Addr BssEnd = *BssInterval->getAddress() + BssInterval->getSize();
        gtirb::DataBlock *LastBlock = nullptr;
        for(gtirb::DataBlock &Block : BssInterval->data_blocks())
        {
            if(Block.getAddress() && *Block.getAddress() + Block.getSize() == BssEnd)
            {
                LastBlock = &Block;
                break;
            }
        }
        if(!LastBlock)
            continue;
        auto Candidates = Anchors.find(LastBlock->getUUID());
        if(Candidates == Anchors.end())
            continue;
        auto AnchorIt = std::find_if(
            Candidates->second.begin(), Candidates->second.end(),
            [&](const Anchor &Item) {
                return Item.NamedAddress == static_cast<uint64_t>(*LastBlock->getAddress());
            });
        if(AnchorIt == Candidates->second.end())
            continue;

        auto Intervals = Module.findByteIntervalsOn(Address);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || Address + 4 > *ByteInterval.getAddress() + ByteInterval.getSize())
            continue;
        const uint64_t Offset = static_cast<uint64_t>(Address - *ByteInterval.getAddress());
        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
            Offset, static_cast<int64_t>(static_cast<uint64_t>(Target)
                                         - AnchorIt->NamedAddress),
            AnchorIt->Symbol, gtirb::SymAttributeSet{});
        if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] = 4;
        Existing.insert(static_cast<uint64_t>(Address));
        ++Recovered;
    }
    if(Recovered != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " analyzer-confirmed trailing BSS operands\n";
}

// Recover a direct-call continuation only after ddisasm independently kept the
// E8 call as final code.  IDA supplies the next instruction address, but the
// remaining proof is local to the input image: linear x86 decoding must cross
// a surviving code-block start in the middle of an instruction and then reach
// a direct branch to an existing exact code target.  This identifies a real
// decoder resynchronization error without trusting an IDA-only linear sweep.
void recoverIdaCallFallthroughResynchronizations(gtirb::Context &Context,
                                                 gtirb::Module &Module,
                                                 souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return;
    souffle::Relation *Candidates =
        Program.getRelation("analyzer_missing_ida_call_fallthrough");
    if(!Candidates)
        return;

    csh Handle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Handle) != CS_ERR_OK)
        return;
    cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);
    ModuleByteReader Reader(Module);

    struct Decoded
    {
        uint64_t Address;
        uint64_t Size;
        uint64_t OperandAddress;
        uint64_t OperandSize;
        uint64_t Target;
        bool DirectBranch;
    };

    size_t Recovered = 0;
    for(auto &Tuple : *Candidates)
    {
        gtirb::Addr CallAddress, BeginAddress;
        Tuple >> CallAddress >> BeginAddress;
        const uint64_t Call = static_cast<uint64_t>(CallAddress);
        const uint64_t Begin = static_cast<uint64_t>(BeginAddress);
        if(Begin != Call + 5)
            continue;

        auto Intervals = Module.findByteIntervalsOn(BeginAddress);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress())
            continue;

        std::vector<Decoded> Instructions;
        std::set<uint64_t> InstructionStarts;
        uint64_t Cursor = Begin;
        uint64_t End = Begin;
        uint64_t BranchTarget = 0;
        bool CrossedMisalignedCodeStart = false;
        bool Complete = false;
        for(size_t Count = 0; Count != 24 && Cursor - Begin < 64; ++Count)
        {
            std::array<uint8_t, 15> Bytes{};
            size_t Available = 0;
            for(; Available != Bytes.size(); ++Available)
            {
                auto Byte = Reader.read(Cursor + Available, 1);
                if(!Byte)
                    break;
                Bytes[Available] = static_cast<uint8_t>(*Byte);
            }
            if(Available == 0)
                break;
            cs_insn *DecodedInstruction = nullptr;
            const size_t DecodedCount =
                cs_disasm(Handle, Bytes.data(), Available, Cursor, 1,
                          &DecodedInstruction);
            if(DecodedCount != 1 || !DecodedInstruction
               || DecodedInstruction->address != Cursor
               || DecodedInstruction->size == 0 || !DecodedInstruction->detail)
            {
                if(DecodedInstruction)
                    cs_free(DecodedInstruction, DecodedCount);
                break;
            }

            const uint64_t Next = Cursor + DecodedInstruction->size;
            for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
            {
                if(!Block.getAddress())
                    continue;
                const uint64_t BlockBegin =
                    static_cast<uint64_t>(*Block.getAddress());
                if(Cursor < BlockBegin && BlockBegin < Next)
                    CrossedMisalignedCodeStart = true;
            }

            const bool IsJump =
                cs_insn_group(Handle, DecodedInstruction, CS_GRP_JUMP);
            const cs_x86 &X86 = DecodedInstruction->detail->x86;
            bool DirectBranch = false;
            uint64_t Target = 0;
            if(IsJump && X86.op_count != 0
               && X86.operands[0].type == X86_OP_IMM
               && X86.encoding.imm_size != 0)
            {
                Target = static_cast<uint64_t>(X86.operands[0].imm);
                for(gtirb::CodeBlock &TargetBlock :
                    Module.findCodeBlocksAt(gtirb::Addr(Target)))
                {
                    if(TargetBlock.getAddress()
                       && static_cast<uint64_t>(*TargetBlock.getAddress()) == Target)
                    {
                        DirectBranch = true;
                        break;
                    }
                }
            }
            InstructionStarts.insert(Cursor);
            Instructions.push_back(
                {Cursor, DecodedInstruction->size,
                 Cursor + X86.encoding.imm_offset, X86.encoding.imm_size,
                 Target, DirectBranch});
            cs_free(DecodedInstruction, DecodedCount);
            Cursor = Next;
            if(CrossedMisalignedCodeStart && DirectBranch)
            {
                End = Cursor;
                BranchTarget = Target;
                Complete = true;
                break;
            }
        }
        if(!Complete || Instructions.size() < 2 || End <= Begin)
            continue;

        std::vector<gtirb::CodeBlock *> CodeToRemove;
        std::vector<gtirb::DataBlock *> DataToRemove;
        std::vector<std::pair<uint64_t, uint64_t>> Coverage;
        bool Valid = true;
        for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
        {
            if(!Block.getAddress())
                continue;
            const uint64_t BlockBegin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            if(BlockBegin < End && Begin < BlockEnd)
            {
                if(BlockBegin < Begin || InstructionStarts.count(BlockBegin) != 0)
                {
                    Valid = false;
                    break;
                }
                CodeToRemove.push_back(&Block);
                Coverage.emplace_back(std::max(Begin, BlockBegin),
                                      std::min(End, BlockEnd));
            }
        }
        if(!Valid || CodeToRemove.empty())
            continue;
        for(gtirb::DataBlock &Block : ByteInterval.data_blocks())
        {
            if(!Block.getAddress())
                continue;
            const uint64_t BlockBegin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            if(BlockBegin < End && Begin < BlockEnd)
            {
                DataToRemove.push_back(&Block);
                Coverage.emplace_back(std::max(Begin, BlockBegin),
                                      std::min(End, BlockEnd));
            }
        }
        std::sort(Coverage.begin(), Coverage.end());
        uint64_t CoveredThrough = Begin;
        for(const auto &[CoveredBegin, CoveredEnd] : Coverage)
        {
            if(CoveredBegin > CoveredThrough)
            {
                Valid = false;
                break;
            }
            CoveredThrough = std::max(CoveredThrough, CoveredEnd);
        }
        if(!Valid || CoveredThrough != End)
            continue;

        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        struct Fragment
        {
            uint64_t Begin;
            uint64_t Size;
            bool Code;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<Fragment> Fragments;
        auto SaveFragments = [&](auto *Block, bool IsCode) {
            const uint64_t BlockBegin = static_cast<uint64_t>(*Block->getAddress());
            const uint64_t BlockEnd = BlockBegin + Block->getSize();
            auto Save = [&](uint64_t FragmentBegin, uint64_t FragmentEnd) {
                if(FragmentBegin >= FragmentEnd)
                    return;
                Fragment Item{FragmentBegin, FragmentEnd - FragmentBegin, IsCode,
                              std::nullopt, std::nullopt};
                if(!IsCode && Encodings)
                {
                    if(auto It = Encodings->find(Block->getUUID());
                       It != Encodings->end())
                        Item.Encoding = It->second;
                }
                if(Alignments && FragmentBegin == BlockBegin)
                {
                    if(auto It = Alignments->find(Block->getUUID());
                       It != Alignments->end())
                        Item.Alignment = It->second;
                }
                Fragments.push_back(std::move(Item));
            };
            Save(BlockBegin, std::min(Begin, BlockEnd));
            Save(std::max(End, BlockBegin), BlockEnd);
        };
        for(gtirb::CodeBlock *Block : CodeToRemove)
            SaveFragments(Block, true);
        for(gtirb::DataBlock *Block : DataToRemove)
            SaveFragments(Block, false);

        for(gtirb::CodeBlock *Block : CodeToRemove)
        {
            if(Alignments)
                Alignments->erase(Block->getUUID());
            ByteInterval.removeBlock(Block);
        }
        for(gtirb::DataBlock *Block : DataToRemove)
        {
            if(Encodings)
                Encodings->erase(Block->getUUID());
            if(Alignments)
                Alignments->erase(Block->getUUID());
            ByteInterval.removeBlock(Block);
        }
        for(const Fragment &Item : Fragments)
        {
            const uint64_t Offset =
                Item.Begin - static_cast<uint64_t>(*ByteInterval.getAddress());
            if(Item.Code)
            {
                auto *Block = ByteInterval.addBlock<gtirb::CodeBlock>(
                    Context, Offset, Item.Size, gtirb::DecodeMode::Default);
                if(Item.Alignment && Alignments)
                    (*Alignments)[Block->getUUID()] = *Item.Alignment;
            }
            else
            {
                auto *Block = ByteInterval.addBlock<gtirb::DataBlock>(
                    Context, Offset, Item.Size);
                if(Item.Encoding && Encodings)
                    (*Encodings)[Block->getUUID()] = *Item.Encoding;
                if(Item.Alignment && Alignments)
                    (*Alignments)[Block->getUUID()] = *Item.Alignment;
            }
        }
        for(const Decoded &Instruction : Instructions)
        {
            ByteInterval.addBlock<gtirb::CodeBlock>(
                Context,
                Instruction.Address
                    - static_cast<uint64_t>(*ByteInterval.getAddress()),
                Instruction.Size, gtirb::DecodeMode::Default);
        }

        const Decoded &Branch = Instructions.back();
        std::ostringstream Name;
        Name << ".L_" << std::hex << BranchTarget;
        gtirb::Symbol *TargetSymbol =
            findSymbol(Module, gtirb::Addr(BranchTarget), Name.str());
        if(!TargetSymbol)
            TargetSymbol = Module.addSymbol(Context, gtirb::Addr(BranchTarget), Name.str());
        const uint64_t ExpressionOffset =
            Branch.OperandAddress
            - static_cast<uint64_t>(*ByteInterval.getAddress());
        if(!ByteInterval.getSymbolicExpression(ExpressionOffset))
        {
            ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
                ExpressionOffset, 0, TargetSymbol, gtirb::SymAttributeSet{});
            if(auto *Sizes =
                   Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
                (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), ExpressionOffset)] =
                    Branch.OperandSize;
        }
        ++Recovered;
    }
    cs_close(&Handle);
    if(Recovered != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " IDA call-fallthrough resynchronizations\n";
}

// Retype complete procedure-local instruction runs which end in a raw E8 call
// to another explicit IDA procedure.  This must run before symbols are
// connected to blocks; replacing a block afterwards would leave address labels
// attached according to the obsolete data layout.
void recoverIdaRel32TerminatedCodeBlocks(gtirb::Context &Context,
                                         gtirb::Module &Module,
                                         souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return;

    std::set<uint64_t> IdaProcedureEntries;
    // Read the analyzer input directly rather than relying on the trivial
    // Souffle candidate projection to remain materialized this late.
    for(auto &Tuple : *Program.getRelation("analyzer_ida_procedure_candidate"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        IdaProcedureEntries.insert(static_cast<uint64_t>(Address));
    }

    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0
           && Begin <= std::numeric_limits<uint64_t>::max() - Size)
        {
            auto [It, Inserted] = AnalyzerInstructions.emplace(Begin, Size);
            if(!Inserted && It->second != Size)
                It->second = 0;
        }
    }

    ModuleByteReader Reader(Module);
    size_t RetypedRel32CodeBlocks = 0;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_rel32_code_run_final"))
    {
        gtirb::Addr RunBeginAddress, RunEndAddress, InstructionAddress;
        Tuple >> RunBeginAddress >> RunEndAddress >> InstructionAddress;
        const uint64_t RunBegin = static_cast<uint64_t>(RunBeginAddress);
        const uint64_t RunEnd = static_cast<uint64_t>(RunEndAddress);
        const uint64_t Instruction = static_cast<uint64_t>(InstructionAddress);
        if(RunBegin == 0 || RunEnd != Instruction + 5)
            continue;
        const auto Encoded = Reader.read(Instruction, 5);
        if(!Encoded || static_cast<uint8_t>(*Encoded & 0xff) != 0xe8)
            continue;
        const int32_t Displacement = static_cast<int32_t>(
            static_cast<uint32_t>((*Encoded >> 8) & 0xffffffff));
        const int64_t DecodedTarget = static_cast<int64_t>(Instruction) + 5 + Displacement;
        if(DecodedTarget < 0
           || IdaProcedureEntries.count(static_cast<uint64_t>(DecodedTarget)) == 0)
            continue;
        // Preserve the original exact-CodeBlock proof. Some valid Delphi
        // procedure entries are absent from the Ghidra instruction export, so
        // replacing that proof with analyzer consensus drops already recovered
        // code. Only the new interior-target case needs the stronger two-source
        // check below.
        bool ConfirmedCodeTarget = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(DecodedTarget)))
        {
            if(Block.getAddress() && Block.getSize() != 0
               && static_cast<uint64_t>(*Block.getAddress())
                      == static_cast<uint64_t>(DecodedTarget))
            {
                ConfirmedCodeTarget = true;
                break;
            }
        }
        // Requiring a separate final CodeBlock at the target loses a real
        // procedure whenever recursive descent selected a coarse block which
        // begins in alignment bytes and crosses the procedure entry. The IDA
        // listing alone is not enough to relax that requirement: require
        // Ghidra to independently start an instruction at the decoded target,
        // and require that complete instruction to remain inside an existing
        // positive CodeBlock. This changes only the source run; the target's
        // existing partition is preserved and the late rel32 materializer can
        // address its containing anchor with an exact addend.
        if(!ConfirmedCodeTarget)
        {
            const auto TargetInstruction = AnalyzerInstructions.find(
                static_cast<uint64_t>(DecodedTarget));
            if(TargetInstruction == AnalyzerInstructions.end()
               || TargetInstruction->second == 0)
                continue;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(DecodedTarget)))
            {
                if(!Block.getAddress() || Block.getSize() == 0)
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                const uint64_t Target = static_cast<uint64_t>(DecodedTarget);
                if(Begin <= Target && Target - Begin <= Block.getSize()
                   && TargetInstruction->second
                          <= Block.getSize() - (Target - Begin))
                {
                    ConfirmedCodeTarget = true;
                    break;
                }
            }
        }
        if(!ConfirmedCodeTarget)
            continue;

        gtirb::DataBlock *Data = nullptr;
        for(gtirb::DataBlock &Block : Module.findDataBlocksOn(InstructionAddress))
        {
            if(!Block.getAddress())
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(RunBegin <= Begin && End == RunEnd && Begin <= Instruction)
            {
                Data = &Block;
                break;
            }
        }
        if(!Data)
            continue;
        gtirb::ByteInterval *ByteInterval = Data->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress())
            continue;
        const uint64_t Offset = *Data->getAddress() - *ByteInterval->getAddress();
        const uint64_t Size = Data->getSize();
        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        std::optional<uint64_t> Alignment;
        if(Encodings)
            Encodings->erase(Data->getUUID());
        if(Alignments)
        {
            if(auto It = Alignments->find(Data->getUUID()); It != Alignments->end())
            {
                Alignment = It->second;
                Alignments->erase(It);
            }
        }
        ByteInterval->removeBlock(Data);
        gtirb::CodeBlock *Code = ByteInterval->addBlock<gtirb::CodeBlock>(
            Context, Offset, Size, gtirb::DecodeMode::Default);
        if(Alignment && Alignments)
            (*Alignments)[Code->getUUID()] = *Alignment;
        ++RetypedRel32CodeBlocks;
    }
    if(RetypedRel32CodeBlocks != 0)
        std::cerr << "INFO: Retyped " << RetypedRel32CodeBlocks
                  << " IDA rel32-terminated procedure blocks as code\n";
}

// IDA deliberately collapses some library routines instead of emitting their
// individual instructions. Recover a collapsed IA32 routine only when the raw
// bytes form a complete, self-contained control-flow proof: Capstone must
// consume the exact span through one final RET, every direct call must land on
// an independently supplied analyzer function entry, and all conditional
// branches must stay on decoded instruction boundaries inside the span. The
// several-call/several-branch requirement keeps this structural rather than a
// byte signature or address-specific hint.
void recoverValidatedIdaCollapsedFunctions(gtirb::Context &Context, gtirb::Module &Module,
                                           souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return;

    souffle::Relation *Collapsed =
        Program.getRelation("analyzer_ida_collapsed_function_final");
    souffle::Relation *FunctionEntriesRelation =
        Program.getRelation("analyzer_function_entry_final");
    if(!Collapsed || !FunctionEntriesRelation)
        return;

    std::set<uint64_t> AnalyzerFunctionEntries;
    for(auto &Tuple : *FunctionEntriesRelation)
    {
        gtirb::Addr Address;
        Tuple >> Address;
        AnalyzerFunctionEntries.insert(static_cast<uint64_t>(Address));
    }

    std::set<uint64_t> AddressTakenCode;
    if(souffle::Relation *DataXrefs =
           Program.getRelation("analyzer_data_xref"))
    {
        for(auto &Tuple : *DataXrefs)
        {
            gtirb::Addr Source, Target;
            Tuple >> Source >> Target;
            AddressTakenCode.insert(static_cast<uint64_t>(Target));
        }
    }
    if(souffle::Relation *DataObjects =
           Program.getRelation("analyzer_data_object_address"))
    {
        for(auto &Tuple : *DataObjects)
        {
            gtirb::Addr Target;
            Tuple >> Target;
            AddressTakenCode.insert(static_cast<uint64_t>(Target));
        }
    }

    // A collapsed routine can be passed as a callback even when neither
    // analyzer exports a conventional function/xref fact for its entry.  The
    // existing symbolic expression is still native evidence: it was derived
    // from the input image before this pass and its effective address is
    // independent of symbol spelling or project identity.
    for(const gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        for(auto Expression : ByteInterval.symbolic_expressions())
        {
            const auto *Value = std::get_if<gtirb::SymAddrConst>(
                &Expression.getSymbolicExpression());
            if(!Value || !Value->Sym || !Value->Sym->getAddress())
                continue;
            const uint64_t Base =
                static_cast<uint64_t>(*Value->Sym->getAddress());
            uint64_t Target = 0;
            if(Value->Offset >= 0)
            {
                const uint64_t Delta = static_cast<uint64_t>(Value->Offset);
                if(Base > std::numeric_limits<uint64_t>::max() - Delta)
                    continue;
                Target = Base + Delta;
            }
            else
            {
                const uint64_t Delta =
                    static_cast<uint64_t>(-(Value->Offset + 1)) + 1;
                if(Base < Delta)
                    continue;
                Target = Base - Delta;
            }
            AddressTakenCode.insert(Target);
        }
    }

    std::set<std::pair<uint64_t, uint64_t>> PointerRecordOverlaps;
    if(souffle::Relation *PointerRecords =
           Program.getRelation("analyzer_ida_pointer_record_overlap_final"))
    {
        for(auto &Tuple : *PointerRecords)
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            PointerRecordOverlaps.emplace(static_cast<uint64_t>(Address), Size);
        }
    }

    csh Handle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Handle) != CS_ERR_OK)
        return;
    cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);

    struct Decoded
    {
        uint64_t Address;
        uint64_t Size;
        uint64_t OperandAddress;
        uint64_t OperandSize;
        std::optional<uint64_t> Target;
        bool Call;
        bool ConditionalBranch;
        bool UnconditionalBranch;
        bool Return;
    };

    ModuleByteReader Reader(Module);
    size_t Recovered = 0;
    for(auto &Tuple : *Collapsed)
    {
        gtirb::Addr CollapsedAddress;
        uint64_t SpanSize;
        Tuple >> CollapsedAddress >> SpanSize;
        const uint64_t Begin = static_cast<uint64_t>(CollapsedAddress);
        if(SpanSize == 0 || SpanSize > 4096
           || PointerRecordOverlaps.count({Begin, SpanSize}) != 0)
            continue;
        const uint64_t End = Begin + SpanSize;
        if(End < Begin || !Reader.mapped(Begin, SpanSize))
            continue;

        std::vector<uint8_t> Bytes;
        Bytes.reserve(SpanSize);
        bool Readable = true;
        for(uint64_t Offset = 0; Offset < SpanSize; ++Offset)
        {
            const auto Byte = Reader.read(Begin + Offset, 1);
            if(!Byte)
            {
                Readable = false;
                break;
            }
            Bytes.push_back(static_cast<uint8_t>(*Byte));
        }
        if(!Readable)
            continue;

        cs_insn *Instructions = nullptr;
        const size_t InstructionCount =
            cs_disasm(Handle, Bytes.data(), Bytes.size(), Begin, 0, &Instructions);
        if(InstructionCount == 0)
            continue;

        std::vector<Decoded> DecodedInstructions;
        std::set<uint64_t> InstructionStarts;
        std::set<uint64_t> BranchTargets;
        std::set<uint64_t> ExternalBranchTargets;
        std::set<uint64_t> CutPoints{Begin, End};
        size_t DirectCalls = 0;
        size_t ConditionalBranches = 0;
        size_t UnconditionalBranches = 0;
        size_t InternalUnconditionalBranches = 0;
        size_t ExternalUnconditionalBranches = 0;
        size_t Returns = 0;
        bool BackwardBranch = false;
        bool Valid = Instructions[0].address == Begin;
        uint64_t Cursor = Begin;
        for(size_t Index = 0; Valid && Index < InstructionCount; ++Index)
        {
            const cs_insn &Instruction = Instructions[Index];
            if(Instruction.address != Cursor || Instruction.size == 0
               || !Instruction.detail)
            {
                Valid = false;
                break;
            }
            Cursor += Instruction.size;
            InstructionStarts.insert(Instruction.address);

            const bool IsCall = cs_insn_group(Handle, &Instruction, CS_GRP_CALL);
            const bool IsJump = cs_insn_group(Handle, &Instruction, CS_GRP_JUMP);
            const bool IsReturn = cs_insn_group(Handle, &Instruction, CS_GRP_RET);
            const cs_x86 &X86 = Instruction.detail->x86;
            std::optional<uint64_t> Target;
            if(IsCall || IsJump)
            {
                if(X86.op_count == 0 || X86.operands[0].type != X86_OP_IMM
                   || X86.encoding.imm_size == 0)
                {
                    Valid = false;
                    break;
                }
                Target = static_cast<uint64_t>(X86.operands[0].imm);
            }

            const bool IsConditionalBranch = IsJump && Instruction.id != X86_INS_JMP;
            const bool IsUnconditionalBranch = IsJump && !IsConditionalBranch;
            if(IsCall)
            {
                if(!Target || AnalyzerFunctionEntries.count(*Target) == 0)
                {
                    Valid = false;
                    break;
                }
                ++DirectCalls;
            }
            if(IsConditionalBranch)
            {
                if(!Target || *Target < Begin || *Target >= End)
                {
                    Valid = false;
                    break;
                }
                BranchTargets.insert(*Target);
                CutPoints.insert(*Target);
                CutPoints.insert(Cursor);
                BackwardBranch = BackwardBranch || *Target < Instruction.address;
                ++ConditionalBranches;
            }
            if(IsUnconditionalBranch)
            {
                if(!Target)
                {
                    Valid = false;
                    break;
                }
                CutPoints.insert(Cursor);
                ++UnconditionalBranches;
                if(Begin <= *Target && *Target < End)
                {
                    BranchTargets.insert(*Target);
                    CutPoints.insert(*Target);
                    ++InternalUnconditionalBranches;
                }
                else
                {
                    bool ExactCodeTarget = false;
                    for(const gtirb::CodeBlock &Block :
                        Module.findCodeBlocksAt(gtirb::Addr(*Target)))
                    {
                        if(Block.getAddress() && Block.getSize() != 0
                           && static_cast<uint64_t>(*Block.getAddress()) == *Target)
                        {
                            ExactCodeTarget = true;
                            break;
                        }
                    }
                    if(!ExactCodeTarget)
                    {
                        Valid = false;
                        break;
                    }
                    ExternalBranchTargets.insert(*Target);
                    ++ExternalUnconditionalBranches;
                }
            }
            if(IsReturn)
            {
                ++Returns;
                CutPoints.insert(Cursor);
            }

            DecodedInstructions.push_back(
                {Instruction.address, Instruction.size,
                 Instruction.address + X86.encoding.imm_offset, X86.encoding.imm_size, Target,
                 IsCall, IsConditionalBranch, IsUnconditionalBranch, IsReturn});
        }
        const bool SimpleAddressTakenReturn =
            Valid && Cursor == End && Returns == 1
            && DecodedInstructions.size() == 1
            && DecodedInstructions.back().Return
            && DirectCalls == 0 && ConditionalBranches == 0
            && (SpanSize == 1 || SpanSize == 3)
            && AddressTakenCode.count(Begin) != 0;
        // IDA commonly collapses a one-instruction nullsub together with the
        // following INT3 alignment.  Recover only the architectural RET, not
        // the complete collapsed display span.  The address-taken reference
        // proves that the RET is callable; a homogeneous CC suffix proves
        // that the remaining bytes are padding rather than hidden code.
        bool SimpleAddressTakenReturnPrefix =
            Valid && Cursor == End && Returns == 1
            && !DecodedInstructions.empty()
            && DecodedInstructions.front().Address == Begin
            && DecodedInstructions.front().Return
            && DirectCalls == 0 && ConditionalBranches == 0
            && (DecodedInstructions.front().Size == 1
                || DecodedInstructions.front().Size == 3)
            && DecodedInstructions.front().Size < SpanSize
            && AddressTakenCode.count(Begin) != 0;
        if(SimpleAddressTakenReturnPrefix)
        {
            SimpleAddressTakenReturnPrefix = std::all_of(
                Bytes.begin() + DecodedInstructions.front().Size, Bytes.end(),
                [](uint8_t Byte) { return Byte == 0xcc; });
        }
        std::set<uint64_t> AddressTakenTargets;
        for(auto It = AddressTakenCode.lower_bound(Begin);
            It != AddressTakenCode.end() && *It < End; ++It)
        {
            if(InstructionStarts.count(*It) != 0)
            {
                AddressTakenTargets.insert(*It);
                CutPoints.insert(*It);
            }
        }
        const bool StandardFramePrologue =
            Bytes.size() >= 3 && Bytes[0] == 0x55 && Bytes[1] == 0x8b
            && Bytes[2] == 0xec;
        // Delphi's classic Win32 compiler emits an address-taken callback
        // with an inline FS-based exception frame as one collapsed listing
        // item.  Its main path, exception landing pad, cleanup loop and final
        // epilogue are separated by direct JMPs and two RETs rather than by
        // conditional branches.  All calls and the external exception jump
        // have already been independently validated above.
        const bool AddressTakenDelphiSeh =
            Valid && Cursor == End && StandardFramePrologue
            && AddressTakenTargets.count(Begin) != 0
            && !DecodedInstructions.empty()
            && DecodedInstructions.back().Return && Returns >= 2
            && DirectCalls >= 4 && UnconditionalBranches >= 2
            && InternalUnconditionalBranches >= 1
            && ExternalUnconditionalBranches >= 1;
        Valid = SimpleAddressTakenReturn
                || SimpleAddressTakenReturnPrefix
                || AddressTakenDelphiSeh
                || (Valid && Cursor == End && Returns == 1
                    && !DecodedInstructions.empty()
                    && DecodedInstructions.back().Return
                    && DirectCalls >= 4 && ConditionalBranches >= 2
                    && BackwardBranch && UnconditionalBranches == 0);
        for(uint64_t Target : BranchTargets)
            Valid = Valid && InstructionStarts.count(Target) != 0;
        if(!Valid)
        {
            cs_free(Instructions, InstructionCount);
            continue;
        }

        const uint64_t RecoveryEnd =
            SimpleAddressTakenReturnPrefix
                ? Begin + DecodedInstructions.front().Size
                : End;
        if(RecoveryEnd != End)
        {
            CutPoints.erase(End);
            CutPoints.insert(RecoveryEnd);
        }

        auto Intervals = Module.findByteIntervalsOn(CollapsedAddress);
        if(Intervals.empty())
        {
            cs_free(Instructions, InstructionCount);
            continue;
        }
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || RecoveryEnd
                  > static_cast<uint64_t>(*ByteInterval.getAddress())
                        + ByteInterval.getSize())
        {
            cs_free(Instructions, InstructionCount);
            continue;
        }

        bool HasCodeOverlap = false;
        for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
        {
            if(!Block.getAddress())
                continue;
            const uint64_t BlockBegin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            HasCodeOverlap = HasCodeOverlap
                             || (BlockBegin < RecoveryEnd
                                 && Begin < BlockEnd);
        }
        if(HasCodeOverlap)
        {
            cs_free(Instructions, InstructionCount);
            continue;
        }

        std::vector<gtirb::DataBlock *> DataToRemove;
        std::vector<std::pair<uint64_t, uint64_t>> Coverage;
        for(gtirb::DataBlock &Block : ByteInterval.data_blocks())
        {
            if(!Block.getAddress())
                continue;
            const uint64_t BlockBegin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            if(BlockBegin < RecoveryEnd && Begin < BlockEnd)
            {
                DataToRemove.push_back(&Block);
                Coverage.emplace_back(std::max(BlockBegin, Begin),
                                      std::min(BlockEnd, RecoveryEnd));
            }
        }
        std::sort(Coverage.begin(), Coverage.end());
        uint64_t CoveredThrough = Begin;
        for(const auto &[CoveredBegin, CoveredEnd] : Coverage)
        {
            if(CoveredBegin > CoveredThrough)
            {
                Valid = false;
                break;
            }
            CoveredThrough = std::max(CoveredThrough, CoveredEnd);
        }
        if(!Valid || CoveredThrough != RecoveryEnd)
        {
            cs_free(Instructions, InstructionCount);
            continue;
        }

        auto HexName = [](const char *Prefix, uint64_t Address) {
            std::ostringstream Name;
            Name << Prefix << std::hex << Address;
            return Name.str();
        };
        const std::string EntryLocalName = HexName(".L_", Begin);
        const std::string FunctionName = HexName("FUN_", Begin);
        gtirb::Symbol *EntryLocal = findSymbol(Module, CollapsedAddress, EntryLocalName);
        gtirb::Symbol *FunctionSymbol = findSymbol(Module, CollapsedAddress, FunctionName);

        const auto FindExactCodeSymbol = [&](uint64_t Target,
                                             const std::string &PreferredName)
            -> gtirb::Symbol * {
            if(gtirb::Symbol *Preferred =
                   findSymbol(Module, gtirb::Addr(Target), PreferredName))
                return Preferred;
            for(gtirb::Symbol &Symbol : Module.symbols())
            {
                if(Symbol.getAtEnd() || !Symbol.getAddress()
                   || static_cast<uint64_t>(*Symbol.getAddress()) != Target
                   || !Symbol.getReferent<gtirb::CodeBlock>())
                    continue;
                return &Symbol;
            }
            return nullptr;
        };

        std::map<uint64_t, gtirb::Symbol *> CallSymbols;
        for(const Decoded &Instruction : DecodedInstructions)
        {
            if(!Instruction.Call)
                continue;
            gtirb::Symbol *Symbol =
                findSymbol(Module, gtirb::Addr(*Instruction.Target),
                           HexName("FUN_", *Instruction.Target));
            if(!Symbol)
                Symbol = FindExactCodeSymbol(
                    *Instruction.Target, HexName("FUN_", *Instruction.Target));
            if(!Symbol)
            {
                Valid = false;
                break;
            }
            CallSymbols.emplace(*Instruction.Target, Symbol);
        }

        std::map<uint64_t, gtirb::Symbol *> ExternalBranchSymbols;
        for(uint64_t Target : ExternalBranchTargets)
        {
            ExternalBranchSymbols.emplace(
                Target,
                FindExactCodeSymbol(Target, HexName(".L_", Target)));
        }

        std::set<gtirb::UUID> RemovedBlockUuids;
        for(gtirb::DataBlock *Block : DataToRemove)
            RemovedBlockUuids.insert(Block->getUUID());
        struct ReboundSymbol
        {
            gtirb::Symbol *Symbol;
            uint64_t Address;
        };
        std::vector<ReboundSymbol> ReboundSymbols;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            auto *Referent = Symbol.getReferent<gtirb::DataBlock>();
            if(!Referent || RemovedBlockUuids.count(Referent->getUUID()) == 0)
                continue;
            if(Symbol.getAtEnd() || !Symbol.getAddress())
            {
                Valid = false;
                break;
            }
            const uint64_t Address =
                static_cast<uint64_t>(*Symbol.getAddress());
            if(Address < Begin || RecoveryEnd <= Address
               || InstructionStarts.count(Address) == 0)
            {
                Valid = false;
                break;
            }
            CutPoints.insert(Address);
            ReboundSymbols.push_back({&Symbol, Address});
        }
        if(!Valid)
        {
            cs_free(Instructions, InstructionCount);
            continue;
        }

        struct DataFragment
        {
            uint64_t Begin;
            uint64_t Size;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<DataFragment> Fragments;
        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        for(gtirb::DataBlock *Block : DataToRemove)
        {
            const uint64_t BlockBegin = static_cast<uint64_t>(*Block->getAddress());
            const uint64_t BlockEnd = BlockBegin + Block->getSize();
            auto AddFragment = [&](uint64_t FragmentBegin, uint64_t FragmentEnd) {
                if(FragmentBegin >= FragmentEnd)
                    return;
                DataFragment Fragment{FragmentBegin, FragmentEnd - FragmentBegin,
                                      std::nullopt, std::nullopt};
                if(Encodings)
                {
                    if(auto It = Encodings->find(Block->getUUID()); It != Encodings->end())
                        Fragment.Encoding = It->second;
                }
                if(Alignments && FragmentBegin == BlockBegin)
                {
                    if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
                        Fragment.Alignment = It->second;
                }
                Fragments.push_back(std::move(Fragment));
            };
            AddFragment(BlockBegin, std::min(Begin, BlockEnd));
            AddFragment(std::max(RecoveryEnd, BlockBegin), BlockEnd);
        }

        for(gtirb::DataBlock *Block : DataToRemove)
        {
            if(Encodings)
                Encodings->erase(Block->getUUID());
            if(Alignments)
                Alignments->erase(Block->getUUID());
            ByteInterval.removeBlock(Block);
        }
        for(const DataFragment &Fragment : Fragments)
        {
            gtirb::DataBlock *Block = ByteInterval.addBlock<gtirb::DataBlock>(
                Context, Fragment.Begin - static_cast<uint64_t>(*ByteInterval.getAddress()),
                Fragment.Size);
            if(Fragment.Encoding && Encodings)
                (*Encodings)[Block->getUUID()] = *Fragment.Encoding;
            if(Fragment.Alignment && Alignments)
                (*Alignments)[Block->getUUID()] = *Fragment.Alignment;
        }

        std::map<uint64_t, gtirb::CodeBlock *> Blocks;
        std::vector<uint64_t> OrderedCuts(CutPoints.begin(), CutPoints.end());
        for(size_t Index = 0; Index + 1 < OrderedCuts.size(); ++Index)
        {
            const uint64_t BlockBegin = OrderedCuts[Index];
            const uint64_t BlockEnd = OrderedCuts[Index + 1];
            gtirb::CodeBlock *Block = ByteInterval.addBlock<gtirb::CodeBlock>(
                Context, BlockBegin - static_cast<uint64_t>(*ByteInterval.getAddress()),
                BlockEnd - BlockBegin, gtirb::DecodeMode::Default);
            Blocks.emplace(BlockBegin, Block);
        }

        for(const ReboundSymbol &Item : ReboundSymbols)
        {
            auto It = Blocks.find(Item.Address);
            if(It != Blocks.end())
                Item.Symbol->setReferent(It->second);
        }

        if(!FunctionSymbol)
        {
            if(EntryLocal)
            {
                EntryLocal->setName(FunctionName);
                FunctionSymbol = EntryLocal;
            }
            else
            {
                FunctionSymbol = Module.addSymbol(Context, CollapsedAddress, FunctionName);
            }
        }
        FunctionSymbol->setReferent(Blocks.at(Begin));

        std::map<uint64_t, gtirb::Symbol *> BranchSymbols;
        for(uint64_t Target : BranchTargets)
        {
            const std::string Name = HexName(".L_", Target);
            gtirb::Symbol *Symbol = findSymbol(Module, gtirb::Addr(Target), Name);
            if(!Symbol)
                Symbol = FindExactCodeSymbol(Target, Name);
            if(!Symbol)
                Symbol = Module.addSymbol(Context, gtirb::Addr(Target), Name);
            Symbol->setReferent(Blocks.at(Target));
            BranchSymbols.emplace(Target, Symbol);
        }
        for(auto &[Target, Symbol] : ExternalBranchSymbols)
        {
            if(Symbol)
                continue;
            const std::string Name = HexName(".L_", Target);
            Symbol = FindExactCodeSymbol(Target, Name);
            if(Symbol)
                continue;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksAt(gtirb::Addr(Target)))
            {
                if(!Block.getAddress() || Block.getSize() == 0
                   || static_cast<uint64_t>(*Block.getAddress()) != Target)
                    continue;
                Symbol = Module.addSymbol(Context, gtirb::Addr(Target), Name);
                Symbol->setReferent(&Block);
                break;
            }
        }

        auto *ExpressionSizes =
            Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        std::set<uint64_t> ExistingExpressionOffsets;
        for(auto Expression : ByteInterval.symbolic_expressions())
            ExistingExpressionOffsets.insert(Expression.getOffset());
        for(const Decoded &Instruction : DecodedInstructions)
        {
            if(!Instruction.Call && !Instruction.ConditionalBranch
               && !Instruction.UnconditionalBranch)
                continue;
            const uint64_t Offset = Instruction.OperandAddress
                                    - static_cast<uint64_t>(*ByteInterval.getAddress());
            if(ExistingExpressionOffsets.count(Offset) != 0)
                continue;
            gtirb::Symbol *Symbol = Instruction.Call
                                        ? CallSymbols.at(*Instruction.Target)
                                        : (Begin <= *Instruction.Target
                                               && *Instruction.Target < End
                                               ? BranchSymbols.at(*Instruction.Target)
                                               : ExternalBranchSymbols.at(
                                                     *Instruction.Target));
            if(!Symbol)
                continue;
            ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
                Offset, 0, Symbol, gtirb::SymAttributeSet{});
            if(ExpressionSizes)
                (*ExpressionSizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] =
                    Instruction.OperandSize;
            ExistingExpressionOffsets.insert(Offset);
        }

        if(auto *FunctionEntries = Module.getAuxData<gtirb::schema::FunctionEntries>())
        {
            auto *FunctionBlocks = Module.getAuxData<gtirb::schema::FunctionBlocks>();
            auto *FunctionNames = Module.getAuxData<gtirb::schema::FunctionNames>();
            if(FunctionBlocks && FunctionNames)
            {
                const gtirb::UUID FunctionUuid = boost::uuids::random_generator()();
                (*FunctionEntries)[FunctionUuid].insert(Blocks.at(Begin)->getUUID());
                for(const auto &[BlockAddress, Block] : Blocks)
                    (*FunctionBlocks)[FunctionUuid].insert(Block->getUUID());
                (*FunctionNames)[FunctionUuid] = FunctionSymbol->getUUID();
            }
        }

        auto &Cfg = Module.getIR()->getCFG();
        for(const Decoded &Instruction : DecodedInstructions)
        {
            auto SourceRange = Module.findCodeBlocksOn(gtirb::Addr(Instruction.Address));
            if(SourceRange.empty())
                continue;
            const gtirb::CodeBlock *Source = &SourceRange.front();
            if(Instruction.Call)
            {
                auto TargetRange = Module.findCodeBlocksAt(gtirb::Addr(*Instruction.Target));
                if(!TargetRange.empty())
                {
                    auto Edge = addEdge(Source, &TargetRange.front(), Cfg);
                    Cfg[*Edge] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
                                                gtirb::DirectEdge::IsDirect,
                                                gtirb::EdgeType::Call);
                }
            }
            else if(Instruction.ConditionalBranch)
            {
                auto Edge = addEdge(Source, Blocks.at(*Instruction.Target), Cfg);
                Cfg[*Edge] = std::make_tuple(gtirb::ConditionalEdge::OnTrue,
                                            gtirb::DirectEdge::IsDirect,
                                            gtirb::EdgeType::Branch);
                const uint64_t Fallthrough = Instruction.Address + Instruction.Size;
                if(auto It = Blocks.find(Fallthrough); It != Blocks.end())
                {
                    Edge = addEdge(Source, It->second, Cfg);
                    Cfg[*Edge] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
                                                gtirb::DirectEdge::IsDirect,
                                                gtirb::EdgeType::Fallthrough);
                }
            }
            else if(Instruction.UnconditionalBranch)
            {
                const gtirb::CodeBlock *Target = nullptr;
                if(Begin <= *Instruction.Target && *Instruction.Target < End)
                {
                    Target = Blocks.at(*Instruction.Target);
                }
                else
                {
                    auto TargetRange =
                        Module.findCodeBlocksAt(gtirb::Addr(*Instruction.Target));
                    if(!TargetRange.empty())
                        Target = &TargetRange.front();
                }
                if(Target)
                {
                    auto Edge = addEdge(Source, Target, Cfg);
                    Cfg[*Edge] = std::make_tuple(
                        gtirb::ConditionalEdge::OnFalse,
                        gtirb::DirectEdge::IsDirect,
                        gtirb::EdgeType::Branch);
                }
            }
        }

        // A cut introduced solely by an address-taken instruction label does
        // not terminate execution.  Preserve the straight-line path between
        // adjacent recovered pieces; explicit branches and returns already
        // received their own edges above.
        for(size_t Index = 0; Index + 2 <= OrderedCuts.size(); ++Index)
        {
            if(Index + 1 >= OrderedCuts.size() - 1)
                break;
            const uint64_t BlockBegin = OrderedCuts[Index];
            const uint64_t BlockEnd = OrderedCuts[Index + 1];
            const Decoded *Terminal = nullptr;
            for(const Decoded &Instruction : DecodedInstructions)
            {
                if(Instruction.Address + Instruction.Size == BlockEnd)
                    Terminal = &Instruction;
            }
            if(!Terminal || Terminal->Return || Terminal->ConditionalBranch
               || Terminal->UnconditionalBranch)
                continue;
            auto Edge = addEdge(Blocks.at(BlockBegin), Blocks.at(BlockEnd), Cfg);
            Cfg[*Edge] = std::make_tuple(
                gtirb::ConditionalEdge::OnFalse,
                gtirb::DirectEdge::IsDirect,
                gtirb::EdgeType::Fallthrough);
        }

        ++Recovered;
        cs_free(Instructions, InstructionCount);
    }
    cs_close(&Handle);
    if(Recovered != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " structurally validated IDA-collapsed functions\n";
}

// Preserve analyzer-confirmed redundant x64 segment-prefix widths without
// treating arbitrary 2E/36/3E bytes in code/data overlaps as instructions.
// The Hints loader required a matching textual memory operand; this late pass
// independently requires the complete final CodeBlock and original bytes.
void markAnalyzerX64RedundantSegmentPrefixes(
    gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;
    souffle::Relation *Relation =
        Program.getRelation("analyzer_redundant_segment_prefix_final");
    if(!Relation)
        return;

    auto *Markers =
        Module.getAuxData<gtirb::schema::MasmRedundantPrefixNops>();
    if(!Markers)
    {
        Module.addAuxData<gtirb::schema::MasmRedundantPrefixNops>(
            gtirb::schema::MasmRedundantPrefixNops::Type{});
        Markers =
            Module.getAuxData<gtirb::schema::MasmRedundantPrefixNops>();
    }
    if(!Markers)
        return;

    ModuleByteReader Reader(Module);
    size_t Marked = 0;
    size_t Rejected = 0;
    for(auto &Tuple : *Relation)
    {
        gtirb::Addr InstructionAddress;
        uint64_t InstructionSize = 0;
        uint64_t PrefixCount = 0;
        Tuple >> InstructionAddress >> InstructionSize >> PrefixCount;
        const uint64_t Instruction =
            static_cast<uint64_t>(InstructionAddress);
        if(InstructionSize == 0 || InstructionSize > 15
           || PrefixCount == 0 || PrefixCount >= InstructionSize
           || Instruction
                  > std::numeric_limits<uint64_t>::max() - InstructionSize)
        {
            ++Rejected;
            continue;
        }

        size_t CompleteCodeBlocks = 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(InstructionAddress))
        {
            if(Block.getAddress() && Block.getSize() != 0
               && *Block.getAddress() <= InstructionAddress
               && InstructionAddress + InstructionSize
                      <= *Block.getAddress() + Block.getSize())
                ++CompleteCodeBlocks;
        }
        if(CompleteCodeBlocks != 1)
        {
            ++Rejected;
            continue;
        }

        bool ExactBytes = true;
        for(uint64_t Index = 0; Index < PrefixCount; ++Index)
        {
            const std::optional<uint64_t> Byte =
                Reader.read(Instruction + Index, 1);
            if(!Byte || (*Byte != 0x2e && *Byte != 0x36 && *Byte != 0x3e))
            {
                ExactBytes = false;
                break;
            }
        }
        const std::optional<uint64_t> FirstOpcode =
            Reader.read(Instruction + PrefixCount, 1);
        if(!ExactBytes || !FirstOpcode
           || *FirstOpcode == 0x2e || *FirstOpcode == 0x36
           || *FirstOpcode == 0x3e)
        {
            ++Rejected;
            continue;
        }

        std::vector<gtirb::ByteInterval *> Intervals;
        for(gtirb::ByteInterval &Interval :
            Module.findByteIntervalsOn(InstructionAddress))
        {
            if(!Interval.getAddress())
                continue;
            const uint64_t Base =
                static_cast<uint64_t>(*Interval.getAddress());
            if(Instruction >= Base
               && Instruction - Base <= Interval.getInitializedSize()
               && InstructionSize <= Interval.getInitializedSize()
                                      - (Instruction - Base))
                Intervals.push_back(&Interval);
        }
        if(Intervals.size() != 1)
        {
            ++Rejected;
            continue;
        }
        gtirb::ByteInterval &Interval = *Intervals.front();
        const gtirb::Offset Key(
            Interval.getUUID(),
            Instruction - static_cast<uint64_t>(*Interval.getAddress()));
        auto [It, Inserted] = Markers->emplace(Key, PrefixCount);
        if(!Inserted && It->second != PrefixCount)
            throw std::runtime_error(
                "conflicting redundant segment-prefix marker");
        ++Marked;
    }
    if(Marked != 0 || Rejected != 0)
        std::cerr << "INFO: Analyzer-confirmed redundant x64 segment prefixes: "
                  << "marked " << Marked << ", rejected " << Rejected
                  << "\n";
}

// Restore analyzer-confirmed PE PC-relative operands without changing the
// final code/data partition.  The Hints loader publishes a candidate only
// when one unique DWORD in the exact instruction bytes equals
// target-next_instruction.  Recheck that arithmetic against the original PE,
// require the complete instruction span to survive in one final code or data
// block, and reuse an existing target/containing-block symbol as anchor.
void recoverAnalyzerPePcRelativeOperands(gtirb::Context &Context,
                                          gtirb::Module &Module,
                                          souffle::SouffleProgram &Program,
                                          const std::vector<std::pair<uint64_t, uint64_t>>
                                              &RecoveredStrongFlowRanges,
                                          const std::set<gtirb::UUID> &NativeTargetSymbols,
                                          std::vector<NativePeX64LoopFallthroughCodeInstruction>
                                              &NativeCodeInstructions)
{
    const bool IsX64 = Module.getISA() == gtirb::ISA::X64;
    const bool IsIa32 = Module.getISA() == gtirb::ISA::IA32;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || (!IsX64 && !IsIa32))
        return;

    souffle::Relation *Relation = Program.getRelation("analyzer_pcrel_operand_final");
    if(!Relation)
        return;

    struct Anchor
    {
        uint64_t NamedAddress;
        gtirb::Symbol *Symbol;
    };
    std::map<gtirb::UUID, std::vector<Anchor>> AnchorsByReferent;
    std::map<uint64_t, std::vector<gtirb::Symbol *>> ExactSymbols;
    std::map<uint64_t, gtirb::Symbol *> LocalTargets;
    std::map<uint64_t, gtirb::Symbol *> FunctionTargets;
    std::set<gtirb::UUID> MasmCodeAliasSymbols;
    const auto IsExactBranchKind = [](const std::string &Kind) {
        return Kind == "jne8" || Kind == "jne32" || Kind == "je8"
            || Kind == "je32" || Kind == "jcc8" || Kind == "jcc32"
            || Kind == "jmp8" || Kind == "jmp32";
    };
    const auto IsMasmWidthBranchKind = [](const std::string &Kind) {
        return Kind == "jne8" || Kind == "jne32" || Kind == "je8"
            || Kind == "je32" || Kind == "jmp8" || Kind == "jmp32";
    };
    const auto IsJumpKind = [&](const std::string &Kind) {
        return Kind == "jump" || IsExactBranchKind(Kind);
    };
    const auto IsMasmCodeAnchor = [&](const gtirb::Symbol *Symbol) {
        return Symbol
            && (Symbol->getReferent<gtirb::CodeBlock>() != nullptr
                || MasmCodeAliasSymbols.count(Symbol->getUUID()) != 0);
    };
    const std::regex LocalPattern(R"(^\.L_([0-9a-fA-F]+)$)");
    const std::regex FunctionPattern(R"(^FUN_([0-9a-fA-F]+)$)");
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        const std::optional<gtirb::Addr> Address = Symbol.getAddress();
        if(!Address || Symbol.getAtEnd())
            continue;
        const uint64_t ActualAddress = static_cast<uint64_t>(*Address);
        ExactSymbols[ActualAddress].push_back(&Symbol);

        if(const auto *Block = Symbol.getReferent<gtirb::CodeBlock>())
            AnchorsByReferent[Block->getUUID()].push_back(
                {ActualAddress, &Symbol});
        else if(const auto *Block = Symbol.getReferent<gtirb::DataBlock>())
            AnchorsByReferent[Block->getUUID()].push_back(
                {ActualAddress, &Symbol});

        std::smatch Match;
        const std::string Name = Symbol.getName();
        bool IsLocal = false;
        bool IsFunction = false;
        if(std::regex_match(Name, Match, LocalPattern))
        {
            IsLocal = true;
        }
        else if(std::regex_match(Name, Match, FunctionPattern))
        {
            IsFunction = true;
        }

        if(IsLocal)
            LocalTargets.emplace(ActualAddress, &Symbol);
        if(IsFunction)
            FunctionTargets.emplace(ActualAddress, &Symbol);
    }
    for(auto &[Referent, Anchors] : AnchorsByReferent)
    {
        std::sort(Anchors.begin(), Anchors.end(),
                  [](const Anchor &Left, const Anchor &Right) {
                      if(Left.NamedAddress != Right.NamedAddress)
                          return Left.NamedAddress < Right.NamedAddress;
                      return Left.Symbol->getName() < Right.Symbol->getName();
                  });
    }
    for(auto &[Address, Symbols] : ExactSymbols)
    {
        (void)Address;
        std::sort(Symbols.begin(), Symbols.end(),
                  [](const auto *Left, const auto *Right) {
                      const bool LeftLocal =
                          Left->getName().rfind(".L_", 0) == 0;
                      const bool RightLocal =
                          Right->getName().rfind(".L_", 0) == 0;
                      return std::tie(LeftLocal, Left->getName())
                           < std::tie(RightLocal, Right->getName());
                  });
    }

    std::set<uint64_t> Existing;
    for(const gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        if(!ByteInterval.getAddress())
            continue;
        for(auto Expression : ByteInterval.symbolic_expressions())
            Existing.insert(static_cast<uint64_t>(*ByteInterval.getAddress())
                            + Expression.getOffset());
    }

    auto CompleteSpan = [&](gtirb::Addr Instruction, uint64_t Size) {
        auto Contains = [&](const auto &Blocks) {
            for(const auto &Block : Blocks)
            {
                if(Block.getAddress() && *Block.getAddress() <= Instruction
                   && Instruction + Size <= *Block.getAddress() + Block.getSize())
                    return true;
            }
            return false;
        };
        return Contains(Module.findCodeBlocksOn(Instruction))
            || Contains(Module.findDataBlocksOn(Instruction));
    };

    auto CompleteCodeSpan = [&](gtirb::Addr Instruction, uint64_t Size) {
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(Instruction))
        {
            if(Block.getAddress() && Block.getSize() != 0
               && *Block.getAddress() <= Instruction
               && Instruction + Size <= *Block.getAddress() + Block.getSize())
            {
                return true;
            }
        }
        return false;
    };

    // Several final CodeBlocks may legitimately cover the same analyzer
    // instruction (for example, overlapping function partitions), and an
    // otherwise exact branch target can survive final interval selection as
    // code-as-data.  The relation already proves that Target is an analyzer
    // instruction boundary.  Require one initialized physical ByteInterval,
    // not a particular final CodeBlock topology.
    auto TargetInstructionInterval = [&](uint64_t Target) {
        gtirb::ByteInterval *Result = nullptr;
        for(gtirb::ByteInterval &Interval :
            Module.findByteIntervalsOn(gtirb::Addr(Target)))
        {
            if(!Interval.getAddress())
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
            if(Target < Begin
               || Target - Begin >= Interval.getInitializedSize())
                continue;
            if(Result && Result != &Interval)
                return static_cast<gtirb::ByteInterval *>(nullptr);
            Result = &Interval;
        }
        return Result;
    };

    auto ExpressionResolvesTo = [](const gtirb::SymbolicExpression &Expression,
                                   uint64_t Target) {
        const auto *Value = std::get_if<gtirb::SymAddrConst>(&Expression);
        if(!Value || !Value->Sym || !Value->Sym->getAddress())
            return false;
        const uint64_t Address =
            static_cast<uint64_t>(*Value->Sym->getAddress());
        if(Value->Offset >= 0)
        {
            const uint64_t Delta = static_cast<uint64_t>(Value->Offset);
            return Address <= std::numeric_limits<uint64_t>::max() - Delta
                && Address + Delta == Target;
        }
        const uint64_t Delta =
            static_cast<uint64_t>(-(Value->Offset + 1)) + 1;
        return Address >= Delta && Address - Delta == Target;
    };

    const auto ComputeAnchorAddend = [](const Anchor &TargetAnchor,
                                        uint64_t Target)
        -> std::optional<int64_t> {
        if(!TargetAnchor.Symbol || !TargetAnchor.Symbol->getAddress())
            return std::nullopt;
        const uint64_t Address = static_cast<uint64_t>(
            *TargetAnchor.Symbol->getAddress());
        if(Address != TargetAnchor.NamedAddress)
            return std::nullopt;

        int64_t Addend = 0;
        if(Address <= Target)
        {
            const uint64_t Delta = Target - Address;
            if(Delta > static_cast<uint64_t>(
                           std::numeric_limits<int64_t>::max()))
                return std::nullopt;
            Addend = static_cast<int64_t>(Delta);
        }
        else
        {
            const uint64_t Delta = Address - Target;
            if(Delta > static_cast<uint64_t>(
                           std::numeric_limits<int64_t>::max()))
                return std::nullopt;
            Addend = -static_cast<int64_t>(Delta);
        }
        return Addend;
    };

    auto ResolveTarget = [&](uint64_t Target, const std::string &Kind)
        -> std::optional<Anchor> {
        const bool JumpKind = IsJumpKind(Kind);
        const bool RequireCodeAnchor = IsExactBranchKind(Kind);
        if(Kind == "call")
        {
            if(auto It = FunctionTargets.find(Target); It != FunctionTargets.end())
                return Anchor{Target, It->second};
        }
        else if(JumpKind)
        {
            if(auto It = LocalTargets.find(Target); It != LocalTargets.end()
               && (!RequireCodeAnchor || IsMasmCodeAnchor(It->second)))
                return Anchor{Target, It->second};
        }
        if(auto It = ExactSymbols.find(Target); It != ExactSymbols.end()
           && !It->second.empty())
        {
            for(gtirb::Symbol *Symbol : It->second)
            {
                if(RequireCodeAnchor && !IsMasmCodeAnchor(Symbol))
                    continue;
                if(!JumpKind
                   && Symbol->getName().rfind(".L_", 0) == 0)
                    continue;
                return Anchor{Target, Symbol};
            }
        }

        std::optional<Anchor> Best;
        auto InspectBlocks = [&](const auto &Blocks) {
            for(const auto &Block : Blocks)
            {
                auto It = AnchorsByReferent.find(Block.getUUID());
                if(It == AnchorsByReferent.end())
                    continue;
                for(const Anchor &Candidate : It->second)
                {
                    if(RequireCodeAnchor
                       && !IsMasmCodeAnchor(Candidate.Symbol))
                        continue;
                    if(!JumpKind
                       && Candidate.Symbol->getName().rfind(".L_", 0) == 0)
                        continue;
                    if(Candidate.NamedAddress <= Target
                       && (!Best || Candidate.NamedAddress > Best->NamedAddress))
                        Best = Candidate;
                }
            }
        };
        InspectBlocks(Module.findCodeBlocksOn(gtirb::Addr(Target)));
        if(!RequireCodeAnchor)
            InspectBlocks(Module.findDataBlocksOn(gtirb::Addr(Target)));
        return Best;
    };

    ModuleByteReader Reader(Module);
    csh NativeInstructionHandle = 0;
    const bool CanDecodeNativeInstruction =
        cs_open(CS_ARCH_X86, IsX64 ? CS_MODE_64 : CS_MODE_32,
                &NativeInstructionHandle)
        == CS_ERR_OK;
    if(CanDecodeNativeInstruction)
        cs_option(NativeInstructionHandle, CS_OPT_DETAIL, CS_OPT_ON);
    std::map<std::pair<uint64_t, uint64_t>, bool>
        ExactFinalCodeInstructionCache;
    const auto IsExactFinalCodeInstruction =
        [&](uint64_t Instruction, uint64_t InstructionSize) {
        const std::pair<uint64_t, uint64_t> Key{Instruction,
                                                InstructionSize};
        if(auto It = ExactFinalCodeInstructionCache.find(Key);
           It != ExactFinalCodeInstructionCache.end())
            return It->second;

        bool Proven = false;
        if(CanDecodeNativeInstruction && InstructionSize != 0
           && Instruction
                  <= std::numeric_limits<uint64_t>::max() - InstructionSize)
        {
            const uint64_t End = Instruction + InstructionSize;
            for(const gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Instruction)))
            {
                if(!Block.getAddress() || Block.getSize() == 0
                   || !Block.getByteInterval())
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                if(Begin > Instruction
                   || Block.getSize()
                          > std::numeric_limits<uint64_t>::max() - Begin
                   || End > Begin + Block.getSize())
                    continue;

                // Decode the final CodeBlock's selected instruction stream,
                // not merely the candidate bytes.  An analyzer instruction
                // may otherwise begin inside a retained instruction (for
                // example EB DF at the second byte of E8 EB DF F9 FF).
                const uint64_t Span = End - Begin;
                std::vector<uint8_t> Bytes(Span);
                bool ReadComplete = true;
                for(uint64_t Index = 0; Index < Span; ++Index)
                {
                    const std::optional<uint64_t> Byte =
                        Reader.read(Begin + Index, 1);
                    if(!Byte)
                    {
                        ReadComplete = false;
                        break;
                    }
                    Bytes[Index] = static_cast<uint8_t>(*Byte);
                }
                if(!ReadComplete)
                    continue;

                cs_insn *Decoded = nullptr;
                const size_t Count =
                    cs_disasm(NativeInstructionHandle, Bytes.data(),
                              Bytes.size(), Begin, 0, &Decoded);
                uint64_t Cursor = Begin;
                bool Contiguous = Count != 0;
                for(size_t Index = 0; Contiguous && Index < Count; ++Index)
                {
                    Contiguous = Decoded[Index].address == Cursor
                              && Decoded[Index].size != 0
                              && Decoded[Index].size <= End - Cursor;
                    if(Contiguous)
                        Cursor += Decoded[Index].size;
                }
                if(Contiguous && Cursor == End
                   && Decoded[Count - 1].address == Instruction
                   && Decoded[Count - 1].size == InstructionSize)
                    Proven = true;
                if(Decoded)
                    cs_free(Decoded, Count);
                if(Proven)
                    break;
            }
        }
        ExactFinalCodeInstructionCache.emplace(Key, Proven);
        return Proven;
    };
    std::set<uint64_t> NativeDataInstructionAddresses;
    size_t NativeDataInstructions = 0;
    const auto RecordNativeTargetDataInstruction =
        [&](gtirb::ByteInterval &SourceInterval, uint64_t Instruction,
            uint64_t InstructionSize, uint64_t Operand, int64_t Displacement,
            uint64_t Target, const std::string &Kind, gtirb::Symbol *TargetSymbol)
    {
        if(!CanDecodeNativeInstruction || Kind != "data" || !TargetSymbol
           || NativeTargetSymbols.count(TargetSymbol->getUUID()) == 0
           || InstructionSize == 0 || InstructionSize > 15 || Operand < Instruction
           || Operand - Instruction > InstructionSize
           || 4 > InstructionSize - (Operand - Instruction)
           || CompleteCodeSpan(gtirb::Addr(Instruction), InstructionSize))
            return;

        gtirb::Section *SourceSection = SourceInterval.getSection();
        gtirb::ByteInterval *TargetInterval = TargetInstructionInterval(Target);
        gtirb::Section *TargetSection = TargetInterval ? TargetInterval->getSection() : nullptr;
        if(!SourceSection || !TargetSection || SourceSection == TargetSection
           || !SourceSection->isFlagSet(gtirb::SectionFlag::Loaded)
           || !SourceSection->isFlagSet(gtirb::SectionFlag::Initialized)
           || !SourceSection->isFlagSet(gtirb::SectionFlag::Executable))
            return;

        gtirb::DataBlock *Owner = nullptr;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Instruction)))
        {
            if(!Block.getAddress() || Block.getSize() == 0
               || Block.getByteInterval() != &SourceInterval)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            if(Begin > Instruction || Instruction - Begin > Block.getSize()
               || InstructionSize > Block.getSize() - (Instruction - Begin))
                continue;
            if(Owner && Owner != &Block)
                return;
            Owner = &Block;
        }
        if(!Owner)
            return;

        std::array<uint8_t, 15> Bytes{};
        for(uint64_t Index = 0; Index < InstructionSize; ++Index)
        {
            const auto Byte = Reader.read(Instruction + Index, 1);
            if(!Byte)
                return;
            Bytes[Index] = static_cast<uint8_t>(*Byte);
        }
        cs_insn *Decoded = nullptr;
        const size_t Count = cs_disasm(NativeInstructionHandle, Bytes.data(),
                                       InstructionSize, Instruction, 1, &Decoded);
        bool Proven = Count == 1 && Decoded && Decoded->detail
                   && Decoded->address == Instruction
                   && Decoded->size == InstructionSize;
        size_t MatchingOperands = 0;
        if(Proven)
        {
            const cs_x86 &X86 = Decoded->detail->x86;
            for(uint8_t Index = 0; Index < X86.op_count; ++Index)
            {
                const cs_x86_op &Op = X86.operands[Index];
                if(Op.type == X86_OP_MEM && Op.mem.base == X86_REG_RIP
                   && X86.encoding.disp_size == 4
                   && X86.encoding.disp_offset == Operand - Instruction
                   && Op.mem.disp == Displacement)
                    ++MatchingOperands;
            }
            Proven = MatchingOperands == 1;
        }
        if(Decoded)
            cs_free(Decoded, Count);
        if(!Proven || !NativeDataInstructionAddresses.insert(Instruction).second)
            return;

        NativeCodeInstructions.push_back(
            {Instruction, InstructionSize, std::nullopt});
        ++NativeDataInstructions;
    };
    size_t Recovered = 0;
    size_t MarkedBranches = 0;
    auto *MasmBranches =
        Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    if(!MasmBranches)
    {
        Module.addAuxData<gtirb::schema::MasmPCRelativeBranches>(
            gtirb::schema::MasmPCRelativeBranches::Type{});
        MasmBranches =
            Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    }
    auto *MasmOffsets =
        Module.getAuxData<gtirb::schema::MasmPCRelativeOffsets>();
    if(!MasmOffsets)
    {
        Module.addAuxData<gtirb::schema::MasmPCRelativeOffsets>(
            gtirb::schema::MasmPCRelativeOffsets::Type{});
        MasmOffsets =
            Module.getAuxData<gtirb::schema::MasmPCRelativeOffsets>();
    }
    size_t ExistingExactBranches = 0;
    size_t RejectedOverlappingExactBranches = 0;
    size_t CreatedTargetSymbols = 0;
    size_t CreatedExactBlockTargetSymbols = 0;
    size_t CreatedDataEndTargetSymbols = 0;
    size_t CreatedContainingTargetSymbols = 0;
    size_t CreatedRelativeDataBaseSymbols = 0;
    size_t RewrittenRelativeDataOperands = 0;
    size_t Rel32Candidates = 0;
    size_t Rel32RejectedConflicts = 0;
    size_t Rel32RejectedBytes = 0;
    size_t Rel32RejectedGeometry = 0;
    size_t Rel32RejectedExpression = 0;
    size_t Rel32RejectedAnchor = 0;
    size_t ReboundExactBranches = 0;
    size_t ConflictingBranches = 0;
    size_t RemovedOverlappingExpressions = 0;
    auto *ExpressionSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    const auto IsRecoveredStrongFlowInstruction =
        [&](uint64_t Instruction, uint64_t InstructionSize) {
            for(const auto &[Begin, End] : RecoveredStrongFlowRanges)
            {
                if(Begin <= Instruction && Instruction <= End
                   && InstructionSize <= End - Instruction)
                    return true;
            }
            return false;
        };
    if(MasmOffsets)
    {
        for(const auto &[SymbolUuid, Definition] : *MasmOffsets)
        {
            (void)Definition;
            MasmCodeAliasSymbols.insert(SymbolUuid);
        }
    }
    std::map<uint64_t, Anchor> CreatedTargetAnchors;
    std::map<const gtirb::CodeBlock *, gtirb::Symbol *>
        ContainingTargetBaseSymbols;
    const auto CreatePrintableTargetAnchor = [&](uint64_t Target)
        -> std::optional<Anchor> {
        if(auto It = CreatedTargetAnchors.find(Target);
           It != CreatedTargetAnchors.end())
            return It->second;
        gtirb::ByteInterval *TargetInterval =
            TargetInstructionInterval(Target);
        if(!TargetInterval || !TargetInterval->getAddress()
           || Target < static_cast<uint64_t>(*TargetInterval->getAddress()))
            return std::nullopt;

        // Prefer a normal symbol on an existing CodeBlock whose start is the
        // exact analyzer-proven target.  This is printable by every pprinter
        // version and needs neither an integral symbol nor a new block.
        gtirb::CodeBlock *ExactBlock = nullptr;
        bool AmbiguousExactBlock = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || Block.getSize() == 0
               || Block.getByteInterval() != TargetInterval
               || static_cast<uint64_t>(*Block.getAddress()) != Target)
                continue;
            if(ExactBlock && ExactBlock != &Block)
                AmbiguousExactBlock = true;
            ExactBlock = &Block;
        }
        if(ExactBlock && !AmbiguousExactBlock)
        {
            std::ostringstream BaseName;
            BaseName << "L_" << std::hex << std::nouppercase << Target
                     << "_pcrel_exact";
            std::string Name = BaseName.str();
            uint64_t Suffix = 0;
            while(Module.findSymbols(Name))
            {
                std::ostringstream Candidate;
                Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
                Name = Candidate.str();
            }
            gtirb::Symbol *Symbol = Module.addSymbol(Context, ExactBlock, Name);
            if(Symbol && Symbol->getAddress()
               && static_cast<uint64_t>(*Symbol->getAddress()) == Target)
            {
                Anchor Result{Target, Symbol};
                AnchorsByReferent[ExactBlock->getUUID()].push_back(Result);
                ExactSymbols[Target].push_back(Symbol);
                CreatedTargetAnchors.emplace(Target, Result);
                ++CreatedExactBlockTargetSymbols;
                return Result;
            }
        }

        // An analyzer instruction boundary may lie inside a different final
        // CodeBlock when two decodings overlap.  An offset-only label at that
        // boundary is then hidden by the block that pprinter emits first.  A
        // symbol on the innermost positive containing CodeBlock is printable,
        // code-typed, and denotes the same target through an exact addend.
        // Prefer it over creating an offset-only label; never change either
        // block or the underlying bytes.
        gtirb::CodeBlock *ContainingBlock = nullptr;
        uint64_t ContainingAddress = 0;
        bool AmbiguousContainingBlock = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || Block.getSize() == 0
               || Block.getByteInterval() != TargetInterval)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin >= Target
               || Begin > std::numeric_limits<uint64_t>::max()
                              - Block.getSize()
               || Target >= Begin + Block.getSize())
                continue;
            if(!ContainingBlock || Begin > ContainingAddress)
            {
                ContainingBlock = &Block;
                ContainingAddress = Begin;
                AmbiguousContainingBlock = false;
            }
            else if(Begin == ContainingAddress
                    && ContainingBlock != &Block)
            {
                AmbiguousContainingBlock = true;
            }
        }
        if(ContainingBlock && !AmbiguousContainingBlock)
        {
            if(auto It = ContainingTargetBaseSymbols.find(ContainingBlock);
               It != ContainingTargetBaseSymbols.end())
            {
                Anchor Result{ContainingAddress, It->second};
                CreatedTargetAnchors.emplace(Target, Result);
                return Result;
            }
            std::ostringstream BaseName;
            BaseName << "L_" << std::hex << std::nouppercase
                     << ContainingAddress << "_pcrel_base";
            std::string Name = BaseName.str();
            uint64_t Suffix = 0;
            while(Module.findSymbols(Name))
            {
                std::ostringstream Candidate;
                Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
                Name = Candidate.str();
            }
            gtirb::Symbol *Symbol =
                Module.addSymbol(Context, ContainingBlock, Name);
            if(Symbol && Symbol->getAddress()
               && static_cast<uint64_t>(*Symbol->getAddress())
                      == ContainingAddress)
            {
                Anchor Result{ContainingAddress, Symbol};
                AnchorsByReferent[ContainingBlock->getUUID()].push_back(
                    Result);
                ExactSymbols[ContainingAddress].push_back(Symbol);
                ContainingTargetBaseSymbols.emplace(ContainingBlock, Symbol);
                CreatedTargetAnchors.emplace(Target, Result);
                ++CreatedContainingTargetSymbols;
                return Result;
            }
        }


        // A PE32 branch target can be the final byte of a DataBlock retained
        // by final interval selection.  Anchor a normal at-end symbol to that
        // existing block and use a -1 addend.  This denotes the exact opcode,
        // remains layout-independent, and avoids both a new block and the
        // pprinter integral-symbol fixup path.
        if(IsIa32 && Target != std::numeric_limits<uint64_t>::max())
        {
            gtirb::DataBlock *EndingBlock = nullptr;
            bool AmbiguousEndingBlock = false;
            for(gtirb::DataBlock &Block :
                Module.findDataBlocksOn(gtirb::Addr(Target)))
            {
                if(!Block.getAddress() || Block.getSize() == 0
                   || Block.getByteInterval() != TargetInterval)
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                if(Begin > std::numeric_limits<uint64_t>::max()
                               - Block.getSize()
                   || Begin + Block.getSize() != Target + 1)
                    continue;
                if(EndingBlock && EndingBlock != &Block)
                    AmbiguousEndingBlock = true;
                EndingBlock = &Block;
            }
            if(EndingBlock && !AmbiguousEndingBlock)
            {
                std::ostringstream BaseName;
                BaseName << "L_" << std::hex << std::nouppercase << Target
                         << "_pcrel_end";
                std::string Name = BaseName.str();
                uint64_t Suffix = 0;
                while(Module.findSymbols(Name))
                {
                    std::ostringstream Candidate;
                    Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
                    Name = Candidate.str();
                }
                gtirb::Symbol *Symbol =
                    Module.addSymbol(Context, EndingBlock, Name);
                if(Symbol)
                    Symbol->setAtEnd(true);
                if(Symbol && Symbol->getAddress()
                   && static_cast<uint64_t>(*Symbol->getAddress())
                          == Target + 1)
                {
                    Anchor Result{Target + 1, Symbol};
                    AnchorsByReferent[EndingBlock->getUUID()].push_back(Result);
                    CreatedTargetAnchors.emplace(Target, Result);
                    ++CreatedDataEndTargetSymbols;
                    return Result;
                }
            }
        }

        // PE32 must stay compatible with the standard pprinter symbol model.
        // PE32+ retains the existing exact-offset alias fallback.
        if(IsIa32)
            return std::nullopt;

        if(!MasmOffsets)
            return std::nullopt;

        std::ostringstream BaseName;
        BaseName << "L_" << std::hex << std::nouppercase << Target
                 << "_pcrel";
        std::string Name = BaseName.str();
        uint64_t Suffix = 0;
        while(Module.findSymbols(Name))
        {
            std::ostringstream Candidate;
            Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
            Name = Candidate.str();
        }
        gtirb::Symbol *Symbol =
            Module.addSymbol(Context, gtirb::Addr(Target), Name);
        const gtirb::Offset Definition(
            TargetInterval->getUUID(),
            Target - static_cast<uint64_t>(*TargetInterval->getAddress()));
        if(!Symbol
           || !MasmOffsets->emplace(Symbol->getUUID(), Definition).second)
            return std::nullopt;
        MasmCodeAliasSymbols.insert(Symbol->getUUID());
        Anchor Result{Target, Symbol};
        CreatedTargetAnchors.emplace(Target, Result);
        ExactSymbols[Target].push_back(Symbol);
        ++CreatedTargetSymbols;
        return Result;
    };
    std::map<const gtirb::DataBlock *, gtirb::Symbol *>
        RelativeDataBaseSymbols;
    const auto CreateRelativeDataBaseAnchor =
        [&](uint64_t Instruction, uint64_t InstructionSize, uint64_t Target)
        -> std::optional<Anchor> {
        gtirb::DataBlock *Owner = nullptr;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Instruction)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin > Instruction
               || InstructionSize > Block.getSize()
               || Instruction - Begin > Block.getSize() - InstructionSize)
                continue;
            if(Owner && Owner != &Block)
                return std::nullopt;
            Owner = &Block;
        }
        if(!Owner || !Owner->getAddress() || !Owner->getByteInterval())
            return std::nullopt;

        // A symbol difference is link-stable only inside one output section.
        // Direct x64 rel32 transfers are normally intra-.text; reject rather
        // than approximate the uncommon cross-section case.
        gtirb::Section *SourceSection =
            Owner->getByteInterval()->getSection();
        bool SameSection = false;
        for(gtirb::Section &Section :
            Module.findSectionsOn(gtirb::Addr(Target)))
        {
            if(&Section == SourceSection)
            {
                SameSection = true;
                break;
            }
        }
        if(!SourceSection || !SameSection)
            return std::nullopt;

        const uint64_t Begin =
            static_cast<uint64_t>(*Owner->getAddress());
        if(auto It = RelativeDataBaseSymbols.find(Owner);
           It != RelativeDataBaseSymbols.end())
            return Anchor{Begin, It->second};
        if(auto It = AnchorsByReferent.find(Owner->getUUID());
           It != AnchorsByReferent.end())
        {
            for(const Anchor &Candidate : It->second)
            {
                if(Candidate.NamedAddress == Begin && Candidate.Symbol
                   && !Candidate.Symbol->getAtEnd()
                   && Candidate.Symbol->getName().rfind(".L_", 0) != 0)
                {
                    RelativeDataBaseSymbols.emplace(Owner,
                                                    Candidate.Symbol);
                    return Candidate;
                }
            }
        }

        std::ostringstream BaseName;
        BaseName << "L_" << std::hex << std::nouppercase << Begin
                 << "_rel32_base";
        std::string Name = BaseName.str();
        uint64_t Suffix = 0;
        while(Module.findSymbols(Name))
        {
            std::ostringstream Candidate;
            Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
            Name = Candidate.str();
        }
        gtirb::Symbol *Symbol = Module.addSymbol(Context, Owner, Name);
        if(!Symbol || !Symbol->getAddress()
           || static_cast<uint64_t>(*Symbol->getAddress()) != Begin)
            return std::nullopt;
        RelativeDataBaseSymbols.emplace(Owner, Symbol);
        Anchor Result{Begin, Symbol};
        AnchorsByReferent[Owner->getUUID()].push_back(Result);
        ExactSymbols[Begin].push_back(Symbol);
        ++CreatedRelativeDataBaseSymbols;
        return Result;
    };
    for(auto &Tuple : *Relation)
    {
        gtirb::Addr OperandAddress, TargetAddress, InstructionAddress;
        uint64_t InstructionSize;
        std::string Kind;
        Tuple >> OperandAddress >> TargetAddress >> InstructionAddress
              >> InstructionSize >> Kind;
        const uint64_t Operand = static_cast<uint64_t>(OperandAddress);
        const uint64_t Target = static_cast<uint64_t>(TargetAddress);
        const uint64_t Instruction = static_cast<uint64_t>(InstructionAddress);
        const bool ExactBranch = IsExactBranchKind(Kind);
        // The PE32 path is intentionally limited to exact direct branches.
        // Existing PE32 call recovery remains responsible for E8 operands,
        // while PE64 retains its broader RIP-relative data handling.
        if(IsIa32 && !ExactBranch)
            continue;
        const bool ShortBranch =
            Kind == "jne8" || Kind == "je8" || Kind == "jcc8"
            || Kind == "jmp8";
        const uint64_t OperandSize = ShortBranch ? 1 : 4;
        if(InstructionSize < OperandSize || Operand < Instruction
           || Operand > std::numeric_limits<uint64_t>::max() - OperandSize
           || Instruction
                  > std::numeric_limits<uint64_t>::max() - InstructionSize
           || Operand + OperandSize > Instruction + InstructionSize
           || !CompleteSpan(InstructionAddress, InstructionSize)
           || (ExactBranch
               && !CompleteCodeSpan(InstructionAddress, InstructionSize)))
            continue;

        if(ExactBranch
           && !IsExactFinalCodeInstruction(Instruction, InstructionSize))
        {
            ++RejectedOverlappingExactBranches;
            continue;
        }

        const int64_t Displacement = static_cast<int64_t>(Target)
                                   - static_cast<int64_t>(Instruction + InstructionSize);
        if((OperandSize == 1
            && (Displacement < INT8_MIN || Displacement > INT8_MAX))
           || (OperandSize == 4
               && (Displacement < INT32_MIN || Displacement > INT32_MAX)))
            continue;
        const auto Encoded = Reader.read(Operand, OperandSize);
        const uint64_t Expected = OperandSize == 1
            ? static_cast<uint8_t>(static_cast<int8_t>(Displacement))
            : static_cast<uint32_t>(static_cast<int32_t>(Displacement));
        if(!Encoded
           || *Encoded != Expected)
            continue;

        if(ExactBranch)
        {
            uint64_t Opcode = 0;
            uint64_t OpcodeSize = 0;
            if(Kind == "jne8")
                std::tie(Opcode, OpcodeSize) = std::make_pair(0x75ULL, 1ULL);
            else if(Kind == "je8")
                std::tie(Opcode, OpcodeSize) = std::make_pair(0x74ULL, 1ULL);
            else if(Kind == "jcc8")
            {
                OpcodeSize = 1;
                const std::optional<uint64_t> EncodedOpcode =
                    Reader.read(Instruction, OpcodeSize);
                if(!EncodedOpcode || *EncodedOpcode < 0x70
                   || *EncodedOpcode > 0x7f)
                    continue;
                Opcode = *EncodedOpcode;
            }
            else if(Kind == "jmp8")
                std::tie(Opcode, OpcodeSize) = std::make_pair(0xebULL, 1ULL);
            else if(Kind == "jne32")
                std::tie(Opcode, OpcodeSize) = std::make_pair(0x850fULL, 2ULL);
            else if(Kind == "je32")
                std::tie(Opcode, OpcodeSize) = std::make_pair(0x840fULL, 2ULL);
            else if(Kind == "jcc32")
            {
                OpcodeSize = 2;
                const std::optional<uint64_t> EncodedOpcode =
                    Reader.read(Instruction, OpcodeSize);
                if(!EncodedOpcode || (*EncodedOpcode & 0xff) != 0x0f
                   || ((*EncodedOpcode >> 8) & 0xff) < 0x80
                   || ((*EncodedOpcode >> 8) & 0xff) > 0x8f)
                    continue;
                Opcode = *EncodedOpcode;
            }
            else if(Kind == "jmp32")
                std::tie(Opcode, OpcodeSize) = std::make_pair(0xe9ULL, 1ULL);
            const std::optional<uint64_t> EncodedOpcode =
                Reader.read(Instruction, OpcodeSize);
            if(OpcodeSize == 0 || !EncodedOpcode || *EncodedOpcode != Opcode
               || InstructionSize != OpcodeSize + OperandSize
               || Operand != Instruction + OpcodeSize
               || !TargetInstructionInterval(Target))
                continue;
        }

        auto Intervals = Module.findByteIntervalsOn(OperandAddress);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || InstructionAddress < *ByteInterval.getAddress()
           || OperandAddress + OperandSize
                  > *ByteInterval.getAddress() + ByteInterval.getSize())
            continue;
        const uint64_t Offset = Operand - static_cast<uint64_t>(*ByteInterval.getAddress());

        // A block recovered as code can expose an older scalar expression
        // which was inferred while these bytes were still data.  An exact
        // analyzer branch has already passed instruction-boundary, opcode,
        // displacement, target, and raw-byte validation above, so no other
        // expression may overlap its encoded operand.  Remove only a
        // differently-started overlap; an expression at the exact operand is
        // handled by the normal semantic equality checks below.
        if(ExactBranch && ExpressionSizes
           && IsRecoveredStrongFlowInstruction(Instruction, InstructionSize))
        {
            const uint64_t ScanBegin = Offset > 8 ? Offset - 8 : 0;
            std::vector<uint64_t> StaleOffsets;
            for(auto Expression : ByteInterval.findSymbolicExpressionsAtOffset(
                    ScanBegin, Offset + OperandSize))
            {
                const uint64_t ExpressionOffset = Expression.getOffset();
                if(ExpressionOffset == Offset)
                    continue;
                const auto SizeIt = ExpressionSizes->find(
                    gtirb::Offset(ByteInterval.getUUID(), ExpressionOffset));
                if(SizeIt == ExpressionSizes->end() || SizeIt->second == 0
                   || ExpressionOffset
                          > std::numeric_limits<uint64_t>::max() - SizeIt->second)
                    continue;
                const uint64_t ExpressionEnd = ExpressionOffset + SizeIt->second;
                if(ExpressionOffset < Offset + OperandSize
                   && Offset < ExpressionEnd)
                    StaleOffsets.push_back(ExpressionOffset);
            }
            for(uint64_t ExpressionOffset : StaleOffsets)
            {
                ByteInterval.removeSymbolicExpression(ExpressionOffset);
                ExpressionSizes->erase(
                    gtirb::Offset(ByteInterval.getUUID(), ExpressionOffset));
                Existing.erase(static_cast<uint64_t>(*ByteInterval.getAddress())
                               + ExpressionOffset);
                ++RemovedOverlappingExpressions;
            }
        }
        const auto MarkExactBranch = [&]() {
            // The installed MASM pprinter consumes width markers only for
            // JNE, JE, and JMP. Other exact Jcc still receive a symbolic
            // target, but must not be entered in this compatibility table.
            if(!ExactBranch || !IsMasmWidthBranchKind(Kind) || !MasmBranches)
                return;
            const uint64_t InstructionOffset =
                Instruction
                - static_cast<uint64_t>(*ByteInterval.getAddress());
            const gtirb::Offset Key(ByteInterval.getUUID(), InstructionOffset);
            auto [It, Inserted] = MasmBranches->emplace(Key, OperandSize);
            if(!Inserted && It->second != OperandSize)
                throw std::runtime_error(
                    "conflicting exact-width MASM branch marker");
            ++MarkedBranches;
        };

        size_t ExpressionCount = 0;
        bool ExistingMatches = false;
        gtirb::Symbol *ExistingAnchor = nullptr;
        gtirb::SymAttributeSet ExistingAttributes;
        for(auto Expression :
            ByteInterval.findSymbolicExpressionsAtOffset(Offset))
        {
            ++ExpressionCount;
            ExistingMatches = ExpressionResolvesTo(
                Expression.getSymbolicExpression(), Target);
            if(const auto *Value = std::get_if<gtirb::SymAddrConst>(
                   &Expression.getSymbolicExpression()))
            {
                ExistingAnchor = Value->Sym;
                ExistingAttributes = Value->Attributes;
            }
        }
        if(ExpressionCount != 0)
        {
            if(ExpressionCount == 1 && ExistingMatches)
            {
                // A byte-exact branch can already have a semantically correct
                // expression whose anchor is data-typed (for example PD_ on a
                // code-as-data target).  MASM then rejects the operand even
                // though its value is right.  Re-anchor only that proven
                // expression to code, retaining the exact target, attributes,
                // instruction bytes, and final block partition.
                if(ExactBranch && !IsMasmCodeAnchor(ExistingAnchor))
                {
                    auto TargetAnchor = ResolveTarget(Target, Kind);
                    if(!TargetAnchor)
                        TargetAnchor = CreatePrintableTargetAnchor(Target);
                    if(!TargetAnchor || !TargetAnchor->Symbol
                       || !TargetAnchor->Symbol->getAddress())
                    {
                        ++ConflictingBranches;
                        continue;
                    }
                    const std::optional<int64_t> Addend =
                        ComputeAnchorAddend(*TargetAnchor, Target);
                    if(!Addend)
                    {
                        ++ConflictingBranches;
                        continue;
                    }
                    // PE32 direct branches are already PC-relative by their
                    // encoding, and MasmPCRelativeBranches records the exact
                    // operand width.  Keep their SymAddrConst attributes
                    // empty, matching the established PE32 rel32 path; the
                    // PCREL attribute is required only by the PE32+ path.
                    if(IsX64)
                        ExistingAttributes.insert(gtirb::SymAttribute::PCREL);
                    ByteInterval.removeSymbolicExpression(Offset);
                    ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
                        Offset, *Addend,
                        TargetAnchor->Symbol, ExistingAttributes);
                    ++ReboundExactBranches;
                }
                if(ExactBranch)
                {
                    if(auto *Sizes = Module.getAuxData<
                           gtirb::schema::SymbolicExpressionSizes>())
                        (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] =
                            OperandSize;
                    MarkExactBranch();
                    ++ExistingExactBranches;
                }
                RecordNativeTargetDataInstruction(
                    ByteInterval, Instruction, InstructionSize, Operand,
                    Displacement, Target, Kind, ExistingAnchor);
            }
            else if(ExactBranch)
                ++ConflictingBranches;
            continue;
        }

        auto TargetAnchor = ResolveTarget(Target, Kind);
        if(!TargetAnchor && ExactBranch)
            TargetAnchor = CreatePrintableTargetAnchor(Target);
        if(!TargetAnchor || !TargetAnchor->Symbol
           || !TargetAnchor->Symbol->getAddress())
            continue;
        const std::optional<int64_t> Addend =
            ComputeAnchorAddend(*TargetAnchor, Target);
        if(!Addend)
            continue;
        gtirb::SymAttributeSet Attributes;
        if(IsX64)
            Attributes.insert(gtirb::SymAttribute::PCREL);
        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
            Offset, *Addend,
            TargetAnchor->Symbol, Attributes);
        if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] = OperandSize;
        Existing.insert(Operand);
        ++Recovered;
        RecordNativeTargetDataInstruction(
            ByteInterval, Instruction, InstructionSize, Operand,
            Displacement, Target, Kind, TargetAnchor->Symbol);
        MarkExactBranch();
    }

    // A decoded E8/E9 retained as data is printed as BYTE opcode followed by
    // a DWORD initializer. A normal PCREL SymAddrConst is correct GTIRB for
    // an instruction, but in a DataBlock MASM prints its absolute target and
    // rejects the resulting 32-bit address. The dedicated rel32 relation is
    // narrower than the generic PC-relative stream: it proves the exact
    // five-byte opcode, raw displacement, analyzer xref, and target. Rewrite
    // only an already-correct expression to a same-section symbol difference;
    // this preserves the original DWORD after arbitrary layout changes.
    if(souffle::Relation *Rel32Relation =
           Program.getRelation("analyzer_rel32_operand_final"))
    {
        struct Rel32Candidate
        {
            uint64_t Target;
            std::string Kind;
        };
        std::map<uint64_t, Rel32Candidate> Candidates;
        std::set<uint64_t> ConflictingOperands;
        for(auto &Tuple : *Rel32Relation)
        {
            gtirb::Addr OperandAddress, TargetAddress;
            std::string Kind;
            Tuple >> OperandAddress >> TargetAddress >> Kind;
            const uint64_t Operand = static_cast<uint64_t>(OperandAddress);
            const Rel32Candidate Candidate{
                static_cast<uint64_t>(TargetAddress), std::move(Kind)};
            auto [It, Inserted] = Candidates.emplace(Operand, Candidate);
            if(!Inserted
               && (It->second.Target != Candidate.Target
                   || It->second.Kind != Candidate.Kind))
                ConflictingOperands.insert(Operand);
        }

        auto *Sizes = Module.getAuxData<
            gtirb::schema::SymbolicExpressionSizes>();
        if(!Sizes)
        {
            Module.addAuxData<gtirb::schema::SymbolicExpressionSizes>(
                gtirb::schema::SymbolicExpressionSizes::Type{});
            Sizes = Module.getAuxData<
                gtirb::schema::SymbolicExpressionSizes>();
        }

        for(const auto &[Operand, Candidate] : Candidates)
        {
            ++Rel32Candidates;
            if(ConflictingOperands.count(Operand) != 0)
            {
                ++Rel32RejectedConflicts;
                continue;
            }
            if(Operand == 0
               || (Candidate.Kind != "call" && Candidate.Kind != "jump"))
            {
                ++Rel32RejectedBytes;
                continue;
            }
            const uint64_t Instruction = Operand - 1;
            if(Instruction > std::numeric_limits<uint64_t>::max() - 5
               || Instruction + 5
                      > static_cast<uint64_t>(
                          std::numeric_limits<int64_t>::max())
               || Candidate.Target
                      > static_cast<uint64_t>(
                          std::numeric_limits<int64_t>::max()))
            {
                ++Rel32RejectedBytes;
                continue;
            }
            const auto Encoded = Reader.read(Instruction, 5);
            const uint8_t ExpectedOpcode =
                Candidate.Kind == "call" ? uint8_t{0xe8} : uint8_t{0xe9};
            if(!Encoded || static_cast<uint8_t>(*Encoded) != ExpectedOpcode)
            {
                ++Rel32RejectedBytes;
                continue;
            }
            const int64_t DecodedTarget =
                static_cast<int64_t>(Instruction + 5)
                + static_cast<int32_t>(*Encoded >> 8);
            if(DecodedTarget < 0
               || static_cast<uint64_t>(DecodedTarget) != Candidate.Target)
            {
                ++Rel32RejectedBytes;
                continue;
            }

            gtirb::ByteInterval *ByteInterval = nullptr;
            bool AmbiguousInterval = false;
            for(gtirb::ByteInterval &Interval :
                Module.findByteIntervalsOn(gtirb::Addr(Instruction)))
            {
                if(!Interval.getAddress())
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Interval.getAddress());
                if(Begin > Instruction
                   || Instruction - Begin > Interval.getInitializedSize()
                   || 5 > Interval.getInitializedSize()
                              - (Instruction - Begin))
                    continue;
                if(ByteInterval && ByteInterval != &Interval)
                    AmbiguousInterval = true;
                ByteInterval = &Interval;
            }
            if(!ByteInterval || AmbiguousInterval)
            {
                ++Rel32RejectedGeometry;
                continue;
            }

            bool HasCompleteCodeBlock = false;
            for(const gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Instruction)))
            {
                if(!Block.getAddress() || Block.getSize() == 0)
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                if(Begin <= Instruction && Instruction - Begin <= Block.getSize()
                   && 5 <= Block.getSize() - (Instruction - Begin))
                {
                    HasCompleteCodeBlock = true;
                    break;
                }
            }
            if(HasCompleteCodeBlock)
            {
                ++Rel32RejectedGeometry;
                continue;
            }

            const uint64_t IntervalBegin =
                static_cast<uint64_t>(*ByteInterval->getAddress());
            const uint64_t Offset = Operand - IntervalBegin;
            size_t ExpressionCount = 0;
            bool ExistingMatches = false;
            gtirb::SymAttributeSet ExistingAttributes;
            for(auto Expression :
                ByteInterval->findSymbolicExpressionsAtOffset(Offset))
            {
                ++ExpressionCount;
                if(const auto *Value = std::get_if<gtirb::SymAddrConst>(
                       &Expression.getSymbolicExpression()))
                {
                    ExistingMatches = ExpressionResolvesTo(
                        Expression.getSymbolicExpression(), Candidate.Target);
                    ExistingAttributes = Value->Attributes;
                }
            }
            if(ExpressionCount != 1 || !ExistingMatches)
            {
                ++Rel32RejectedExpression;
                continue;
            }

            auto TargetAnchor = ResolveTarget(Candidate.Target, Candidate.Kind);
            if(!TargetAnchor)
                TargetAnchor = CreatePrintableTargetAnchor(Candidate.Target);
            const auto SourceAnchor = CreateRelativeDataBaseAnchor(
                Instruction, 5, Candidate.Target);
            if(!TargetAnchor || !TargetAnchor->Symbol
               || !TargetAnchor->Symbol->getAddress()
               || TargetAnchor->Symbol->getAtEnd() || !SourceAnchor
               || !SourceAnchor->Symbol
               || !SourceAnchor->Symbol->getAddress()
               || SourceAnchor->Symbol->getAtEnd()
               || TargetAnchor->NamedAddress > Candidate.Target
               || SourceAnchor->NamedAddress > Instruction + 5
               || static_cast<uint64_t>(
                      *TargetAnchor->Symbol->getAddress())
                      != TargetAnchor->NamedAddress
               || static_cast<uint64_t>(
                      *SourceAnchor->Symbol->getAddress())
                      != SourceAnchor->NamedAddress)
            {
                ++Rel32RejectedAnchor;
                continue;
            }
            const uint64_t TargetAddend =
                Candidate.Target - TargetAnchor->NamedAddress;
            const uint64_t SourceAddend =
                Instruction + 5 - SourceAnchor->NamedAddress;
            if(TargetAddend
                      > static_cast<uint64_t>(
                          std::numeric_limits<int64_t>::max())
               || SourceAddend
                      > static_cast<uint64_t>(
                          std::numeric_limits<int64_t>::max()))
            {
                ++Rel32RejectedAnchor;
                continue;
            }
            const int64_t RelativeAddend =
                static_cast<int64_t>(TargetAddend)
                - static_cast<int64_t>(SourceAddend);
            ExistingAttributes.insert(gtirb::SymAttribute::PCREL);
            ByteInterval->removeSymbolicExpression(Offset);
            ByteInterval->addSymbolicExpression<gtirb::SymAddrAddr>(
                Offset, int64_t{1}, RelativeAddend,
                TargetAnchor->Symbol, SourceAnchor->Symbol,
                ExistingAttributes);
            if(Sizes)
                (*Sizes)[gtirb::Offset(ByteInterval->getUUID(), Offset)] = 4;
            ++RewrittenRelativeDataOperands;
        }
    }

    if(NativeInstructionHandle != 0)
        cs_close(&NativeInstructionHandle);

    if(Recovered != 0 || MarkedBranches != 0 || ExistingExactBranches != 0
       || Rel32Candidates != 0 || RewrittenRelativeDataOperands != 0
       || ReboundExactBranches != 0 || ConflictingBranches != 0
       || NativeDataInstructions != 0 || RemovedOverlappingExpressions != 0)
        std::cerr << "INFO: Analyzer-confirmed PE PC-relative operands: added "
                  << Recovered << ", existing exact branches "
                  << ExistingExactBranches << ", exact-width branches "
                  << MarkedBranches << ", rejected overlapping exact branches "
                  << RejectedOverlappingExactBranches
                  << ", exact instruction symbols "
                  << CreatedTargetSymbols << ", exact-block symbols "
                  << CreatedExactBlockTargetSymbols
                  << ", data-end symbols " << CreatedDataEndTargetSymbols
                  << ", containing-block symbols "
                  << CreatedContainingTargetSymbols
                  << ", relative-data base symbols "
                  << CreatedRelativeDataBaseSymbols
                  << ", rewritten relative-data operands "
                  << RewrittenRelativeDataOperands
                  << " / " << Rel32Candidates
                  << ", rel32 rejects conflict/bytes/geometry/expression/anchor "
                  << Rel32RejectedConflicts << '/' << Rel32RejectedBytes
                  << '/' << Rel32RejectedGeometry << '/'
                   << Rel32RejectedExpression << '/' << Rel32RejectedAnchor
                   << ", rebound exact branches "
                   << ReboundExactBranches << ", conflicting branches "
                   << ConflictingBranches << ", removed overlapping expressions "
                   << RemovedOverlappingExpressions
                   << ", native-target data instructions "
                   << NativeDataInstructions << "\n";
}

// MASM rejects an indexed memory expression whose IMAGEREL anchor is typed as
// code.  For analyzer-confirmed indexed DWORD addressing, create a standard
// zero-sized DataBlock alias at the exact existing target instruction and
// rewrite only the expression's symbol.  The positive CodeBlock and all bytes
// remain unchanged.  masmByteLabels is an existing pprinter schema and emits a
// standalone data-typed label without requiring the misclassified table bytes
// themselves to contain symbolic expressions.
void materializeMasmIndexedImageRelativeDataLabels(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;
    souffle::Relation *Relation =
        Program.getRelation("analyzer_pcrel_operand_final");
    if(!Relation)
        return;

    gtirb::Symbol *ImageBase = nullptr;
    for(gtirb::Symbol &Symbol : Module.findSymbols("__ImageBase"))
    {
        if(!Symbol.getReferent<gtirb::ProxyBlock>())
            continue;
        if(ImageBase)
            return;
        ImageBase = &Symbol;
    }
    if(!ImageBase)
        return;

    auto *ByteLabels = Module.getAuxData<gtirb::schema::MasmByteLabels>();
    if(!ByteLabels)
    {
        Module.addAuxData<gtirb::schema::MasmByteLabels>(
            gtirb::schema::MasmByteLabels::Type{});
        ByteLabels = Module.getAuxData<gtirb::schema::MasmByteLabels>();
    }
    if(!ByteLabels)
        return;

    csh Handle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_64, &Handle) != CS_ERR_OK)
        return;
    cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);
    ModuleByteReader Reader(Module);

    std::map<uint64_t, gtirb::Symbol *> Aliases;
    size_t Rewritten = 0;
    size_t Rejected = 0;
    auto GetOrCreateAlias = [&](uint64_t Target,
                                gtirb::ByteInterval *TargetInterval)
        -> gtirb::Symbol * {
        if(auto It = Aliases.find(Target); It != Aliases.end())
            return It->second;
        if(!TargetInterval || !TargetInterval->getAddress()
           || Target < static_cast<uint64_t>(*TargetInterval->getAddress()))
            return nullptr;

        const uint64_t TargetOffset =
            Target - static_cast<uint64_t>(*TargetInterval->getAddress());
        if(TargetOffset >= TargetInterval->getInitializedSize())
            return nullptr;

        gtirb::DataBlock *AliasBlock = nullptr;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || *Block.getAddress() != gtirb::Addr(Target)
               || Block.getByteInterval() != TargetInterval)
                continue;
            if(AliasBlock && AliasBlock != &Block)
                return nullptr;
            AliasBlock = &Block;
        }
        if(!AliasBlock)
            AliasBlock = TargetInterval->addBlock<gtirb::DataBlock>(
                Context, TargetOffset, 0);
        if(!AliasBlock || !AliasBlock->getAddress()
           || *AliasBlock->getAddress() != gtirb::Addr(Target))
            return nullptr;

        std::ostringstream BaseName;
        BaseName << "L_" << std::hex << std::nouppercase << Target
                 << "_data";
        std::string Name = BaseName.str();
        uint64_t Suffix = 0;
        while(Module.findSymbols(Name))
        {
            std::ostringstream Candidate;
            Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
            Name = Candidate.str();
        }
        gtirb::Symbol *Alias = Module.addSymbol(Context, AliasBlock, Name);
        if(!Alias || !Alias->getAddress()
           || *Alias->getAddress() != gtirb::Addr(Target))
            return nullptr;
        ByteLabels->insert(Alias->getUUID());
        Aliases.emplace(Target, Alias);
        return Alias;
    };
    for(auto &Tuple : *Relation)
    {
        gtirb::Addr OperandAddress, TargetAddress, InstructionAddress;
        uint64_t InstructionSize = 0;
        std::string Kind;
        Tuple >> OperandAddress >> TargetAddress >> InstructionAddress
              >> InstructionSize >> Kind;
        if(Kind != "data_instruction" || InstructionSize == 0
           || InstructionSize > 15)
            continue;
        const uint64_t Operand = static_cast<uint64_t>(OperandAddress);
        const uint64_t Target = static_cast<uint64_t>(TargetAddress);
        const uint64_t Instruction =
            static_cast<uint64_t>(InstructionAddress);
        if(Operand < Instruction || Operand + 4 < Operand
           || Operand + 4 > Instruction + InstructionSize)
        {
            ++Rejected;
            continue;
        }

        gtirb::ByteInterval *SourceInterval = nullptr;
        for(gtirb::ByteInterval &Interval :
            Module.findByteIntervalsOn(OperandAddress))
        {
            if(!Interval.getAddress())
                continue;
            const uint64_t Base =
                static_cast<uint64_t>(*Interval.getAddress());
            if(Operand >= Base && Operand - Base <= Interval.getInitializedSize()
               && 4 <= Interval.getInitializedSize() - (Operand - Base))
            {
                if(SourceInterval)
                {
                    SourceInterval = nullptr;
                    break;
                }
                SourceInterval = &Interval;
            }
        }
        if(!SourceInterval || !SourceInterval->getAddress())
        {
            ++Rejected;
            continue;
        }
        const uint64_t SourceBase =
            static_cast<uint64_t>(*SourceInterval->getAddress());
        const uint64_t ExpressionOffset = Operand - SourceBase;
        auto Expressions = SourceInterval->findSymbolicExpressionsAtOffset(
            ExpressionOffset);
        if(Expressions.empty())
            continue;
        auto Expression = Expressions.front();
        if(std::next(Expressions.begin()) != Expressions.end())
        {
            ++Rejected;
            continue;
        }
        const auto *Value = std::get_if<gtirb::SymAddrAddr>(
            &Expression.getSymbolicExpression());
        if(!Value || Value->Scale != 1 || Value->Sym2 != ImageBase
           || !Value->Sym1 || !Value->Sym1->getAddress()
           || !Value->Sym1->getReferent<gtirb::CodeBlock>())
            continue;
        const uint64_t Anchor =
            static_cast<uint64_t>(*Value->Sym1->getAddress());
        uint64_t Resolved = 0;
        if(Value->Offset >= 0)
        {
            const uint64_t Delta = static_cast<uint64_t>(Value->Offset);
            if(Anchor > std::numeric_limits<uint64_t>::max() - Delta)
            {
                ++Rejected;
                continue;
            }
            Resolved = Anchor + Delta;
        }
        else
        {
            const uint64_t Delta =
                static_cast<uint64_t>(-(Value->Offset + 1)) + 1;
            if(Anchor < Delta)
            {
                ++Rejected;
                continue;
            }
            Resolved = Anchor - Delta;
        }
        if(Resolved != Target)
        {
            ++Rejected;
            continue;
        }

        std::array<uint8_t, 15> Bytes{};
        bool CompleteBytes = true;
        for(uint64_t Index = 0; Index < InstructionSize; ++Index)
        {
            const std::optional<uint64_t> Byte =
                Reader.read(Instruction + Index, 1);
            if(!Byte)
            {
                CompleteBytes = false;
                break;
            }
            Bytes[Index] = static_cast<uint8_t>(*Byte);
        }
        cs_insn *Decoded = nullptr;
        const size_t DecodedCount =
            CompleteBytes
                ? cs_disasm(Handle, Bytes.data(), InstructionSize,
                            Instruction, 1, &Decoded)
                : 0;
        bool IndexedDword = false;
        if(DecodedCount == 1 && Decoded && Decoded->detail
           && Decoded->address == Instruction
           && Decoded->size == InstructionSize)
        {
            const cs_x86 &X86 = Decoded->detail->x86;
            for(uint8_t Index = 0; Index < X86.op_count; ++Index)
            {
                const cs_x86_op &Op = X86.operands[Index];
                if(Op.type == X86_OP_MEM && Op.mem.index != X86_REG_INVALID
                   && Op.mem.index != X86_REG_RIZ && Op.mem.scale == 4
                   && X86.encoding.disp_size == 4
                   && Instruction + X86.encoding.disp_offset == Operand)
                {
                    IndexedDword = true;
                    break;
                }
            }
        }
        if(Decoded)
            cs_free(Decoded, DecodedCount);
        if(!IndexedDword)
        {
            ++Rejected;
            continue;
        }

        gtirb::CodeBlock *TargetOwner = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin > std::numeric_limits<uint64_t>::max() - Block.getSize()
               || Target < Begin || Target >= Begin + Block.getSize())
                continue;
            if(TargetOwner && TargetOwner != &Block)
            {
                TargetOwner = nullptr;
                break;
            }
            TargetOwner = &Block;
        }
        gtirb::ByteInterval *TargetInterval =
            TargetOwner ? TargetOwner->getByteInterval() : nullptr;
        if(!TargetInterval || !TargetInterval->getAddress()
           || Target < static_cast<uint64_t>(*TargetInterval->getAddress()))
        {
            ++Rejected;
            continue;
        }

        gtirb::Symbol *Alias = GetOrCreateAlias(Target, TargetInterval);
        if(!Alias)
        {
            ++Rejected;
            continue;
        }

        const gtirb::SymAttributeSet Attributes = Value->Attributes;
        SourceInterval->removeSymbolicExpression(ExpressionOffset);
        SourceInterval->addSymbolicExpression<gtirb::SymAddrAddr>(
            ExpressionOffset, int64_t{1}, int64_t{0}, Alias, ImageBase,
            Attributes);
        ++Rewritten;
    }

    // Some analyzers do not export an xref for an indexed switch-table
    // displacement even though they do export the complete instruction.  Do
    // not guess from the immediate value: start with an existing IMAGEREL
    // expression to a code label, then prove from the original bytes that its
    // four-byte field is the displacement of an indexed DWORD memory operand.
    // This changes only the MASM type of the exact same target address.
    struct NativeCandidate
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
    };
    std::map<uint64_t, std::vector<NativeCandidate>> NativeCandidates;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        const uint64_t Base =
            static_cast<uint64_t>(*Interval.getAddress());
        for(auto Expression : Interval.symbolic_expressions())
        {
            const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                &Expression.getSymbolicExpression());
            const uint64_t Offset = Expression.getOffset();
            if(!Value || Value->Scale != 1 || Value->Sym2 != ImageBase
               || !Value->Sym1 || !Value->Sym1->getAddress()
               || !Value->Sym1->getReferent<gtirb::CodeBlock>()
               || Offset > Interval.getInitializedSize()
               || 4 > Interval.getInitializedSize() - Offset
               || Base > std::numeric_limits<uint64_t>::max() - Offset)
                continue;
            NativeCandidates[Base + Offset].push_back(
                NativeCandidate{&Interval, Offset});
        }
    }

    souffle::Relation *AnalyzerInstructions =
        Program.getRelation("analyzer_indexed_dword_instruction_final");
    if(AnalyzerInstructions)
    {
        for(auto &Tuple : *AnalyzerInstructions)
        {
            gtirb::Addr InstructionAddress;
            uint64_t InstructionSize = 0;
            Tuple >> InstructionAddress >> InstructionSize;
            const uint64_t Instruction =
                static_cast<uint64_t>(InstructionAddress);
            if(InstructionSize == 0 || InstructionSize > 15
               || Instruction
                      > std::numeric_limits<uint64_t>::max() - InstructionSize)
                continue;

            bool CompleteFinalCode = false;
            for(const gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(InstructionAddress))
            {
                if(Block.getAddress() && Block.getSize() != 0
                   && *Block.getAddress() <= InstructionAddress
                   && InstructionAddress + InstructionSize
                          <= *Block.getAddress() + Block.getSize())
                {
                    CompleteFinalCode = true;
                    break;
                }
            }
            if(!CompleteFinalCode)
                continue;

            std::array<uint8_t, 15> Bytes{};
            bool CompleteBytes = true;
            for(uint64_t Index = 0; Index < InstructionSize; ++Index)
            {
                const std::optional<uint64_t> Byte =
                    Reader.read(Instruction + Index, 1);
                if(!Byte)
                {
                    CompleteBytes = false;
                    break;
                }
                Bytes[Index] = static_cast<uint8_t>(*Byte);
            }
            if(!CompleteBytes)
                continue;

            cs_insn *Decoded = nullptr;
            const size_t DecodedCount =
                cs_disasm(Handle, Bytes.data(), InstructionSize,
                          Instruction, 1, &Decoded);
            if(DecodedCount != 1 || !Decoded || !Decoded->detail
               || Decoded->address != Instruction
               || Decoded->size != InstructionSize)
            {
                if(Decoded)
                    cs_free(Decoded, DecodedCount);
                continue;
            }
            const cs_x86 &X86 = Decoded->detail->x86;
            const uint64_t Operand =
                Instruction + X86.encoding.disp_offset;
            bool IndexedDword = X86.encoding.disp_size == 4;
            bool MatchingOperand = false;
            for(uint8_t Index = 0; IndexedDword && Index < X86.op_count;
                ++Index)
            {
                const cs_x86_op &Op = X86.operands[Index];
                if(Op.type == X86_OP_MEM && Op.size == 4
                   && Op.mem.index != X86_REG_INVALID
                   && Op.mem.index != X86_REG_RIZ && Op.mem.scale == 4)
                {
                    MatchingOperand = true;
                    break;
                }
            }
            cs_free(Decoded, DecodedCount);
            if(!IndexedDword || !MatchingOperand)
                continue;

            auto CandidateIt = NativeCandidates.find(Operand);
            if(CandidateIt == NativeCandidates.end())
                continue;
            if(CandidateIt->second.size() != 1)
            {
                Rejected += CandidateIt->second.size();
                continue;
            }
            NativeCandidate Candidate = CandidateIt->second.front();
            auto Expressions = Candidate.Interval->findSymbolicExpressionsAtOffset(
                Candidate.Offset);
            if(Expressions.empty()
               || std::next(Expressions.begin()) != Expressions.end())
            {
                ++Rejected;
                continue;
            }
            auto Expression = Expressions.front();
            const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                &Expression.getSymbolicExpression());
            if(!Value || Value->Scale != 1 || Value->Sym2 != ImageBase
               || !Value->Sym1 || !Value->Sym1->getAddress()
               || !Value->Sym1->getReferent<gtirb::CodeBlock>())
                continue;

            const uint64_t Anchor =
                static_cast<uint64_t>(*Value->Sym1->getAddress());
            uint64_t Target = 0;
            if(Value->Offset >= 0)
            {
                const uint64_t Delta = static_cast<uint64_t>(Value->Offset);
                if(Anchor > std::numeric_limits<uint64_t>::max() - Delta)
                {
                    ++Rejected;
                    continue;
                }
                Target = Anchor + Delta;
            }
            else
            {
                const uint64_t Delta =
                    static_cast<uint64_t>(-(Value->Offset + 1)) + 1;
                if(Anchor < Delta)
                {
                    ++Rejected;
                    continue;
                }
                Target = Anchor - Delta;
            }

            gtirb::ByteInterval *TargetInterval = nullptr;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Target)))
            {
                if(!Block.getAddress() || Block.getSize() == 0)
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                if(Begin > std::numeric_limits<uint64_t>::max() - Block.getSize()
                   || Target < Begin || Target >= Begin + Block.getSize())
                    continue;
                gtirb::ByteInterval *Interval = Block.getByteInterval();
                if(!Interval || !Interval->getAddress())
                {
                    TargetInterval = nullptr;
                    break;
                }
                const uint64_t IntervalBegin =
                    static_cast<uint64_t>(*Interval->getAddress());
                if(Target < IntervalBegin
                   || Target - IntervalBegin >= Interval->getInitializedSize()
                   || (TargetInterval && TargetInterval != Interval))
                {
                    TargetInterval = nullptr;
                    break;
                }
                TargetInterval = Interval;
            }
            gtirb::Symbol *Alias =
                GetOrCreateAlias(Target, TargetInterval);
            if(!Alias || !Alias->getAddress()
               || static_cast<uint64_t>(*Alias->getAddress()) != Target)
            {
                ++Rejected;
                continue;
            }

            const gtirb::SymAttributeSet Attributes = Value->Attributes;
            Candidate.Interval->removeSymbolicExpression(Candidate.Offset);
            Candidate.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
                Candidate.Offset, int64_t{1}, int64_t{0}, Alias, ImageBase,
                Attributes);
            ++Rewritten;
        }
    }
    cs_close(&Handle);
    if(Rewritten != 0 || Rejected != 0)
        std::cerr << "INFO: MASM indexed IMAGEREL data labels: rewritten "
                  << Rewritten << ", rejected " << Rejected << "\n";
}

// Direct PE32 E8/E9 operands are relative displacements, so they do not carry
// base relocations.  If the analyzer decoded the same complete five-byte span
// to the same target, restore an expression omitted by recursive
// symbolization even when interval selection retained that span as data.  A
// call target independently confirmed as an analyzer function entry may also
// need its missing FUN_ alias restored on an existing code block.  An IDA
// procedure target can likewise need its local label before the later function
// inference pass materializes one.  Existing function symbols remain preferred
// for calls; local labels remain preferred for jumps, matching the natural
// distinction between calls and tail branches.
void recoverAnalyzerRel32Operands(gtirb::Context &Context, gtirb::Module &Module,
                                  souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return;

    struct CodeAnchor
    {
        uint64_t NamedAddress;
        gtirb::Symbol *Symbol;
    };
    std::map<std::pair<std::string, uint64_t>, gtirb::Symbol *> Targets;
    std::map<uint64_t, gtirb::Symbol *> AddressTargets;
    std::map<gtirb::UUID, std::vector<CodeAnchor>> CodeAnchorsByReferent;
    std::set<uint64_t> AnalyzerFunctionEntries;
    std::set<uint64_t> IdaProcedureEntries;
    std::set<uint64_t> IdaNoReturnProcedureEntries;
    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple : *Program.getRelation("analyzer_function_entry_final"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        AnalyzerFunctionEntries.insert(static_cast<uint64_t>(Address));
    }
    for(auto &Tuple : *Program.getRelation("analyzer_ida_procedure_candidate"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        IdaProcedureEntries.insert(static_cast<uint64_t>(Address));
    }
    for(auto &Tuple : *Program.getRelation("analyzer_ida_noreturn_procedure_final"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        IdaNoReturnProcedureEntries.insert(static_cast<uint64_t>(Address));
    }
    for(auto &Tuple :
        *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0
           && Begin <= std::numeric_limits<uint64_t>::max() - Size)
        {
            auto [It, Inserted] = AnalyzerInstructions.emplace(Begin, Size);
            if(!Inserted && It->second != Size)
                It->second = 0;
        }
    }
    const std::regex LocalPattern(R"(^\.L_([0-9a-fA-F]+)$)");
    const std::regex FunctionPattern(R"(^FUN_([0-9a-fA-F]+)$)");
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        auto *Block = Symbol.getReferent<gtirb::CodeBlock>();
        if(!Block || !Block->getAddress())
            continue;
        std::smatch Match;
        const std::string Name = Symbol.getName();
        if(std::regex_match(Name, Match, LocalPattern))
        {
            const uint64_t NamedAddress =
                std::stoull(Match[1].str(), nullptr, 16);
            Targets.emplace(std::make_pair("jump", NamedAddress), &Symbol);
            AddressTargets.emplace(NamedAddress, &Symbol);
            if(!Symbol.getAtEnd())
                CodeAnchorsByReferent[Block->getUUID()].push_back(
                    {NamedAddress, &Symbol});
        }
        else if(std::regex_match(Name, Match, FunctionPattern))
        {
            const uint64_t NamedAddress =
                std::stoull(Match[1].str(), nullptr, 16);
            Targets.emplace(std::make_pair("call", NamedAddress), &Symbol);
            AddressTargets.emplace(NamedAddress, &Symbol);
            if(!Symbol.getAtEnd())
                CodeAnchorsByReferent[Block->getUUID()].push_back(
                    {NamedAddress, &Symbol});
        }
    }
    for(auto &[Referent, Anchors] : CodeAnchorsByReferent)
    {
        (void)Referent;
        std::sort(Anchors.begin(), Anchors.end(),
                  [](const CodeAnchor &Left, const CodeAnchor &Right) {
                      return std::tie(Left.NamedAddress,
                                      Left.Symbol->getName())
                           < std::tie(Right.NamedAddress,
                                      Right.Symbol->getName());
                  });
    }

    std::set<uint64_t> Existing;
    for(const gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        if(!ByteInterval.getAddress())
            continue;
        for(auto Expression : ByteInterval.symbolic_expressions())
            Existing.insert(static_cast<uint64_t>(*ByteInterval.getAddress())
                            + Expression.getOffset());
    }

    struct Candidate
    {
        uint64_t Target;
        bool AnalyzerConfirmed;
        bool IdaConfirmed;
    };
    using CandidateKey = std::pair<uint64_t, std::string>;
    std::map<CandidateKey, Candidate> Candidates;
    std::set<CandidateKey> ConflictingCandidates;
    const auto AddCandidate = [&](CandidateKey Key, uint64_t Target,
                                  bool AnalyzerConfirmed,
                                  bool IdaConfirmed) {
        auto [It, Inserted] = Candidates.emplace(
            Key, Candidate{Target, AnalyzerConfirmed, IdaConfirmed});
        if(!Inserted)
        {
            if(It->second.Target != Target)
                ConflictingCandidates.insert(std::move(Key));
            else
            {
                It->second.AnalyzerConfirmed |= AnalyzerConfirmed;
                It->second.IdaConfirmed |= IdaConfirmed;
            }
        }
    };
    for(auto &Tuple : *Program.getRelation("analyzer_rel32_operand_final"))
    {
        gtirb::Addr Address, Target;
        std::string Kind;
        Tuple >> Address >> Target >> Kind;
        AddCandidate(
            std::make_pair(static_cast<uint64_t>(Address), std::move(Kind)),
            static_cast<uint64_t>(Target), true, false);
    }

    ModuleByteReader Reader(Module);
    for(auto &Tuple : *Program.getRelation("analyzer_ida_rel32_instruction_final"))
    {
        gtirb::Addr Instruction;
        uint64_t Size;
        Tuple >> Instruction >> Size;
        if(Size != 5)
            continue;
        const uint64_t InstructionAddress = static_cast<uint64_t>(Instruction);
        const auto Encoded = Reader.read(InstructionAddress, 5);
        if(!Encoded)
            continue;
        const uint8_t Opcode = static_cast<uint8_t>(*Encoded & 0xff);
        if(Opcode != 0xe8 && Opcode != 0xe9)
            continue;
        const int32_t Displacement =
            static_cast<int32_t>(static_cast<uint32_t>((*Encoded >> 8) & 0xffffffff));
        const int64_t DecodedTarget =
            static_cast<int64_t>(InstructionAddress) + 5 + Displacement;
        if(DecodedTarget < 0)
            continue;
        AddCandidate(
            std::make_pair(InstructionAddress + 1,
                           Opcode == 0xe8 ? std::string("call") : std::string("jump")),
            static_cast<uint64_t>(DecodedTarget), false, true);
    }

    std::map<uint64_t, size_t> MissingCallTargets;
    for(const auto &[Key, Item] : Candidates)
    {
        if(ConflictingCandidates.count(Key) == 0 && Key.second == "call"
           && Existing.count(Key.first) == 0)
            ++MissingCallTargets[Item.Target];
    }

    size_t Recovered = 0;
    size_t SynthesizedFunctions = 0;
    size_t SynthesizedIdaProcedures = 0;
    size_t SynthesizedJumpTargets = 0;
    size_t ContainingTargetAnchors = 0;
    size_t ConflictingCandidateCount = 0;
    for(const auto &[Key, Item] : Candidates)
    {
        if(ConflictingCandidates.count(Key) != 0)
        {
            ++ConflictingCandidateCount;
            continue;
        }
        const uint64_t TargetAddress = Item.Target;
        const gtirb::Addr Address(Key.first);
        const gtirb::Addr Target(TargetAddress);
        const std::string &Kind = Key.second;
        if(Existing.count(static_cast<uint64_t>(Address)) != 0
           || static_cast<uint64_t>(Address) == 0)
            continue;

        const gtirb::Addr Instruction = Address - 1;
        bool CompleteCodeInstruction = false;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksOn(Instruction))
        {
            if(Block.getAddress()
               && *Block.getAddress() <= Instruction
               && Instruction + 5 <= *Block.getAddress() + Block.getSize())
            {
                CompleteCodeInstruction = true;
                break;
            }
        }
        bool CompleteDataInstruction = false;
        if(!CompleteCodeInstruction)
        {
            for(gtirb::DataBlock &Block : Module.findDataBlocksOn(Instruction))
            {
                if(Block.getAddress()
                   && *Block.getAddress() <= Instruction
                   && Instruction + 5 <= *Block.getAddress() + Block.getSize())
                {
                    CompleteDataInstruction = true;
                    break;
                }
            }
        }
        if(!CompleteCodeInstruction && !CompleteDataInstruction)
            continue;

        // Do not reject an IDA-only rel32 merely because its owner is still a
        // DataBlock at this point. recoverValidatedIdaCollapsedFunctions runs
        // later and deliberately uses these expressions as native evidence
        // before atomically retyping a validated instruction lattice. An early
        // rejection strands those proven calls as raw bytes and changes their
        // target after a layout shift.

        auto Intervals = Module.findByteIntervalsOn(Address);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || Address + 4 > *ByteInterval.getAddress() + ByteInterval.getSize())
            continue;

        auto TargetIt = Targets.find({Kind, TargetAddress});
        gtirb::Symbol *TargetSymbol = nullptr;
        int64_t TargetAddend = 0;
        if(TargetIt != Targets.end())
            TargetSymbol = TargetIt->second;
        else if(Kind == "call" && AnalyzerFunctionEntries.count(TargetAddress) != 0
                && (AddressTargets.count(TargetAddress) == 0
                    || MissingCallTargets[TargetAddress] > 1))
        {
            for(gtirb::CodeBlock &Block : Module.findCodeBlocksOn(Target))
            {
                if(!Block.getAddress() || *Block.getAddress() != Target)
                    continue;
                std::ostringstream Name;
                Name << "FUN_" << std::hex << TargetAddress;
                if(!Module.findSymbols(Name.str()))
                {
                    TargetSymbol = Module.addSymbol(Context, Target, Name.str());
                    TargetSymbol->setReferent(&Block);
                    Targets.emplace(std::make_pair("call", TargetAddress), TargetSymbol);
                    AddressTargets.emplace(TargetAddress, TargetSymbol);
                    ++SynthesizedFunctions;
                }
                break;
            }
        }
        else if(Kind == "call" && IdaProcedureEntries.count(TargetAddress) != 0
                && IdaNoReturnProcedureEntries.count(TargetAddress) == 0)
        {
            for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(Target))
            {
                if(!Block.getAddress() || *Block.getAddress() != Target)
                {
                    continue;
                }
                std::ostringstream Name;
                Name << ".L_" << std::hex << TargetAddress;
                TargetSymbol = findSymbol(Module, Target, Name.str());
                if(!TargetSymbol)
                {
                    TargetSymbol = Module.addSymbol(Context, Target, Name.str());
                    TargetSymbol->setReferent(&Block);
                    ++SynthesizedIdaProcedures;
                }
                Targets.emplace(std::make_pair("call", TargetAddress), TargetSymbol);
                AddressTargets.emplace(TargetAddress, TargetSymbol);
                break;
            }
        }
        else if(Kind == "jump")
        {
            // A direct E9 target may acquire its natural local label only in
            // the later function-inference pass.  When the analyzer and the
            // encoded displacement agree and block selection already retained
            // a code block beginning exactly at the target, materialize that
            // label now so the rel32 expression is not lost merely because of
            // pass ordering.
            const uint64_t InstructionAddress = static_cast<uint64_t>(Address) - 1;
            const auto Encoded = Reader.read(InstructionAddress, 5);
            if(Encoded && static_cast<uint8_t>(*Encoded & 0xff) == 0xe9)
            {
                const int32_t Displacement = static_cast<int32_t>(
                    static_cast<uint32_t>((*Encoded >> 8) & 0xffffffff));
                const int64_t DecodedTarget =
                    static_cast<int64_t>(InstructionAddress) + 5 + Displacement;
                if(DecodedTarget == static_cast<int64_t>(TargetAddress))
                {
                    for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(Target))
                    {
                        if(!Block.getAddress() || *Block.getAddress() != Target)
                            continue;
                        std::ostringstream Name;
                        Name << ".L_" << std::hex << TargetAddress;
                        TargetSymbol = findSymbol(Module, Target, Name.str());
                        if(!TargetSymbol)
                        {
                            TargetSymbol = Module.addSymbol(Context, Target, Name.str());
                            TargetSymbol->setReferent(&Block);
                            ++SynthesizedJumpTargets;
                        }
                        Targets.emplace(std::make_pair("jump", TargetAddress), TargetSymbol);
                        AddressTargets.emplace(TargetAddress, TargetSymbol);
                        break;
                    }
                }
            }
        }
        if(!TargetSymbol)
        {
            if(auto AnyTarget = AddressTargets.find(TargetAddress);
               AnyTarget != AddressTargets.end())
                TargetSymbol = AnyTarget->second;
        }
        if(!TargetSymbol && CompleteCodeInstruction && Item.IdaConfirmed
           && IdaProcedureEntries.count(TargetAddress) != 0)
        {
            const auto TargetInstruction =
                AnalyzerInstructions.find(TargetAddress);
            if(TargetInstruction != AnalyzerInstructions.end()
               && TargetInstruction->second != 0)
            {
                gtirb::CodeBlock *Owner = nullptr;
                for(gtirb::CodeBlock &Block :
                    Module.findCodeBlocksOn(Target))
                {
                    if(!Block.getAddress() || Block.getSize() == 0)
                        continue;
                    const uint64_t Begin =
                        static_cast<uint64_t>(*Block.getAddress());
                    if(Begin > TargetAddress
                       || TargetAddress - Begin > Block.getSize()
                       || TargetInstruction->second
                              > Block.getSize() - (TargetAddress - Begin))
                        continue;
                    if(Owner && Owner != &Block)
                    {
                        Owner = nullptr;
                        break;
                    }
                    Owner = &Block;
                }
                if(Owner)
                {
                    auto Anchors = CodeAnchorsByReferent.find(Owner->getUUID());
                    if(Anchors != CodeAnchorsByReferent.end())
                    {
                        const CodeAnchor *Best = nullptr;
                        for(const CodeAnchor &Anchor : Anchors->second)
                        {
                            if(Anchor.NamedAddress <= TargetAddress
                               && (!Best
                                   || Best->NamedAddress
                                          < Anchor.NamedAddress))
                                Best = &Anchor;
                        }
                        if(Best
                           && TargetAddress - Best->NamedAddress
                                  <= static_cast<uint64_t>(
                                      std::numeric_limits<int64_t>::max()))
                        {
                            TargetSymbol = Best->Symbol;
                            TargetAddend = static_cast<int64_t>(
                                TargetAddress - Best->NamedAddress);
                            ++ContainingTargetAnchors;
                        }
                    }
                }
            }
        }
        if(!TargetSymbol)
            continue;
        const uint64_t Offset = static_cast<uint64_t>(Address - *ByteInterval.getAddress());
        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
            Offset, TargetAddend, TargetSymbol, gtirb::SymAttributeSet{});
        if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] = 4;
        Existing.insert(static_cast<uint64_t>(Address));
        ++Recovered;
    }
    if(Recovered != 0 || ConflictingCandidateCount != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " analyzer-confirmed rel32 operands and synthesized "
                  << SynthesizedFunctions << " analyzer-confirmed function symbols from "
                  << AnalyzerFunctionEntries.size() << " entries and "
                  << SynthesizedIdaProcedures << " IDA procedure labels and "
                  << SynthesizedJumpTargets << " direct-jump labels; "
                  << ContainingTargetAnchors
                  << " containing code anchors and "
                  << ConflictingCandidateCount << " conflicting candidates\n";
}

// Restore PE32 loader-relocated pointers which were left raw after block
// selection.  This post-pass is intentionally conservative: it never changes
// blocks, never replaces an existing expression, and only uses an unambiguous
// address-named local label whose referent contains the raw HIGHLOW target.
// Interior and section-tail targets are represented as label+offset without
// splitting blocks.
void recoverPeHighlowExpressions(gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return;
    }

    struct LocalLabel
    {
        uint64_t Address;
        gtirb::Symbol *Label;
    };
    std::map<gtirb::UUID, std::vector<LocalLabel>> LocalLabelsByReferent;
    std::map<std::string, std::vector<LocalLabel>> LocalLabelsBySection;
    std::map<uint64_t, gtirb::Symbol *> ExactDynamicMethodAnchors;
    // TDmt anchors carry a suffix so they remain distinguishable from the
    // ordinary local labels emitted by code recovery.  They are nevertheless
    // exact numeric anchors and must participate in late HIGHLOW recovery.
    const std::regex LocalLabelPattern(
        R"(^\.L_([0-9a-fA-F]+)(_delphi_dmt(_[0-9]+)?)?$)");
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        std::smatch Match;
        const std::string Name = Symbol.getName();
        if(!std::regex_match(Name, Match, LocalLabelPattern) || !Symbol.getAddress())
        {
            continue;
        }
        const uint64_t NamedAddress = std::stoull(Match[1].str(), nullptr, 16);
        std::optional<gtirb::UUID> Referent;
        if(const gtirb::CodeBlock *Block = Symbol.getReferent<gtirb::CodeBlock>())
        {
            Referent = Block->getUUID();
        }
        else if(const gtirb::DataBlock *Data = Symbol.getReferent<gtirb::DataBlock>())
        {
            Referent = Data->getUUID();
        }
        if(!Referent)
        {
            continue;
        }
        if(!Symbol.getAtEnd()
           && NamedAddress == static_cast<uint64_t>(*Symbol.getAddress())
           && Match.size() > 2 && Match[2].matched)
        {
            ExactDynamicMethodAnchors.emplace(NamedAddress, &Symbol);
        }
        LocalLabelsByReferent[*Referent].push_back(LocalLabel{NamedAddress, &Symbol});
        for(const gtirb::Section &Section : Module.findSectionsOn(gtirb::Addr(NamedAddress)))
        {
            LocalLabelsBySection[Section.getName()].push_back(
                LocalLabel{NamedAddress, &Symbol});
        }
    }
    for(auto &[Section, Labels] : LocalLabelsBySection)
    {
        std::sort(Labels.begin(), Labels.end(),
                  [](const LocalLabel &Left, const LocalLabel &Right) {
                      if(Left.Address != Right.Address)
                      {
                          return Left.Address < Right.Address;
                      }
                      return Left.Label->getName() < Right.Label->getName();
                  });
    }

    struct SectionExtent
    {
        const gtirb::Section *Section;
        uint64_t Begin;
        uint64_t End;
    };
    std::vector<SectionExtent> SectionExtents;
    for(const gtirb::Section &Section : Module.sections())
    {
        std::optional<uint64_t> Begin;
        uint64_t End = 0;
        for(const gtirb::ByteInterval &Interval : Section.byte_intervals())
        {
            if(!Interval.getAddress() || Interval.getSize() == 0)
            {
                continue;
            }
            const uint64_t IntervalBegin = static_cast<uint64_t>(*Interval.getAddress());
            const uint64_t IntervalEnd = IntervalBegin + Interval.getSize();
            Begin = Begin ? std::min(*Begin, IntervalBegin) : IntervalBegin;
            End = std::max(End, IntervalEnd);
        }
        if(Begin)
        {
            SectionExtents.push_back(SectionExtent{&Section, *Begin, End});
        }
    }
    std::sort(SectionExtents.begin(), SectionExtents.end(),
              [](const SectionExtent &Left, const SectionExtent &Right) {
                  return Left.Begin < Right.Begin;
              });

    const auto *Relocations = Module.getAuxData<gtirb::schema::Relocations>();
    if(!Relocations)
    {
        return;
    }

    const ModuleByteReader Reader(Module);
    std::set<uint64_t> ExistingExpressionAddresses;
    for(const gtirb::ByteInterval &ByteInterval : Module.byte_intervals())
    {
        if(!ByteInterval.getAddress())
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*ByteInterval.getAddress());
        for(auto Expression : ByteInterval.symbolic_expressions())
        {
            ExistingExpressionAddresses.insert(Begin + Expression.getOffset());
        }
    }

    struct PendingExpression
    {
        uint64_t Address;
        uint64_t Target;
        bool ReplaceExisting;
    };
    std::vector<PendingExpression> PendingExpressions;
    std::set<uint64_t> PendingTargets;
    for(const auto &[RawAddress, Type, Name, Addend, SymbolIndex, Section, RelType] :
        *Relocations)
    {
        if(Type != "HIGHLOW")
        {
            continue;
        }
        const auto Target = Reader.read(RawAddress, 4);
        if(!Target)
        {
            continue;
        }
        const bool HasExistingExpression =
            ExistingExpressionAddresses.count(RawAddress) != 0;
        const bool HasExactDynamicMethodAnchor =
            ExactDynamicMethodAnchors.count(*Target) != 0;
        if(HasExistingExpression && !HasExactDynamicMethodAnchor)
        {
            continue;
        }
        PendingExpressions.push_back(PendingExpression{
            RawAddress, *Target,
            HasExistingExpression && HasExactDynamicMethodAnchor});
        PendingTargets.insert(*Target);
    }

    // Resolve each target against the final block that actually contains it.
    // This is both more direct and more robust than a global interval sweep:
    // GTIRB can contain many unrelated overlapping candidate ranges, whereas
    // the selected final block and its attached local label are unambiguous.
    struct ResolvedLabel
    {
        uint64_t Address;
        uint64_t BlockSize;
        gtirb::Symbol *Label;
    };
    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
    const char *ImageBaseName =
        Module.getISA() == gtirb::ISA::IA32 ? "___ImageBase" : "__ImageBase";
    gtirb::Symbol *ImageBaseSymbol = findFirstSymbol(Module, ImageBaseName);
    std::map<uint64_t, ResolvedLabel> TargetLabels;
    for(uint64_t Target : PendingTargets)
    {
        std::vector<ResolvedLabel> Candidates;
        if(auto Anchor = ExactDynamicMethodAnchors.find(Target);
           Anchor != ExactDynamicMethodAnchors.end())
        {
            Candidates.push_back(ResolvedLabel{Target, 0, Anchor->second});
        }
        // A HIGHLOW field whose stored value is exactly the preferred image
        // base refers to the linker-defined ImageBase proxy, not to a local
        // block in the DOS header.  It has no block referent, so resolve it
        // explicitly before the ordinary local-label search.
        if(Target == ImageBase)
        {
            Candidates.push_back(ResolvedLabel{ImageBase, 0, ImageBaseSymbol});
        }
        auto CollectCandidates = [&](const auto &Blocks) {
            for(auto &Block : Blocks)
            {
                if(!Block.getAddress() || Block.getSize() == 0
                   || Target < static_cast<uint64_t>(*Block.getAddress())
                   || Target >= static_cast<uint64_t>(*Block.getAddress()) + Block.getSize())
                {
                    continue;
                }
                auto Labels = LocalLabelsByReferent.find(Block.getUUID());
                if(Labels == LocalLabelsByReferent.end())
                {
                    continue;
                }
                for(const LocalLabel &Label : Labels->second)
                {
                    if(Label.Address <= Target)
                    {
                        Candidates.push_back(
                            ResolvedLabel{Label.Address, Block.getSize(), Label.Label});
                    }
                }
            }
        };
        CollectCandidates(Module.findCodeBlocksOn(gtirb::Addr(Target)));
        CollectCandidates(Module.findDataBlocksOn(gtirb::Addr(Target)));
        if(Candidates.empty())
        {
            // A numeric local label may intentionally be attached to an
            // earlier block and used as an anchor for a positive addend.  If
            // no label belongs to the target's final block, use the nearest
            // preceding numeric label in the same loaded section.
            for(const gtirb::Section &Section :
                Module.findSectionsOn(gtirb::Addr(Target)))
            {
                auto Labels = LocalLabelsBySection.find(Section.getName());
                if(Labels == LocalLabelsBySection.end())
                {
                    continue;
                }
                auto Label = std::upper_bound(
                    Labels->second.begin(), Labels->second.end(), Target,
                    [](uint64_t Address, const LocalLabel &Item) {
                        return Address < Item.Address;
                    });
                if(Label != Labels->second.begin())
                {
                    --Label;
                    Candidates.push_back(
                        ResolvedLabel{Label->Address, 0, Label->Label});
                }
            }
        }
        if(Candidates.empty())
        {
            // The PE loader reserves section extents at SectionAlignment, but
            // GTIRB represents only the explicit virtual size.  A relocation
            // may therefore target zero-filled writable storage after the
            // final byte interval and before the next section.  Anchor that
            // address at the nearest local label from the preceding writable,
            // non-executable section.
            auto NextSection = std::upper_bound(
                SectionExtents.begin(), SectionExtents.end(), Target,
                [](uint64_t Address, const SectionExtent &Extent) {
                    return Address < Extent.Begin;
                });
            if(NextSection == SectionExtents.begin())
            {
                continue;
            }
            const SectionExtent &PreviousSection = *std::prev(NextSection);
            if(Target < PreviousSection.End
               || (NextSection != SectionExtents.end() && Target >= NextSection->Begin)
               || !PreviousSection.Section->isFlagSet(gtirb::SectionFlag::Writable)
               || PreviousSection.Section->isFlagSet(gtirb::SectionFlag::Executable))
            {
                continue;
            }
            auto Labels = LocalLabelsBySection.find(PreviousSection.Section->getName());
            if(Labels == LocalLabelsBySection.end())
            {
                continue;
            }
            auto Label = std::upper_bound(
                Labels->second.begin(), Labels->second.end(), Target,
                [](uint64_t Address, const LocalLabel &Item) {
                    return Address < Item.Address;
                });
            if(Label == Labels->second.begin())
            {
                continue;
            }
            --Label;
            Candidates.push_back(ResolvedLabel{Label->Address, 0, Label->Label});
        }
        std::sort(Candidates.begin(), Candidates.end(),
                  [Target](const ResolvedLabel &Left,
                           const ResolvedLabel &Right) {
                      const bool LeftExact = Left.Address == Target;
                      const bool RightExact = Right.Address == Target;
                      if(LeftExact != RightExact)
                      {
                          return LeftExact;
                      }
                      if(Left.BlockSize != Right.BlockSize)
                      {
                          return Left.BlockSize < Right.BlockSize;
                      }
                      if(Left.Address != Right.Address)
                      {
                          return Left.Address > Right.Address;
                      }
                      return Left.Label->getName() < Right.Label->getName();
                  });
        TargetLabels.emplace(Target, Candidates.front());
    }

    size_t Recovered = 0;
    size_t ReanchoredDynamicMethods = 0;
    for(const PendingExpression &Pending : PendingExpressions)
    {
        if(ExistingExpressionAddresses.count(Pending.Address) != 0
           && !Pending.ReplaceExisting)
        {
            continue;
        }
        auto TargetLabel = TargetLabels.find(Pending.Target);
        if(TargetLabel == TargetLabels.end())
        {
            continue;
        }
        const ResolvedLabel &Label = TargetLabel->second;
        const uint64_t TargetOffset = Pending.Target - Label.Address;
        const gtirb::Addr Address(Pending.Address);

        auto Intervals = Module.findByteIntervalsOn(Address);
        if(Intervals.empty())
        {
            continue;
        }
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || Address + 4 > *ByteInterval.getAddress() + ByteInterval.getSize())
        {
            continue;
        }
        const uint64_t Offset = static_cast<uint64_t>(Address - *ByteInterval.getAddress());
        gtirb::SymAttributeSet Attributes;
        if(Pending.ReplaceExisting)
        {
            size_t ExpressionCount = 0;
            for(auto Expression :
                ByteInterval.findSymbolicExpressionsAtOffset(Offset))
            {
                ++ExpressionCount;
                Attributes = std::visit(
                    [](const auto &Value) { return Value.Attributes; },
                    Expression.getSymbolicExpression());
            }
            if(ExpressionCount != 1)
            {
                continue;
            }
            ByteInterval.removeSymbolicExpression(Offset);
        }
        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
            Offset, static_cast<int64_t>(TargetOffset), Label.Label,
            Attributes);
        if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
        {
            (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] = 4;
        }
        ExistingExpressionAddresses.insert(Pending.Address);
        if(Pending.ReplaceExisting)
            ++ReanchoredDynamicMethods;
        else
            ++Recovered;
    }
    if(Recovered != 0)
    {
        std::cerr << "INFO: Recovered " << Recovered
                  << " PE HIGHLOW symbolic expressions from local label ranges\n";
    }
    if(ReanchoredDynamicMethods != 0)
    {
        std::cerr << "INFO: Reanchored " << ReanchoredDynamicMethods
                  << " late PE HIGHLOW expressions to exact Delphi "
                     "dynamic-method tables\n";
    }
}

// Create DataObjects for labeled objects in the BSS sections, without adding
// data to the ImageByteMap.

void buildBSS(gtirb::Context &context, gtirb::Module &module, souffle::SouffleProgram &Program)
{
    auto bssData = convertSortedRelation<std::set<gtirb::Addr>>("bss_data", Program);
    for(auto &output : *Program.getRelation("bss_section"))
    {
        std::string sectionName;
        output >> sectionName;
        const auto bss_sections = module.findSections(sectionName);
        for(const auto &bss_section : bss_sections)
        {
            // for each bss section we divide in data objects according to the bss_data markers that
            // fall within the range of the section
            auto beginning = bssData.lower_bound(bss_section.getAddress().value());
            // end points to the address at the end of the bss section
            auto end = bssData.lower_bound(*addressLimit(bss_section));
            for(auto i = beginning; i != end; ++i)
            {
                auto next = i;
                next++;
                if(auto it = module.findByteIntervalsOn(*i); !it.empty())
                {
                    gtirb::ByteInterval &byteInterval = *it.begin();
                    uint64_t blockOffset = *i - byteInterval.getAddress().value();
                    byteInterval.addBlock<gtirb::DataBlock>(context, blockOffset,
                                                            static_cast<uint64_t>(*next - *i));
                }
            }
        }
    }
}

void buildDataBlocks(gtirb::Context &Context, gtirb::Module &Module,
                     souffle::SouffleProgram &Program)
{
    auto SymbolicExprs = convertSortedRelation<VectorByEA<SymbolicExpr>>("symbolic_expr", Program);
    auto SymbolMinusSymbol = convertSortedRelation<VectorByEA<SymExprSymbolMinusSymbol>>(
        "symbolic_expr_symbol_minus_symbol", Program);
    auto AnalyzerImageBaseOffsets =
        convertSortedRelation<VectorByEA<SymExprSymbolMinusSymbol>>(
            "analyzer_image_base_offset_symbolic_expr", Program);
    auto AnalyzerPeMetadataImageBaseOffsets =
        convertSortedRelation<VectorByEA<SymExprSymbolMinusSymbol>>(
            "analyzer_pe_metadata_image_base_offset_symbolic_expr", Program);
    AnalyzerImageBaseOffsets.insert(AnalyzerPeMetadataImageBaseOffsets.begin(),
                                    AnalyzerPeMetadataImageBaseOffsets.end());
    auto AnalyzerOptionalPeImageBaseOffsets =
        convertSortedRelation<VectorByEA<SymExprSymbolMinusSymbol>>(
            "analyzer_optional_pe_image_base_offset_symbolic_expr", Program);
    AnalyzerImageBaseOffsets.insert(AnalyzerOptionalPeImageBaseOffsets.begin(),
                                    AnalyzerOptionalPeImageBaseOffsets.end());
    auto PeRuntimeFunctionExpressions =
        convertSortedRelation<VectorByEA<SymExprSymbolMinusSymbol>>(
            "pe_runtime_function_symbolic_expr", Program);
    auto AnalyzerDelayImportAbsolute = convertSortedRelation<VectorByEA<SymbolicExpr>>(
        "analyzer_delay_import_absolute_symbolic_expr", Program);
    auto AnalyzerDir64DefinedData = convertSortedRelation<VectorByEA<SymbolicExpr>>(
        "analyzer_dir64_defined_data_symbolic_expr", Program);
    AnalyzerDelayImportAbsolute.insert(AnalyzerDir64DefinedData.begin(),
                                       AnalyzerDir64DefinedData.end());
    auto PeReadonlyContiguousDir64Code = convertSortedRelation<VectorByEA<SymbolicExpr>>(
        "pe_readonly_contiguous_dir64_code_symbolic_expr", Program);
    auto PeIa32TlsExpressions =
        convertSortedRelation<VectorByEA<SymbolicExpr>>("pe_ia32_tls_symbolic_expr", Program);

    auto DataStrings = convertSortedRelation<VectorByEA<StringDataObject>>("string", Program);
    auto SymbolSpecialTypes =
        convertSortedRelation<VectorByEA<SymbolSpecialType>>("symbol_special_encoding", Program);
    auto DataBoundary =
        convertSortedRelation<std::set<gtirb::Addr>>("data_object_boundary", Program);
    auto SymbolicExprAttributes = convertSortedRelation<VectorByEA<SymbolicExprAttribute>>(
        "symbolic_expr_attribute", Program);

    std::map<gtirb::UUID, std::string> TypesTable;

    std::map<gtirb::Offset, uint64_t> SymbolicSizes;

    for(auto &Output : *Program.getRelation("initialized_data_segment"))
    {
        gtirb::Addr Begin, End;
        Output >> Begin >> End;
        // we don't create data blocks that exceed the data segment
        DataBoundary.insert(End);
        for(auto CurrentAddr = Begin; CurrentAddr < End;
            /*incremented in each case*/)
        {
            gtirb::DataBlock *DataBlock = nullptr;
            if(auto It = Module.findByteIntervalsOn(CurrentAddr); !It.empty())
            {
                if(gtirb::ByteInterval &ByteInterval = *It.begin(); ByteInterval.getAddress())
                {
                    // do not cross byte intervals.
                    DataBoundary.insert(*ByteInterval.getAddress() + ByteInterval.getSize());
                    uint64_t blockOffset = CurrentAddr - *ByteInterval.getAddress();
                    gtirb::Offset Offset = gtirb::Offset(ByteInterval.getUUID(), blockOffset);

                    // symbolic expression created from relocation
                    if(const auto SymExpr = SymbolicExprs.find(CurrentAddr);
                       SymExpr != SymbolicExprs.end())
                    {
                        DataBlock = gtirb::DataBlock::Create(Context, SymExpr->Size);
                        gtirb::Symbol *foundSymbol = findFirstSymbol(Module, SymExpr->Symbol);
                        gtirb::SymAttributeSet Attributes =
                            buildSymbolicExpressionAttributes(CurrentAddr, SymbolicExprAttributes);

                        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
                            blockOffset, SymExpr->Addend, foundSymbol, Attributes);
                        SymbolicSizes[Offset] = SymExpr->Size;
                    }
                    else if(const auto SymExprSymMinusSym = SymbolMinusSymbol.find(CurrentAddr);
                            SymExprSymMinusSym != SymbolMinusSymbol.end())
                    {
                        DataBlock = gtirb::DataBlock::Create(Context, SymExprSymMinusSym->Size);
                        gtirb::Symbol *Sym1 = findFirstSymbol(Module, SymExprSymMinusSym->Symbol1);
                        gtirb::Symbol *Sym2 = findFirstSymbol(Module, SymExprSymMinusSym->Symbol2);
                        gtirb::SymAttributeSet Attributes =
                            buildSymbolicExpressionAttributes(CurrentAddr, SymbolicExprAttributes);

                        ByteInterval.addSymbolicExpression<gtirb::SymAddrAddr>(
                            blockOffset, static_cast<int64_t>(SymExprSymMinusSym->Scale),
                            SymExprSymMinusSym->Offset, Sym2, Sym1, Attributes);
                        SymbolicSizes[Offset] = SymExprSymMinusSym->Size;
                    }
                    // string
                    else if(const auto S = DataStrings.find(CurrentAddr); S != DataStrings.end())
                    {
                        uint64_t StringSize = S->End - CurrentAddr;
                        if(Module.getFileFormat() == gtirb::FileFormat::PE
                           && Module.getISA() == gtirb::ISA::IA32)
                        {
                            const uint64_t AlignedSize = ((StringSize + 3) / 4) * 4;
                            const auto NextBoundary = DataBoundary.lower_bound(CurrentAddr + 1);
                            const uint64_t MaxSize =
                                NextBoundary == DataBoundary.end()
                                    ? StringSize
                                    : static_cast<uint64_t>(*NextBoundary - CurrentAddr);
                            if(AlignedSize > StringSize && AlignedSize <= MaxSize
                               && blockOffset + AlignedSize <= ByteInterval.getSize())
                            {
                                const unsigned char *Bytes =
                                    ByteInterval.rawBytes<const unsigned char>();
                                bool AllZero = true;
                                for(uint64_t I = StringSize; I < AlignedSize; ++I)
                                {
                                    if(Bytes[blockOffset + I] != 0)
                                    {
                                        AllZero = false;
                                        break;
                                    }
                                }
                                if(AllZero)
                                {
                                    StringSize = AlignedSize;
                                }
                            }
                        }
                        DataBlock = gtirb::DataBlock::Create(Context, StringSize);
                        TypesTable[DataBlock->getUUID()] = S->Encoding;
                    }
                    else
                    {
                        // Accumulate region with no symbols into a single DataBlock.
                        auto NextDataObject = DataBoundary.lower_bound(CurrentAddr + 1);
                        DataBlock =
                            gtirb::DataBlock::Create(Context, *NextDataObject - CurrentAddr);
                    }
                    // symbol special types
                    const auto specialType = SymbolSpecialTypes.find(CurrentAddr);
                    if(specialType != SymbolSpecialTypes.end())
                        TypesTable[DataBlock->getUUID()] = specialType->Type;
                    ByteInterval.addBlock(blockOffset, DataBlock);
                    CurrentAddr += DataBlock->getSize();
                }
            }
            else
            {
                std::cerr << "ByteInterval at address " << CurrentAddr << " not found" << std::endl;
                exit(1);
            }
        }
    }

    // DataBlocks may contain several PE descriptor fields.  The normal loop
    // above creates symbolic expressions at block starts, but a typed RVA can
    // begin inside a larger descriptor block.  Materialize only the trusted
    // analyzer ImageBaseOffset32 expressions that were not already emitted;
    // do not split the descriptor merely to make the expression reachable.
    for(const auto &SymExpr : AnalyzerImageBaseOffsets)
    {
        if(auto Intervals = Module.findByteIntervalsOn(SymExpr.EA); !Intervals.empty())
        {
            gtirb::ByteInterval &ByteInterval = *Intervals.begin();
            if(auto Base = ByteInterval.getAddress())
            {
                uint64_t BlockOffset = SymExpr.EA - *Base;
                if(ByteInterval.findSymbolicExpressionsAtOffset(BlockOffset).empty())
                {
                    gtirb::Symbol *Sym1 = findFirstSymbol(Module, SymExpr.Symbol1);
                    gtirb::Symbol *Sym2 = findFirstSymbol(Module, SymExpr.Symbol2);
                    gtirb::SymAttributeSet Attributes =
                        buildSymbolicExpressionAttributes(SymExpr.EA, SymbolicExprAttributes);
                    ByteInterval.addSymbolicExpression<gtirb::SymAddrAddr>(
                        BlockOffset, static_cast<int64_t>(SymExpr.Scale), SymExpr.Offset, Sym2,
                        Sym1, Attributes);
                    gtirb::Offset ExpressionOffset(ByteInterval.getUUID(), BlockOffset);
                    SymbolicSizes[ExpressionOffset] = SymExpr.Size;
                }
            }
        }
    }
    for(const auto &SymExpr : PeRuntimeFunctionExpressions)
    {
        if(auto Intervals = Module.findByteIntervalsOn(SymExpr.EA); !Intervals.empty())
        {
            gtirb::ByteInterval &ByteInterval = *Intervals.begin();
            if(auto Base = ByteInterval.getAddress())
            {
                uint64_t BlockOffset = SymExpr.EA - *Base;
                if(ByteInterval.findSymbolicExpressionsAtOffset(BlockOffset).empty())
                {
                    gtirb::Symbol *Sym1 = findFirstSymbol(Module, SymExpr.Symbol1);
                    gtirb::Symbol *Sym2 = findFirstSymbol(Module, SymExpr.Symbol2);
                    gtirb::SymAttributeSet Attributes =
                        buildSymbolicExpressionAttributes(SymExpr.EA, SymbolicExprAttributes);
                    ByteInterval.addSymbolicExpression<gtirb::SymAddrAddr>(
                        BlockOffset, static_cast<int64_t>(SymExpr.Scale), SymExpr.Offset, Sym2,
                        Sym1, Attributes);
                    gtirb::Offset ExpressionOffset(ByteInterval.getUUID(), BlockOffset);
                    SymbolicSizes[ExpressionOffset] = SymExpr.Size;
                }
            }
        }
    }
    // Delay-load IAT and unload-IAT pairs can likewise live inside larger
    // descriptor blocks.  Add their proven absolute expressions without
    // turning every expression address into a DataBlock boundary.
    for(const auto &SymExpr : AnalyzerDelayImportAbsolute)
    {
        if(auto Intervals = Module.findByteIntervalsOn(SymExpr.EA); !Intervals.empty())
        {
            gtirb::ByteInterval &ByteInterval = *Intervals.begin();
            if(auto Base = ByteInterval.getAddress())
            {
                uint64_t BlockOffset = SymExpr.EA - *Base;
                if(ByteInterval.findSymbolicExpressionsAtOffset(BlockOffset).empty())
                {
                    gtirb::Symbol *Symbol = findFirstSymbol(Module, SymExpr.Symbol);
                    gtirb::SymAttributeSet Attributes =
                        buildSymbolicExpressionAttributes(SymExpr.EA, SymbolicExprAttributes);
                    ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
                        BlockOffset, SymExpr.Addend, Symbol, Attributes);
                    gtirb::Offset ExpressionOffset(ByteInterval.getUUID(), BlockOffset);
                    SymbolicSizes[ExpressionOffset] = SymExpr.Size;
                }
            }
        }
    }
    // Preserve native absolute code pointers in read-only contiguous tables.
    // Datalog supplies only structurally proven candidates; repeat all
    // address-sensitive checks against the final GTIRB topology.  This path is
    // deliberately fill-only and never creates a block, symbol, or boundary.
    size_t PeReadonlyDir64Added = 0;
    size_t PeReadonlyDir64Existing = 0;
    size_t PeReadonlyDir64Rejected = 0;
    for(const auto &SymExpr : PeReadonlyContiguousDir64Code)
    {
        auto Intervals = Module.findByteIntervalsOn(SymExpr.EA);
        if(Intervals.empty())
        {
            ++PeReadonlyDir64Rejected;
            continue;
        }
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        const std::optional<gtirb::Addr> Base = ByteInterval.getAddress();
        if(!Base || SymExpr.EA < *Base)
        {
            ++PeReadonlyDir64Rejected;
            continue;
        }
        const uint64_t BlockOffset = SymExpr.EA - *Base;
        if(BlockOffset > ByteInterval.getInitializedSize()
           || 8 > ByteInterval.getInitializedSize() - BlockOffset)
        {
            ++PeReadonlyDir64Rejected;
            continue;
        }
        if(!ByteInterval.findSymbolicExpressionsAtOffset(BlockOffset).empty())
        {
            ++PeReadonlyDir64Existing;
            continue;
        }

        const uint8_t *Bytes = ByteInterval.rawBytes<const uint8_t>();
        uint64_t RawTarget = 0;
        for(unsigned I = 0; I != 8; ++I)
        {
            RawTarget |= static_cast<uint64_t>(Bytes[BlockOffset + I]) << (I * 8);
        }
        gtirb::Symbol *Symbol = findFirstSymbol(Module, SymExpr.Symbol);
        if(!Symbol || Symbol->getAtEnd() || !Symbol->getAddress()
           || static_cast<uint64_t>(*Symbol->getAddress()) != RawTarget)
        {
            ++PeReadonlyDir64Rejected;
            continue;
        }

        gtirb::CodeBlock *ExactOwner = nullptr;
        size_t PositiveOwners = 0;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksOn(gtirb::Addr(RawTarget)))
        {
            if(Block.getSize() == 0 || !Block.getAddress())
            {
                continue;
            }
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            if(Begin > std::numeric_limits<uint64_t>::max() - Block.getSize() || RawTarget < Begin
               || RawTarget >= Begin + Block.getSize())
            {
                continue;
            }
            ++PositiveOwners;
            if(Begin == RawTarget)
            {
                ExactOwner = &Block;
            }
        }
        // Inferred symbols are still integral at this stage; the common
        // connectSymbolsToBlocks pass binds them after all blocks exist.  The
        // exact address plus a unique positive code owner is the invariant we
        // can and must prove here.
        if(PositiveOwners != 1 || !ExactOwner)
        {
            ++PeReadonlyDir64Rejected;
            continue;
        }

        const gtirb::SymAttributeSet Attributes =
            buildSymbolicExpressionAttributes(SymExpr.EA, SymbolicExprAttributes);
        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(BlockOffset, SymExpr.Addend, Symbol,
                                                                Attributes);
        SymbolicSizes[gtirb::Offset(ByteInterval.getUUID(), BlockOffset)] = SymExpr.Size;
        ++PeReadonlyDir64Added;
    }
    if(Module.getFileFormat() == gtirb::FileFormat::PE && Module.getISA() == gtirb::ISA::X64)
    {
        std::cerr << "PE read-only contiguous DIR64 code pointers: candidates="
                  << PeReadonlyContiguousDir64Code.size() << ", added=" << PeReadonlyDir64Added
                  << ", existing=" << PeReadonlyDir64Existing
                  << ", rejected=" << PeReadonlyDir64Rejected << '\n';
    }
    // A PE32 TLS descriptor without callbacks still contains relocation-backed
    // absolute fields.  Add them inside the descriptor block so publishing
    // _tls_used does not force four artificial DWORD DataBlocks.
    for(const auto &SymExpr : PeIa32TlsExpressions)
    {
        if(auto Intervals = Module.findByteIntervalsOn(SymExpr.EA); !Intervals.empty())
        {
            gtirb::ByteInterval &ByteInterval = *Intervals.begin();
            if(auto Base = ByteInterval.getAddress())
            {
                uint64_t BlockOffset = SymExpr.EA - *Base;
                if(ByteInterval.findSymbolicExpressionsAtOffset(BlockOffset).empty())
                {
                    gtirb::Symbol *Symbol = findFirstSymbol(Module, SymExpr.Symbol);
                    gtirb::SymAttributeSet Attributes =
                        buildSymbolicExpressionAttributes(SymExpr.EA, SymbolicExprAttributes);
                    ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
                        BlockOffset, SymExpr.Addend, Symbol, Attributes);
                    gtirb::Offset ExpressionOffset(ByteInterval.getUUID(), BlockOffset);
                    SymbolicSizes[ExpressionOffset] = SymExpr.Size;
                }
            }
        }
    }
    buildBSS(Context, Module, Program);
    Module.addAuxData<gtirb::schema::Encodings>(std::move(TypesTable));
    Module.addAuxData<gtirb::schema::SymbolicExpressionSizes>(std::move(SymbolicSizes));
}

void buildAlignments(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    auto Alignments = convertSortedRelation<VectorByEA<Alignment>>("alignment", Program);

    auto *Alignment = Module.getAuxData<gtirb::schema::Alignment>();
    if(!Alignment)
    {
        // Create one if none exists.
        std::map<gtirb::UUID, uint64_t> Tmp;
        Module.addAuxData<gtirb::schema::Alignment>(std::move(Tmp));
        Alignment = Module.getAuxData<gtirb::schema::Alignment>();
    }

    for(auto &AlignInfo : Alignments)
    {
        if(auto BlockIt = Module.findBlocksAt(AlignInfo.EA); !BlockIt.empty())
        {
            gtirb::Node &Block = BlockIt.front();
            (*Alignment)[Block.getUUID()] = AlignInfo.Num;
        }
    }
}

void connectSymbolsToBlocks(gtirb::Context &Context, gtirb::Module &Module,
                            souffle::SouffleProgram &Program)
{
    auto *Alignment = Module.getAuxData<gtirb::schema::Alignment>();
    auto *SymbolInfo = Module.getAuxData<gtirb::schema::ElfSymbolInfo>();

    // Assign communal symbols (.comm) to ProxyBlocks; communal variables are
    // allocated by the linker and are not initialized.
    if(SymbolInfo)
    {
        for(auto [Uuid, Info] : *SymbolInfo)
        {
            uint64_t SectionIndex = std::get<4>(Info);
            constexpr uint64_t SHN_COMMON = 0xfff2;
            if(SectionIndex == SHN_COMMON)
            {
                gtirb::Node *Node = gtirb::Node::getByUUID(Context, Uuid);
                if(auto *Symbol = gtirb::dyn_cast_or_null<gtirb::Symbol>(Node);
                   Symbol && Symbol->getAddress())
                {
                    // Alignment is stored in the symbol's value field.
                    if(Alignment)
                    {
                        (*Alignment)[Uuid] = static_cast<uint64_t>(*Symbol->getAddress());
                    }
                    Symbol->setReferent(Module.addProxyBlock(Context));
                }
            }
        }
    }
    for(auto &T : *Program.getRelation("symbol_at_end"))
    {
        gtirb::Addr EA;
        std::string SymbolName;
        T >> EA >> SymbolName;
        if(gtirb::Symbol *Sym = findSymbol(Module, EA, SymbolName))
        {
            Sym->setAtEnd(true);
        }
    }
    for(auto &T : *Program.getRelation("symbol_before_section_beg"))
    {
        gtirb::Addr EA, NewEA;
        std::string SymbolName;
        T >> EA >> SymbolName >> NewEA;
        if(gtirb::Symbol *Sym = findSymbol(Module, EA, SymbolName))
        {
            Sym->setAddress(NewEA);
            std::cerr << "WARNING: Moving symbol to first block of section: " << Sym->getName()
                      << std::endl;
        }
    }

    std::map<gtirb::Symbol *, std::tuple<gtirb::Node *, bool>> ConnectToBlock;
    size_t IntegralSymbolWarnings = 0;
    std::vector<std::string> IntegralSymbolWarningSamples;
    constexpr size_t MaxIntegralSymbolWarningSamples = 5;
    auto RecordIntegralSymbolWarning = [&](const gtirb::Symbol &Symbol) {
        ++IntegralSymbolWarnings;
        if(IntegralSymbolWarningSamples.size() < MaxIntegralSymbolWarningSamples)
        {
            IntegralSymbolWarningSamples.push_back(Symbol.getName());
        }
    };
    std::optional<gtirb::Addr> LastExactBlockAddress;
    gtirb::Node *LastExactBlock = nullptr;
    for(auto &Symbol : Module.symbols_by_addr())
    {
        if(Symbol.getAddress())
        {
            gtirb::Addr Addr = *Symbol.getAddress();
            if(Symbol.getAtEnd())
            {
                if(auto BlockIt = Module.findBlocksOn(Addr - 1); !BlockIt.empty())
                {
                    gtirb::Node &Block = BlockIt.front();
                    ConnectToBlock[&Symbol] = {&Block, true};
                    continue;
                }
            }
            else
            {
                if(!LastExactBlockAddress || *LastExactBlockAddress != Addr)
                {
                    LastExactBlockAddress = Addr;
                    auto Blocks = Module.findBlocksAt(Addr);
                    LastExactBlock = Blocks.empty() ? nullptr : &Blocks.front();
                }
                if(LastExactBlock)
                {
                    ConnectToBlock[&Symbol] = {LastExactBlock, false};
                    continue;
                }

                if((Module.getISA() == gtirb::ISA::ARM) && ((static_cast<uint64_t>(Addr) & 1) == 0))
                {
                    // If a Thumb block starts here, connect to it.
                    // CodeBlocks still are located at +1 until shiftThumbBlocks() executes.
                    if(auto It = Module.findCodeBlocksAt(Addr + 1); !It.empty())
                    {
                        gtirb::CodeBlock &Block = It.front();
                        ConnectToBlock[&Symbol] = {&Block, false};
                        continue;
                    }
                }
            }
            if(auto It = Module.findCodeBlocksOn(Addr); !It.empty())
            {
                gtirb::CodeBlock &Block = It.front();
                if(Addr > *Block.getAddress())
                {
                    RecordIntegralSymbolWarning(Symbol);
                    continue;
                }
            }
            if(auto It = Module.findDataBlocksOn(Addr); !It.empty())
            {
                gtirb::DataBlock &Block = It.front();
                if(Addr > *Block.getAddress())
                {
                    RecordIntegralSymbolWarning(Symbol);
                    continue;
                }
            }
            if(auto It = Module.findSectionsOn(Addr - 1); !It.empty())
            {
                if(gtirb::Section &Section = It.front(); Section.getAddress() && Section.getSize())
                {
                    // Symbol points to byte immediately following section.
                    if(Addr == (*Section.getAddress() + *Section.getSize()))
                    {
                        if(auto BlockIt = Section.findBlocksOn(Addr - 1); !BlockIt.empty())
                        {
                            gtirb::Node &Block = BlockIt.front();
                            ConnectToBlock[&Symbol] = {&Block, true};
                            continue;
                        }
                    }
                }
            }
        }
    }
    if(IntegralSymbolWarnings != 0)
    {
        std::cerr << "WARNING: Found " << IntegralSymbolWarnings
                  << " integral symbols pointing into existing blocks";
        if(!IntegralSymbolWarningSamples.empty())
        {
            std::cerr << " (samples:";
            for(const std::string &Name : IntegralSymbolWarningSamples)
            {
                std::cerr << ' ' << Name;
            }
            std::cerr << ')';
        }
        std::cerr << '\n';
    }
    for(auto [Symbol, T] : ConnectToBlock)
    {
        auto [Node, AtEnd] = T;
        if(gtirb::CodeBlock *CodeBlock = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(Node))
        {
            Symbol->setReferent(CodeBlock);
            Symbol->setAtEnd(AtEnd);
        }
        else if(gtirb::DataBlock *DataBlock = gtirb::dyn_cast_or_null<gtirb::DataBlock>(Node))
        {
            Symbol->setReferent(DataBlock);
            Symbol->setAtEnd(AtEnd);
        }
    }
    // Connect remaining undefined external symbols to `ProxyBlocks'.
    auto *SymbolForwarding = Module.getAuxData<gtirb::schema::SymbolForwarding>();
    if(SymbolForwarding && SymbolInfo)
    {
        for(auto Forward : *SymbolForwarding)
        {
            gtirb::Node *Node = gtirb::Node::getByUUID(Context, std::get<1>(Forward));
            if(auto *Symbol = gtirb::dyn_cast_or_null<gtirb::Symbol>(Node))
            {
                if(Symbol->hasReferent())
                {
                    continue;
                }
                if(auto It = SymbolInfo->find(Symbol->getUUID()); It != SymbolInfo->end())
                {
                    if(uint64_t SectionIndex = std::get<4>(It->second); SectionIndex == 0)
                    {
                        gtirb::ProxyBlock *ExternalBlock = Module.addProxyBlock(Context);
                        Symbol->setReferent(ExternalBlock);
                    }
                }
            }
        }
    }
}

std::vector<gtirb::Symbol *> findSymbolsByNameAt(gtirb::Module &Module,
                                                  gtirb::Addr Target,
                                                  const std::string &Name)
{
    std::vector<gtirb::Symbol *> Result;
    for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
    {
        if(const std::optional<gtirb::Addr> Address = Symbol.getAddress();
           Address && *Address == Target)
        {
            Result.push_back(&Symbol);
        }
    }
    return Result;
}

template <typename BlockType>
void rebindIndexedSymbol(gtirb::Module &Module, gtirb::Symbol *Symbol,
                         BlockType *Referent, bool AtEnd,
                         gtirb::Addr ExpectedAddress, const char *Operation)
{
    if(!Symbol || !Referent || !Module.removeSymbol(Symbol))
    {
        throw std::runtime_error(std::string(Operation)
                                 + ": failed to detach symbol from module index");
    }

    // Symbol::setAtEnd() does not notify Module's address multi-index. Set the
    // complete payload while detached and reinsert the same object/UUID once.
    Symbol->setAtEnd(AtEnd);
    Symbol->setReferent(Referent);
    Module.addSymbol(Symbol);

    const std::optional<gtirb::Addr> Address = Symbol->getAddress();
    bool IndexedByAddress = false;
    for(gtirb::Symbol &Candidate : Module.findSymbols(ExpectedAddress))
    {
        if(&Candidate == Symbol)
        {
            IndexedByAddress = true;
            break;
        }
    }
    bool IndexedByName = false;
    for(gtirb::Symbol &Candidate : Module.findSymbols(Symbol->getName()))
    {
        if(&Candidate == Symbol)
        {
            IndexedByName = true;
            break;
        }
    }
    if(!Address || *Address != ExpectedAddress || !IndexedByAddress
       || !IndexedByName || Symbol->getAtEnd() != AtEnd
       || Symbol->getReferent<BlockType>() != Referent)
    {
        std::stringstream Message;
        Message << Operation << ": symbol reindex invariant failed for "
                << Symbol->getName() << " at " << ExpectedAddress;
        throw std::runtime_error(Message.str());
    }
}

// Some analyzer-owned data records are created only after the early Delphi
// pass has run: later code recovery can turn their bytes back into a positive
// CodeBlock.  Reconcile the two structural forms at the last point before
// functions and the CFG are attached.  This is deliberately limited to two
// self-identifying formats:
//
// * an IDA byte switch table with two address rows immediately before it; and
// * a run of Delphi eight-byte records `dw 2; dw 0fff4h; dd relocated_ptr`.
//
// Both rules are derived entirely from the input image/listing/relocations.
// They never consume an arbitrary IDA data run.
void retypeAnalyzerConfirmedLateDataRecords(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return;
    }

    const ModuleByteReader Reader(Module);
    std::map<uint64_t, uint64_t> NumericByteRows;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_numeric_byte_row"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
            NumericByteRows.emplace(static_cast<uint64_t>(Address), Size);
    }
    std::map<uint64_t, uint64_t> NumericWords;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_numeric_word"))
    {
        gtirb::Addr Address;
        uint64_t Value;
        Tuple >> Address >> Value;
        NumericWords.emplace(static_cast<uint64_t>(Address), Value);
    }
    std::set<uint64_t> OffsetDwords;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_offset_dword"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        OffsetDwords.insert(static_cast<uint64_t>(Address));
    }
    std::set<uint64_t> ByteSwitchStarts;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_byte_switch_table"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        ByteSwitchStarts.insert(static_cast<uint64_t>(Address));
    }
    std::set<uint64_t> ProcedureStarts;
    // Keep both the direct candidate stream and the preserved exact PROC
    // projection.  The latter includes listing-defined procedure boundaries
    // which have no instruction-owner row (notably an aligned procedure just
    // after a byte selector table), and is deliberately retained for native
    // consumers after the main inference relations are purged.
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_procedure_candidate"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        ProcedureStarts.insert(static_cast<uint64_t>(Address));
    }
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_procedure_start_final"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        ProcedureStarts.insert(static_cast<uint64_t>(Address));
    }
    // The exact first instruction of an IDA procedure carries the same owner
    // independently of the PROC marker relation.  Accept it as a redundant
    // source for the entry only when source and owner addresses are equal.
    // This makes the boundary proof robust to listing aliases and Souffle
    // relation lifetime without broadening it to arbitrary function chunks.
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_function_instruction_owner"))
    {
        gtirb::Addr Address, Owner;
        uint64_t Size;
        Tuple >> Address >> Size >> Owner;
        if(Size != 0
           && static_cast<uint64_t>(Address)
                  == static_cast<uint64_t>(Owner))
            ProcedureStarts.insert(static_cast<uint64_t>(Address));
    }
    std::set<uint64_t> HighlowRelocations;
    std::set<gtirb::Addr> DynamicHighlowRelocations;
    std::set<gtirb::Addr> RelocationTargets;
    if(const auto *Relocations =
           Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[Address, Type, Name, Addend, SymbolIndex, Section,
                         RelType] : *Relocations)
        {
            (void)Name;
            (void)Addend;
            (void)SymbolIndex;
            (void)Section;
            (void)RelType;
            if(Type == "HIGHLOW")
            {
                const uint64_t RawAddress = static_cast<uint64_t>(Address);
                HighlowRelocations.insert(RawAddress);
                DynamicHighlowRelocations.insert(gtirb::Addr(RawAddress));
                if(const auto Target = Reader.read(RawAddress, 4);
                   Target && Reader.mapped(*Target))
                    RelocationTargets.insert(gtirb::Addr(*Target));
            }
        }
    }

    struct RetypeRange
    {
        uint64_t Begin;
        uint64_t End;
        const char *Reason;
    };
    std::vector<RetypeRange> Ranges;

    // Code recovery deliberately trusts complete analyzer instruction runs,
    // but Delphi dynamic-method selector tables are a stronger, self-
    // describing PE structure and can themselves decode as valid x86.  Apply
    // this proof at the final reconciliation point so a later analyzer pass
    // cannot turn the selectors back into instructions.  Retype the exact
    // table even when its first bytes lie in the middle of a CodeBlock; the
    // reconstruction below preserves code/data fragments on either side.
    const auto DynamicMethodTableRanges = findDelphiDynamicMethodTableRanges(
        Module, Reader, RelocationTargets, DynamicHighlowRelocations);
    for(const auto &[Begin, End] : DynamicMethodTableRanges)
        Ranges.push_back({Begin, End, "delphi-dmt"});

    // The switch marker owns consecutive four-byte DB rows.  Match the exact
    // positive CodeBlock produced by the late recovery; an optional trailing
    // INT3 belongs to the following IDA ALIGN and may be retained in the same
    // data block, matching its physical byte ownership.
    for(uint64_t Begin : ByteSwitchStarts)
    {
        uint64_t TableEnd = Begin;
        size_t Rows = 0;
        while(true)
        {
            auto Item = NumericByteRows.find(TableEnd);
            if(Item == NumericByteRows.end() || Item->second != 4)
                break;
            TableEnd += 4;
            ++Rows;
        }
        if(Rows < 2)
            continue;

        gtirb::CodeBlock *Owner = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Begin)))
        {
            if(!Block.getAddress() || *Block.getAddress() != gtirb::Addr(Begin)
               || Block.getSize() == 0)
                continue;
            const uint64_t End = Begin + Block.getSize();
            bool ExactExtent = End == TableEnd;
            if(!ExactExtent && End == TableEnd + 1)
            {
                const auto Padding = Reader.read(TableEnd, 1);
                const auto NextProcedure =
                    ProcedureStarts.lower_bound(TableEnd + 1);
                const bool FollowedByAlignedProcedure =
                    NextProcedure != ProcedureStarts.end()
                    && *NextProcedure <= TableEnd + 16;
                // IDA may omit a one-byte ALIGN fragment from the exact-item
                // stream even though the raw byte and the following aligned
                // procedure make its ownership unambiguous.  The selector
                // rows themselves remain exact; accepting this single INT3
                // cannot consume another table field.
                ExactExtent = Padding && *Padding == 0xcc
                              && FollowedByAlignedProcedure;
            }
            if(!ExactExtent || Owner)
            {
                Owner = nullptr;
                break;
            }
            Owner = &Block;
        }
        if(!Owner)
            continue;
        const uint64_t End = Begin + Owner->getSize();
        auto Relocation = HighlowRelocations.lower_bound(Begin);
        if(Relocation == HighlowRelocations.end() || *Relocation >= End)
            Ranges.push_back({Begin, End, "byte-switch"});
    }

    // Start from IDA's symbolic pointer half, not from every scalar which
    // happens to have the two prefix words.  The pointer's raw value must map
    // into this image and three consecutive eight-byte records establish the
    // format.  This does not depend on a loader relocation: Delphi metadata
    // in read-only image sections can contain an exact symbolic DD without a
    // HIGHLOW entry.  Retype only the selected CodeBlock fragment at the
    // prefix (often three bytes because recursive descent resynchronised on
    // the final FF), preserving the existing physical partition instead of
    // merging it with the pointer field.
    std::vector<uint64_t> DelphiCandidates;
    for(uint64_t Slot : OffsetDwords)
    {
        if(Slot < 4)
            continue;
        const uint64_t Candidate = Slot - 4;
        const auto Tag = Reader.read(Candidate, 2);
        const auto Bias = Reader.read(Candidate + 2, 2);
        const auto Target = Reader.read(Slot, 4);
        if(Tag && Bias && *Tag == 2 && *Bias == 0xfff4
           && NumericWords.count(Candidate) != 0
           && NumericWords.at(Candidate) == 2
           && NumericWords.count(Candidate + 2) != 0
           && NumericWords.at(Candidate + 2) == 0xfff4
           && Target && Reader.mapped(*Target)
           && ProcedureStarts.count(Candidate) == 0)
            DelphiCandidates.push_back(Candidate);
    }
    std::sort(DelphiCandidates.begin(), DelphiCandidates.end());
    DelphiCandidates.erase(
        std::unique(DelphiCandidates.begin(), DelphiCandidates.end()),
        DelphiCandidates.end());
    const auto AddSelectedPrefix = [&](uint64_t Prefix) {
        gtirb::CodeBlock *Owner = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Prefix)))
        {
            if(!Block.getAddress() || *Block.getAddress() != gtirb::Addr(Prefix)
               || Block.getSize() == 0 || Block.getSize() > 4)
                continue;
            if(Owner)
                return;
            Owner = &Block;
        }
        if(Owner)
            Ranges.push_back(
                {Prefix, Prefix + Owner->getSize(), "delphi-record"});
    };
    for(size_t First = 0; First < DelphiCandidates.size();)
    {
        size_t Last = First + 1;
        while(Last < DelphiCandidates.size()
              && DelphiCandidates[Last] == DelphiCandidates[Last - 1] + 8)
            ++Last;
        if(Last - First >= 3)
        {
            for(size_t Index = First; Index < Last; ++Index)
                AddSelectedPrefix(DelphiCandidates[Index]);

            const uint64_t Terminator = DelphiCandidates[Last - 1] + 8;
            const auto Tag = Reader.read(Terminator, 2);
            const auto Bias = Reader.read(Terminator + 2, 2);
            if(Tag && Bias && *Tag == 2 && *Bias == 0xfff4
               && NumericWords.count(Terminator) != 0
               && NumericWords.at(Terminator) == 2
               && NumericWords.count(Terminator + 2) != 0
               && NumericWords.at(Terminator + 2) == 0xfff4
               && ProcedureStarts.count(Terminator) == 0)
                AddSelectedPrefix(Terminator);
        }
        First = Last;
    }

    // A PE HIGHLOW relocation embedded in selected x86 code must occupy an
    // entire four-byte immediate or displacement field.  If the loader slot
    // starts on an opcode/ModRM byte, the instruction lattice is impossible:
    // the bytes are a relocated data record which merely decode as x86.
    // Retype only an exact one-instruction CodeBlock, and fail closed on every
    // overlap or ambiguous relocation.
    size_t InvalidHighlowInstructionCandidates = 0;
    csh HighlowDecoder = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &HighlowDecoder) == CS_ERR_OK)
    {
        cs_option(HighlowDecoder, CS_OPT_DETAIL, CS_OPT_ON);
        for(auto &Tuple :
            *Program.getRelation("analyzer_ghidra_instruction_final"))
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Begin = static_cast<uint64_t>(Address);
            if(Size == 0 || Begin > std::numeric_limits<uint64_t>::max() - Size)
                continue;
            const uint64_t End = Begin + Size;

            gtirb::CodeBlock *Owner = nullptr;
            bool AmbiguousOwner = false;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksAt(gtirb::Addr(Begin)))
            {
                if(!Block.getAddress()
                   || static_cast<uint64_t>(*Block.getAddress()) != Begin
                   || Block.getSize() != Size)
                    continue;
                if(Owner && Owner != &Block)
                {
                    AmbiguousOwner = true;
                    break;
                }
                Owner = &Block;
            }
            if(!Owner || AmbiguousOwner || !Owner->getByteInterval())
                continue;

            std::vector<uint64_t> Slots;
            auto Relocation = HighlowRelocations.lower_bound(Begin);
            for(; Relocation != HighlowRelocations.end() && *Relocation < End;
                ++Relocation)
            {
                if(*Relocation <= std::numeric_limits<uint64_t>::max() - 4
                   && *Relocation + 4 <= End)
                    Slots.push_back(*Relocation);
            }
            if(Slots.size() != 1)
                continue;
            const auto RawTarget = Reader.read(Slots.front(), 4);
            if(!RawTarget || !Reader.mapped(*RawTarget))
                continue;

            const gtirb::ByteInterval *ByteInterval = Owner->getByteInterval();
            if(!ByteInterval->getAddress()
               || Owner->getOffset() > ByteInterval->getInitializedSize()
               || Size > ByteInterval->getInitializedSize() - Owner->getOffset())
                continue;
            cs_insn *Decoded = nullptr;
            const size_t Count = cs_disasm(
                HighlowDecoder,
                ByteInterval->rawBytes<const uint8_t>() + Owner->getOffset(),
                static_cast<size_t>(Size), Begin, 1, &Decoded);
            bool ExactOperandSlot = false;
            const bool ExactInstruction =
                Count == 1 && Decoded[0].address == Begin
                && Decoded[0].size == Size && Decoded[0].detail;
            if(ExactInstruction)
            {
                const cs_x86 &X86 = Decoded[0].detail->x86;
                ExactOperandSlot =
                    (X86.encoding.imm_size == 4
                     && Begin + X86.encoding.imm_offset == Slots.front())
                    || (X86.encoding.disp_size == 4
                        && Begin + X86.encoding.disp_offset == Slots.front());
            }
            if(Decoded)
                cs_free(Decoded, Count);
            if(ExactInstruction && !ExactOperandSlot)
            {
                Ranges.push_back(
                    {Begin, End, "invalid-highlow-instruction"});
                ++InvalidHighlowInstructionCandidates;
            }
        }
        cs_close(&HighlowDecoder);
    }

    std::sort(Ranges.begin(), Ranges.end(), [](const auto &Left,
                                               const auto &Right) {
        return std::tie(Left.Begin, Left.End)
             < std::tie(Right.Begin, Right.End);
    });
    Ranges.erase(std::unique(Ranges.begin(), Ranges.end(),
                             [](const auto &Left, const auto &Right) {
                                 return Left.Begin == Right.Begin
                                        && Left.End == Right.End;
                             }),
                 Ranges.end());

    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    size_t SwitchBlocks = 0;
    size_t DelphiBlocks = 0;
    size_t DynamicMethodTables = 0;
    size_t InvalidHighlowInstructions = 0;
    size_t RemovedDynamicMethodExpressions = 0;
    for(const RetypeRange &Range : Ranges)
    {
        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(Range.Begin));
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || Range.End
                  > static_cast<uint64_t>(*ByteInterval.getAddress())
                        + ByteInterval.getSize())
            continue;

        struct OldBlock
        {
            gtirb::Node *Node;
            uint64_t Begin;
            uint64_t End;
            bool Code;
            gtirb::DecodeMode DecodeMode;
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
        };
        std::vector<OldBlock> Blocks;
        std::vector<std::pair<uint64_t, uint64_t>> Coverage;
        for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin >= Range.End || Range.Begin >= End)
                continue;
            std::optional<uint64_t> Alignment;
            if(Alignments)
                if(auto It = Alignments->find(Block.getUUID());
                   It != Alignments->end())
                    Alignment = It->second;
            Blocks.push_back({&Block, Begin, End, true,
                              Block.getDecodeMode(), Alignment,
                              std::nullopt});
            Coverage.emplace_back(std::max(Begin, Range.Begin),
                                  std::min(End, Range.End));
        }
        const bool HasCode = !Blocks.empty();
        const bool IsDynamicMethodTable =
            std::string_view(Range.Reason) == "delphi-dmt";
        // A complete TDmt may already be data but still begin in the middle of
        // a larger DataBlock.  Its VMT pointer then has to use a containing
        // symbol plus an addend; that expression preserves the original VA but
        // not the table byte after surrounding code is re-laid out.  In
        // addition, gtirb-pprinter only emits an interior data expression when
        // it starts a printable data element.  A single coarse TDmt DataBlock
        // therefore leaves its otherwise-correct method pointers as raw
        // absolute DWORDs in the rebuilt image.  A stable TDmt consists of one
        // selector block followed by one four-byte block per method pointer.
        bool HasStableDynamicMethodStart = false;
        if(IsDynamicMethodTable && !HasCode)
        {
            const auto Count = Reader.read(Range.Begin, 2);
            if(Count)
            {
                const uint64_t PointerBegin = Range.Begin + 2 + *Count * 2;
                const auto HasUniqueExactDataBlock =
                    [&](uint64_t Begin, uint64_t Size) {
                        size_t Matches = 0;
                        for(gtirb::DataBlock &Block :
                            Module.findDataBlocksAt(gtirb::Addr(Begin)))
                        {
                            if(Block.getAddress()
                               && static_cast<uint64_t>(*Block.getAddress()) == Begin
                               && Block.getSize() == Size)
                                ++Matches;
                        }
                        return Matches == 1;
                    };
                HasStableDynamicMethodStart =
                    PointerBegin <= Range.End
                    && HasUniqueExactDataBlock(
                        Range.Begin, PointerBegin - Range.Begin);
                for(uint64_t Slot = PointerBegin;
                    HasStableDynamicMethodStart && Slot < Range.End; Slot += 4)
                {
                    HasStableDynamicMethodStart =
                        HasUniqueExactDataBlock(Slot, 4);
                }
            }
        }
        if(!HasCode && (!IsDynamicMethodTable || HasStableDynamicMethodStart))
            continue;
        for(gtirb::DataBlock &Block : ByteInterval.data_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin >= Range.End || Range.Begin >= End)
                continue;
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
            if(Alignments)
                if(auto It = Alignments->find(Block.getUUID());
                   It != Alignments->end())
                    Alignment = It->second;
            if(Encodings)
                if(auto It = Encodings->find(Block.getUUID());
                   It != Encodings->end())
                    Encoding = It->second;
            Blocks.push_back({&Block, Begin, End, false,
                              gtirb::DecodeMode::Default, Alignment,
                              Encoding});
            Coverage.emplace_back(std::max(Begin, Range.Begin),
                                  std::min(End, Range.End));
        }
        std::sort(Coverage.begin(), Coverage.end());
        uint64_t Covered = Range.Begin;
        for(const auto &[Begin, End] : Coverage)
        {
            if(Begin > Covered)
                break;
            Covered = std::max(Covered, End);
        }
        if(Covered != Range.End)
            continue;

        if(std::string_view(Range.Reason) == "delphi-dmt"
           || std::string_view(Range.Reason)
                  == "invalid-highlow-instruction")
        {
            const uint64_t IntervalBegin =
                static_cast<uint64_t>(*ByteInterval.getAddress());
            std::vector<uint64_t> RemoveExpressions;
            for(auto Expression : ByteInterval.findSymbolicExpressionsAtOffset(
                    Range.Begin - IntervalBegin,
                    Range.End - IntervalBegin))
            {
                const uint64_t Offset = Expression.getOffset();
                const uint64_t Address = IntervalBegin + Offset;
                if(HighlowRelocations.count(Address) == 0)
                    RemoveExpressions.push_back(Offset);
            }
            for(uint64_t Offset : RemoveExpressions)
            {
                if(auto *Sizes = Module.getAuxData<
                       gtirb::schema::SymbolicExpressionSizes>())
                    Sizes->erase(gtirb::Offset(ByteInterval.getUUID(), Offset));
                ByteInterval.removeSymbolicExpression(Offset);
                ++RemovedDynamicMethodExpressions;
            }
        }

        struct PreservedSymbol
        {
            gtirb::Symbol *Symbol;
            gtirb::Addr Address;
            bool AtEnd;
        };
        std::set<gtirb::UUID> Removed;
        for(const OldBlock &Block : Blocks)
            Removed.insert(Block.Node->getUUID());
        std::vector<PreservedSymbol> Symbols;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            const gtirb::Node *Referent =
                Symbol.getReferent<gtirb::CodeBlock>();
            if(!Referent)
                Referent = Symbol.getReferent<gtirb::DataBlock>();
            if(Referent && Removed.count(Referent->getUUID()) != 0
               && Symbol.getAddress())
                Symbols.push_back(
                    {&Symbol, *Symbol.getAddress(), Symbol.getAtEnd()});
        }
        for(const PreservedSymbol &Item : Symbols)
        {
            if(!Module.removeSymbol(Item.Symbol))
                throw std::runtime_error(
                    "late data retype: failed to detach symbol");
            Item.Symbol->setAtEnd(false);
            Item.Symbol->setAddress(Item.Address);
            Module.addSymbol(Item.Symbol);
        }

        struct Fragment
        {
            uint64_t Begin;
            uint64_t End;
            bool Code;
            gtirb::DecodeMode DecodeMode;
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
            gtirb::Node *Reuse;
        };
        std::vector<Fragment> Fragments;
        gtirb::DataBlock *ReusableReplacement = nullptr;
        std::optional<uint64_t> ReplacementAlignment;
        std::optional<std::string> ReplacementEncoding;
        for(const OldBlock &Block : Blocks)
        {
            if(Alignments)
                Alignments->erase(Block.Node->getUUID());
            if(Encodings)
                Encodings->erase(Block.Node->getUUID());

            const bool HasLeft = Block.Begin < Range.Begin;
            const bool HasRight = Range.End < Block.End;
            gtirb::Node *LeftReuse = nullptr;
            gtirb::Node *RightReuse = nullptr;
            if(HasLeft)
                LeftReuse = Block.Node;
            else if(HasRight)
                RightReuse = Block.Node;
            else if(!Block.Code && Block.Begin == Range.Begin
                    && Block.End == Range.End && !ReusableReplacement)
                ReusableReplacement =
                    gtirb::dyn_cast<gtirb::DataBlock>(Block.Node);

            if(HasLeft)
                Fragments.push_back(
                    {Block.Begin, Range.Begin, Block.Code, Block.DecodeMode,
                     Block.Alignment, Block.Encoding, LeftReuse});
            if(HasRight)
                Fragments.push_back(
                    {Range.End, Block.End, Block.Code, Block.DecodeMode,
                     HasLeft ? std::nullopt : Block.Alignment,
                     Block.Encoding, RightReuse});
            if(Block.Begin == Range.Begin)
            {
                if(Block.Alignment)
                    ReplacementAlignment = Block.Alignment;
                if(!Block.Code && Block.Encoding)
                    ReplacementEncoding = Block.Encoding;
            }

            if(Block.Code)
            {
                if(ByteInterval.removeBlock(
                       gtirb::dyn_cast<gtirb::CodeBlock>(Block.Node))
                   != gtirb::ChangeStatus::Accepted)
                    throw std::runtime_error(
                        "late data retype: failed to detach code block");
            }
            else if(ByteInterval.removeBlock(
                        gtirb::dyn_cast<gtirb::DataBlock>(Block.Node))
                    != gtirb::ChangeStatus::Accepted)
                throw std::runtime_error(
                    "late data retype: failed to detach data block");
        }

        const uint64_t IntervalBegin =
            static_cast<uint64_t>(*ByteInterval.getAddress());
        std::vector<gtirb::CodeBlock *> NewCode;
        std::vector<gtirb::DataBlock *> NewData;
        for(const Fragment &Fragment : Fragments)
        {
            if(Fragment.Begin >= Fragment.End)
                continue;
            if(Fragment.Code)
            {
                auto *Part =
                    gtirb::dyn_cast_or_null<gtirb::CodeBlock>(Fragment.Reuse);
                if(Part)
                {
                    Part->setSize(Fragment.End - Fragment.Begin);
                    if(ByteInterval.addBlock(Fragment.Begin - IntervalBegin,
                                             Part)
                       != gtirb::ChangeStatus::Accepted)
                        throw std::runtime_error(
                            "late data retype: failed to preserve code UUID");
                }
                else
                    Part = ByteInterval.addBlock<gtirb::CodeBlock>(
                        Context, Fragment.Begin - IntervalBegin,
                        Fragment.End - Fragment.Begin, Fragment.DecodeMode);
                if(Fragment.Alignment && Alignments)
                    (*Alignments)[Part->getUUID()] = *Fragment.Alignment;
                NewCode.push_back(Part);
            }
            else
            {
                auto *Part =
                    gtirb::dyn_cast_or_null<gtirb::DataBlock>(Fragment.Reuse);
                if(Part)
                {
                    Part->setSize(Fragment.End - Fragment.Begin);
                    if(ByteInterval.addBlock(Fragment.Begin - IntervalBegin,
                                             Part)
                       != gtirb::ChangeStatus::Accepted)
                        throw std::runtime_error(
                            "late data retype: failed to preserve data UUID");
                }
                else
                    Part = ByteInterval.addBlock<gtirb::DataBlock>(
                        Context, Fragment.Begin - IntervalBegin,
                        Fragment.End - Fragment.Begin);
                if(Fragment.Alignment && Alignments)
                    (*Alignments)[Part->getUUID()] = *Fragment.Alignment;
                if(Fragment.Encoding && Encodings)
                    (*Encodings)[Part->getUUID()] = *Fragment.Encoding;
                NewData.push_back(Part);
            }
        }

        std::vector<std::pair<uint64_t, uint64_t>> ReplacementRanges;
        if(IsDynamicMethodTable)
        {
            const auto Count = Reader.read(Range.Begin, 2);
            if(!Count)
                throw std::runtime_error(
                    "late data retype: validated TDmt lost its count");
            const uint64_t PointerBegin = Range.Begin + 2 + *Count * 2;
            if(PointerBegin > Range.End
               || Range.End - PointerBegin != *Count * 4)
                throw std::runtime_error(
                    "late data retype: invalid validated TDmt extent");
            ReplacementRanges.emplace_back(Range.Begin, PointerBegin);
            for(uint64_t Slot = PointerBegin; Slot < Range.End; Slot += 4)
                ReplacementRanges.emplace_back(Slot, Slot + 4);
        }
        else
            ReplacementRanges.emplace_back(Range.Begin, Range.End);

        for(size_t Index = 0; Index < ReplacementRanges.size(); ++Index)
        {
            const auto [ReplacementBegin, ReplacementEnd] =
                ReplacementRanges[Index];
            gtirb::DataBlock *Replacement =
                Index == 0 ? ReusableReplacement : nullptr;
            if(Replacement)
            {
                Replacement->setSize(ReplacementEnd - ReplacementBegin);
                if(ByteInterval.addBlock(ReplacementBegin - IntervalBegin,
                                         Replacement)
                   != gtirb::ChangeStatus::Accepted)
                    throw std::runtime_error(
                        "late data retype: failed to preserve replacement UUID");
            }
            else
                Replacement = ByteInterval.addBlock<gtirb::DataBlock>(
                    Context, ReplacementBegin - IntervalBegin,
                    ReplacementEnd - ReplacementBegin);
            if(Index == 0 && ReplacementAlignment && Alignments)
                (*Alignments)[Replacement->getUUID()] = *ReplacementAlignment;
            if(Index == 0 && ReplacementEncoding && Encodings)
                (*Encodings)[Replacement->getUUID()] = *ReplacementEncoding;
            NewData.push_back(Replacement);
        }

        const auto FindReferent = [&](gtirb::Addr Address, bool AtEnd)
            -> gtirb::Node * {
            gtirb::Node *Found = nullptr;
            size_t Matches = 0;
            const auto Consider = [&](gtirb::Node *Node, uint64_t Begin,
                                      uint64_t End) {
                if((!AtEnd && Address == gtirb::Addr(Begin))
                   || (AtEnd && Address == gtirb::Addr(End)))
                {
                    Found = Node;
                    ++Matches;
                }
            };
            for(gtirb::CodeBlock *Part : NewCode)
                Consider(Part, static_cast<uint64_t>(*Part->getAddress()),
                         static_cast<uint64_t>(*Part->getAddress())
                             + Part->getSize());
            for(gtirb::DataBlock *Part : NewData)
                Consider(Part, static_cast<uint64_t>(*Part->getAddress()),
                         static_cast<uint64_t>(*Part->getAddress())
                             + Part->getSize());
            return Matches == 1 ? Found : nullptr;
        };
        for(const PreservedSymbol &Item : Symbols)
        {
            if(gtirb::Node *Referent = FindReferent(Item.Address, Item.AtEnd))
            {
                if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Referent))
                    rebindIndexedSymbol(
                        Module, Item.Symbol, Code, Item.AtEnd, Item.Address,
                        "retypeAnalyzerConfirmedLateDataRecords");
                else if(auto *Data =
                            gtirb::dyn_cast<gtirb::DataBlock>(Referent))
                    rebindIndexedSymbol(
                        Module, Item.Symbol, Data, Item.AtEnd, Item.Address,
                        "retypeAnalyzerConfirmedLateDataRecords");
            }
        }
        if(std::string_view(Range.Reason) == "byte-switch")
            ++SwitchBlocks;
        else if(std::string_view(Range.Reason) == "delphi-dmt")
            ++DynamicMethodTables;
        else if(std::string_view(Range.Reason)
                == "invalid-highlow-instruction")
            ++InvalidHighlowInstructions;
        else
            ++DelphiBlocks;
    }

    // A TDmt is reached through a VMT HIGHLOW field.  A semantically correct
    // `containing_block + addend` still points at the wrong byte after MASM
    // changes the size of code preceding the table inside that block.  Rebind
    // only those loader-backed expressions whose raw DWORD names a completely
    // validated TDmt, and anchor them at the exact DataBlock start.  This is a
    // layout fix, not a reference-shape rule: both the target and every table
    // row were proved above from PE bytes and relocation provenance.
    std::multimap<uint64_t, uint64_t> DynamicMethodSourcesByTarget;
    for(gtirb::Addr SourceAddress : DynamicHighlowRelocations)
    {
        const uint64_t Source = static_cast<uint64_t>(SourceAddress);
        if(const auto Target = Reader.read(Source, 4))
            DynamicMethodSourcesByTarget.emplace(*Target, Source);
    }

    struct DynamicMethodExpressionRepair
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        gtirb::SymAttributeSet Attributes;
    };
    size_t CreatedDynamicMethodAnchors = 0;
    size_t ReanchoredDynamicMethodExpressions = 0;
    for(const auto &[Begin, End] : DynamicMethodTableRanges)
    {
        gtirb::DataBlock *TargetBlock = nullptr;
        size_t TargetBlockMatches = 0;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksAt(gtirb::Addr(Begin)))
        {
            if(!Block.getAddress()
               || static_cast<uint64_t>(*Block.getAddress()) != Begin
               || Block.getSize() == 0)
                continue;
            TargetBlock = &Block;
            ++TargetBlockMatches;
        }
        if(TargetBlockMatches != 1 || !TargetBlock)
        {
            continue;
        }

        std::vector<DynamicMethodExpressionRepair> Repairs;
        bool HasPendingExpression = false;
        const auto Sources = DynamicMethodSourcesByTarget.equal_range(Begin);
        for(auto SourceIt = Sources.first; SourceIt != Sources.second; ++SourceIt)
        {
            const uint64_t Source = SourceIt->second;
            gtirb::ByteInterval *SourceInterval = nullptr;
            size_t SourceIntervalMatches = 0;
            for(gtirb::ByteInterval &Interval :
                Module.findByteIntervalsOn(gtirb::Addr(Source)))
            {
                if(!Interval.getAddress())
                    continue;
                const uint64_t IntervalBegin =
                    static_cast<uint64_t>(*Interval.getAddress());
                if(Source < IntervalBegin || Source - IntervalBegin > Interval.getSize()
                   || 4 > Interval.getSize() - (Source - IntervalBegin))
                    continue;
                SourceInterval = &Interval;
                ++SourceIntervalMatches;
            }
            if(SourceIntervalMatches != 1 || !SourceInterval
               || !SourceInterval->getAddress())
            {
                continue;
            }

            const uint64_t Offset =
                Source - static_cast<uint64_t>(*SourceInterval->getAddress());
            size_t ExpressionCount = 0;
            const gtirb::SymAddrConst *Value = nullptr;
            for(auto Expression :
                SourceInterval->findSymbolicExpressionsAtOffset(Offset))
            {
                ++ExpressionCount;
                Value = std::get_if<gtirb::SymAddrConst>(
                    &Expression.getSymbolicExpression());
            }
            if(ExpressionCount == 0)
            {
                // recoverPeHighlowExpressions runs after this pass.  Create
                // the exact TDmt anchor now so that late recovery does not
                // fall back to an unstable preceding-code addend.
                HasPendingExpression = true;
                continue;
            }
            if(ExpressionCount != 1)
            {
                continue;
            }
            if(!Value || !Value->Sym || !Value->Sym->getAddress())
            {
                continue;
            }

            const uint64_t SymbolAddress =
                static_cast<uint64_t>(*Value->Sym->getAddress());
            bool ResolvesToTable = false;
            if(Value->Offset >= 0)
            {
                const uint64_t Addend = static_cast<uint64_t>(Value->Offset);
                ResolvesToTable =
                    SymbolAddress <= std::numeric_limits<uint64_t>::max() - Addend
                    && SymbolAddress + Addend == Begin;
            }
            else
            {
                const uint64_t Addend =
                    static_cast<uint64_t>(-(Value->Offset + 1)) + 1;
                ResolvesToTable = SymbolAddress >= Addend
                                  && SymbolAddress - Addend == Begin;
            }
            if(!ResolvesToTable)
            {
                continue;
            }

            const bool AlreadyStable =
                Value->Offset == 0 && !Value->Sym->getAtEnd()
                && Value->Sym->getReferent<gtirb::DataBlock>() == TargetBlock;
            if(!AlreadyStable)
                Repairs.push_back(
                    {SourceInterval, Offset, Value->Attributes});
        }
        if(Repairs.empty() && !HasPendingExpression)
            continue;

        gtirb::Symbol *Anchor = nullptr;
        std::ostringstream NumericNameStream;
        NumericNameStream << ".L_" << std::hex << std::nouppercase << Begin;
        const std::string NumericName = NumericNameStream.str();
        const std::string DynamicNamePrefix = NumericName + "_delphi_dmt";
        for(gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(Begin)))
        {
            if(!Symbol.getAtEnd()
               && Symbol.getReferent<gtirb::DataBlock>() == TargetBlock)
            {
                const bool IsRecoverableAnchor =
                    Symbol.getName() == NumericName
                    || Symbol.getName().rfind(DynamicNamePrefix, 0) == 0;
                if(IsRecoverableAnchor)
                {
                    Anchor = &Symbol;
                    break;
                }
                if(!HasPendingExpression && !Anchor)
                    Anchor = &Symbol;
            }
        }
        if(!Anchor)
        {
            const std::string BaseName = DynamicNamePrefix;
            std::string Name = BaseName;
            uint64_t Suffix = 0;
            while(Module.findSymbols(Name))
            {
                std::ostringstream Candidate;
                Candidate << BaseName << '_' << std::dec << ++Suffix;
                Name = Candidate.str();
            }
            Anchor = Module.addSymbol(Context, TargetBlock, Name);
            ++CreatedDynamicMethodAnchors;
        }

        auto *ExpressionSizes =
            Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        for(const DynamicMethodExpressionRepair &Repair : Repairs)
        {
            Repair.Interval->removeSymbolicExpression(Repair.Offset);
            Repair.Interval->addSymbolicExpression<gtirb::SymAddrConst>(
                Repair.Offset, 0, Anchor, Repair.Attributes);
            if(ExpressionSizes)
                (*ExpressionSizes)[gtirb::Offset(Repair.Interval->getUUID(),
                                                 Repair.Offset)] = 4;
            ++ReanchoredDynamicMethodExpressions;
        }
    }
    if(SwitchBlocks != 0 || DelphiBlocks != 0 || DynamicMethodTables != 0
       || InvalidHighlowInstructions != 0
       || InvalidHighlowInstructionCandidates != 0)
        std::cerr << "INFO: Retyped " << SwitchBlocks
                  << " late analyzer-owned byte switch tables and "
                  << DelphiBlocks << " repeated Delphi record prefixes and "
                  << DynamicMethodTables
                  << " complete Delphi dynamic-method tables and "
                  << InvalidHighlowInstructions << "/"
                  << InvalidHighlowInstructionCandidates
                  << " invalid HIGHLOW instruction lattices; removed "
                  << RemovedDynamicMethodExpressions
                  << " non-relocation table expressions\n";
    if(ReanchoredDynamicMethodExpressions != 0)
        std::cerr << "INFO: Reanchored "
                  << ReanchoredDynamicMethodExpressions
                  << " Delphi dynamic-method table references through "
                  << CreatedDynamicMethodAnchors
                  << " exact table symbols\n";
}

// Preserve an exact control-flow destination inside a selected DataBlock as a
// real data boundary.  The bytes remain data: this pass only makes the target
// address representable without a containing-block addend and keeps AtEnd
// symbols indexed at their effective address.  Requiring an exact analyzer
// block/instruction start plus a raw-confirmed branch source avoids splitting
// data on arbitrary labels.
void splitAnalyzerControlFlowDataBoundaries(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return;

    std::set<uint64_t> AnalyzerBlockStarts;
    for(auto &Tuple : *Program.getRelation("analyzer_code_block_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
            AnalyzerBlockStarts.insert(static_cast<uint64_t>(Address));
    }
    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
            AnalyzerInstructions.emplace(static_cast<uint64_t>(Address), Size);
    }

    std::set<uint64_t> Targets;
    if(auto *Relation = Program.getRelation("analyzer_pcrel_operand_final"))
    {
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Operand, Target, Instruction;
            uint64_t Size;
            std::string Kind;
            Tuple >> Operand >> Target >> Instruction >> Size >> Kind;
            (void)Operand;
            const uint64_t Source = static_cast<uint64_t>(Instruction);
            const uint64_t Destination = static_cast<uint64_t>(Target);
            if(Size == 0 || AnalyzerInstructions.count(Source) == 0
               || AnalyzerBlockStarts.count(Destination) == 0
               || AnalyzerInstructions.count(Destination) == 0)
                continue;
            bool SelectedSource = false;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Source)))
            {
                if(Block.getSize() != 0)
                {
                    SelectedSource = true;
                    break;
                }
            }
            if(SelectedSource)
                Targets.insert(Destination);
        }
    }
    // The block export independently records direct jump/fallthrough targets.
    // Use it as a second route to the same exact boundary proof; unlike a
    // textual label, both ends must be analyzer basic-block/instruction starts
    // and the source must have survived as selected code.
    for(auto &Tuple : *Program.getRelation("analyzer_intra_code_edge"))
    {
        gtirb::Addr From, To;
        Tuple >> From >> To;
        const uint64_t Source = static_cast<uint64_t>(From);
        const uint64_t Destination = static_cast<uint64_t>(To);
        if(AnalyzerBlockStarts.count(Source) == 0
           || AnalyzerBlockStarts.count(Destination) == 0
           || AnalyzerInstructions.count(Source) == 0
           || AnalyzerInstructions.count(Destination) == 0)
            continue;
        bool SelectedSource = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Source)))
        {
            if(Block.getAddress() && Block.getSize() != 0)
            {
                SelectedSource = true;
                break;
            }
        }
        if(SelectedSource)
            Targets.insert(Destination);
    }

    std::map<gtirb::UUID, std::vector<uint64_t>> CutsByOwner;
    for(uint64_t Target : Targets)
    {
        gtirb::DataBlock *Owner = nullptr;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin < Target && Target < End)
            {
                if(Owner)
                {
                    Owner = nullptr;
                    break;
                }
                Owner = &Block;
            }
        }
        if(!Owner || !Owner->getAddress()
           || AnalyzerInstructions.count(
                  static_cast<uint64_t>(*Owner->getAddress()))
                  == 0)
            continue;
        CutsByOwner[Owner->getUUID()].push_back(Target);
    }

    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    size_t SplitCount = 0;
    for(auto &[OwnerUuid, Cuts] : CutsByOwner)
    {
        auto *Owner = gtirb::dyn_cast_or_null<gtirb::DataBlock>(
            gtirb::Node::getByUUID(Context, OwnerUuid));
        if(!Owner || !Owner->getAddress() || Owner->getSize() == 0)
            continue;
        gtirb::ByteInterval *ByteInterval = Owner->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress())
            continue;
        const uint64_t Begin = static_cast<uint64_t>(*Owner->getAddress());
        const uint64_t End = Begin + Owner->getSize();
        std::sort(Cuts.begin(), Cuts.end());
        Cuts.erase(std::unique(Cuts.begin(), Cuts.end()), Cuts.end());
        Cuts.erase(std::remove_if(Cuts.begin(), Cuts.end(), [&](uint64_t Cut) {
                       return Cut <= Begin || Cut >= End;
                   }),
                   Cuts.end());
        if(Cuts.empty())
            continue;

        struct SavedSymbol
        {
            gtirb::Symbol *Symbol;
            gtirb::Addr Address;
            bool AtEnd;
        };
        std::vector<SavedSymbol> Symbols;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            if(Symbol.getReferent<gtirb::DataBlock>() == Owner
               && Symbol.getAddress())
            {
                gtirb::Addr EffectiveAddress = *Symbol.getAddress();
                // If the old data owner ended in the middle of a confirmed
                // analyzer instruction, an AtEnd symbol at that stale end is
                // not a valid address identity.  The exact control-flow cut
                // is the instruction start; keep AtEnd semantics by binding
                // the symbol to the prefix which ends at that cut.  Removing
                // and reinserting below updates Module's address index.
                if(Symbol.getAtEnd()
                   && EffectiveAddress == gtirb::Addr(End))
                {
                    for(auto Cut = Cuts.rbegin(); Cut != Cuts.rend(); ++Cut)
                    {
                        auto Instruction = AnalyzerInstructions.find(*Cut);
                        if(Instruction != AnalyzerInstructions.end()
                           && *Cut < End
                           && End < *Cut + Instruction->second)
                        {
                            EffectiveAddress = gtirb::Addr(*Cut);
                            break;
                        }
                    }
                }
                Symbols.push_back({&Symbol, EffectiveAddress,
                                   Symbol.getAtEnd()});
            }
        }
        for(const SavedSymbol &Item : Symbols)
        {
            if(!Module.removeSymbol(Item.Symbol))
                throw std::runtime_error(
                    "data-boundary split: failed to detach symbol");
            Item.Symbol->setAtEnd(false);
            Item.Symbol->setAddress(Item.Address);
            Module.addSymbol(Item.Symbol);
        }

        std::optional<uint64_t> Alignment;
        std::optional<std::string> Encoding;
        if(Alignments)
        {
            if(auto It = Alignments->find(Owner->getUUID());
               It != Alignments->end())
            {
                Alignment = It->second;
                Alignments->erase(It);
            }
        }
        if(Encodings)
        {
            if(auto It = Encodings->find(Owner->getUUID());
               It != Encodings->end())
            {
                Encoding = It->second;
                Encodings->erase(It);
            }
        }
        if(ByteInterval->removeBlock(Owner) != gtirb::ChangeStatus::Accepted)
            throw std::runtime_error(
                "data-boundary split: failed to detach owner");

        const uint64_t IntervalBegin =
            static_cast<uint64_t>(*ByteInterval->getAddress());
        std::vector<uint64_t> Boundaries{Begin};
        Boundaries.insert(Boundaries.end(), Cuts.begin(), Cuts.end());
        Boundaries.push_back(End);
        std::vector<gtirb::DataBlock *> Parts;
        Owner->setSize(Boundaries[1] - Boundaries[0]);
        if(ByteInterval->addBlock(Begin - IntervalBegin, Owner)
           != gtirb::ChangeStatus::Accepted)
            throw std::runtime_error(
                "data-boundary split: failed to preserve owner UUID");
        Parts.push_back(Owner);
        for(size_t Index = 1; Index + 1 < Boundaries.size(); ++Index)
        {
            Parts.push_back(ByteInterval->addBlock<gtirb::DataBlock>(
                Context, Boundaries[Index] - IntervalBegin,
                Boundaries[Index + 1] - Boundaries[Index]));
            ++SplitCount;
        }
        if(Alignment && Alignments)
            (*Alignments)[Owner->getUUID()] = *Alignment;
        if(Encoding && Encodings)
            for(gtirb::DataBlock *Part : Parts)
                (*Encodings)[Part->getUUID()] = *Encoding;

        for(const SavedSymbol &Item : Symbols)
        {
            gtirb::DataBlock *Referent = nullptr;
            for(gtirb::DataBlock *Part : Parts)
            {
                const uint64_t PartBegin =
                    static_cast<uint64_t>(*Part->getAddress());
                const uint64_t PartEnd = PartBegin + Part->getSize();
                if((!Item.AtEnd
                    && Item.Address == gtirb::Addr(PartBegin))
                   || (Item.AtEnd
                       && Item.Address == gtirb::Addr(PartEnd)))
                {
                    Referent = Part;
                    break;
                }
            }
            if(Referent)
                rebindIndexedSymbol(Module, Item.Symbol, Referent,
                                    Item.AtEnd, Item.Address,
                                    "splitAnalyzerControlFlowDataBoundaries");
        }
    }
    if(SplitCount != 0)
        std::cerr << "INFO: Split " << SplitCount
                  << " analyzer-confirmed control-flow data boundaries\n";
}

// A pointer table entry backed by a real PE HIGHLOW relocation proves that its
// value is an address which has to survive relayout.  When both analyzers put
// an explicit procedure and a complete instruction/basic-block lattice at
// that value, prefer that lattice atomically over a selected decode which
// crosses the entry.  The complete connected run is planned before changing
// any block so adjacent Delphi thunks cannot be repaired one at a time and
// leave an instruction operand stranded between partitions.
struct PeIa32PointerProcedureRepair
{
    uint64_t Entry;
    uint64_t End;
};

std::vector<PeIa32PointerProcedureRepair>
recoverPeIa32PointerBackedProcedureLattices(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program)
{
    std::vector<PeIa32PointerProcedureRepair> Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return Result;

    using AddressRange = std::pair<uint64_t, uint64_t>;
    const ModuleByteReader Reader(Module);
    std::set<uint64_t> HighlowRelocations;
    std::set<gtirb::Addr> HighlowRelocationAddresses;
    std::set<gtirb::Addr> RelocationTargets;
    if(const auto *Relocations =
           Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[Address, Type, Name, Addend, SymbolIndex, Section,
                         RelType] : *Relocations)
        {
            (void)Name;
            (void)Addend;
            (void)SymbolIndex;
            (void)Section;
            (void)RelType;
            if(Type == "HIGHLOW")
            {
                HighlowRelocations.insert(static_cast<uint64_t>(Address));
                HighlowRelocationAddresses.insert(gtirb::Addr(Address));
                if(const auto Target = Reader.read(Address, 4);
                   Target && Reader.mapped(*Target))
                    RelocationTargets.insert(gtirb::Addr(*Target));
            }
        }
    }

    // A complete Delphi TDmt proves more than an arbitrary relocated code
    // pointer: its selector array and every handler slot have a fixed loader-
    // backed layout.  Keep the handler targets as a separate strong set so a
    // procedure whose final RET was already split into a second CodeBlock can
    // be repaired without opening the same multi-block geometry to all vtable
    // and callback pointers.
    std::set<uint64_t> DynamicMethodHandlerTargets;
    const auto DynamicMethodTableRanges = findDelphiDynamicMethodTableRanges(
        Module, Reader, RelocationTargets, HighlowRelocationAddresses);
    for(const auto &[Begin, End] : DynamicMethodTableRanges)
    {
        const auto Count = Reader.read(Begin, 2);
        if(!Count)
            continue;
        const uint64_t PointerBegin = Begin + 2 + *Count * 2;
        if(PointerBegin > End || End - PointerBegin != *Count * 4)
            continue;
        for(uint64_t Slot = PointerBegin; Slot < End; Slot += 4)
            if(const auto Target = Reader.read(Slot, 4))
                DynamicMethodHandlerTargets.insert(*Target);
    }

    // A complete four-byte IDA data item and a PE HIGHLOW relocation are
    // independent evidence that the bytes are pointer storage.  Keep this
    // provenance separate from the selected block lattice: the lattice is
    // precisely what this pass repairs, so requiring it to have already
    // classified the slot as data makes genuine pointer-backed procedures
    // unreachable when a coarse CodeBlock swallowed the surrounding table.
    std::set<uint64_t> ExactIdaDwordItems;
    std::set<uint64_t> AmbiguousExactIdaDwordItems;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_exact_data_item_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 4)
            continue;
        if(!ExactIdaDwordItems.insert(Begin).second)
            AmbiguousExactIdaDwordItems.insert(Begin);
    }

    const auto IsExecutableAddress = [&](uint64_t Address) {
        for(const gtirb::Section &Section :
            Module.findSectionsOn(gtirb::Addr(Address)))
        {
            if(Section.isFlagSet(gtirb::SectionFlag::Loaded)
               && Section.isFlagSet(gtirb::SectionFlag::Initialized)
               && Section.isFlagSet(gtirb::SectionFlag::Executable))
                return true;
        }
        return false;
    };
    const auto IsStrongPointerStorage = [&](uint64_t Address) {
        if(Address > std::numeric_limits<uint64_t>::max() - 4)
            return false;
        bool LoadedInitialized = false;
        for(const gtirb::Section &Section :
            Module.findSectionsOn(gtirb::Addr(Address)))
        {
            if(Section.isFlagSet(gtirb::SectionFlag::Loaded)
               && Section.isFlagSet(gtirb::SectionFlag::Initialized))
                LoadedInitialized = true;
        }
        if(!LoadedInitialized)
            return false;

        // Delphi and MSVC both place some vtables/thunk tables in executable
        // PE sections.  Section execute permission therefore says nothing
        // about whether this particular relocated DWORD is pointer storage.
        // Require the final selected geometry to give all four bytes one
        // unambiguous positive DataBlock owner and no positive CodeBlock
        // owner instead.
        gtirb::DataBlock *Owner = nullptr;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Address)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin <= Address && Address - Begin <= Block.getSize()
               && 4 <= Block.getSize() - (Address - Begin))
            {
                if(Owner && Owner != &Block)
                    return false;
                Owner = &Block;
            }
        }
        if(!Owner)
            return false;
        for(uint64_t Byte = Address; Byte < Address + 4; ++Byte)
        {
            for(const gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Byte)))
                if(Block.getSize() != 0)
                    return false;
        }
        return true;
    };

    // A loader-relocated DWORD in unambiguous selected data is independent
    // evidence for its stored target even when an analyzer did not classify
    // the field as a pointer slot.  The latter remains a useful stronger
    // subset, but it is not required for an explicit PROC whose complete raw
    // instruction lattice is proved below.
    std::set<uint64_t> RelocatedPointerTargets;
    size_t ExactIdaRelocatedSlots = 0;
    size_t ExactIdaMappedExecutableTargets = 0;
    for(uint64_t Slot : HighlowRelocations)
    {
        const bool ExactIdaPointerStorage =
            ExactIdaDwordItems.count(Slot) != 0
            && AmbiguousExactIdaDwordItems.count(Slot) == 0;
        if(ExactIdaPointerStorage)
            ++ExactIdaRelocatedSlots;
        if(!ExactIdaPointerStorage && !IsStrongPointerStorage(Slot))
            continue;
        const auto RawTarget = Reader.read(Slot, 4);
        if(RawTarget && Reader.mapped(*RawTarget)
           && IsExecutableAddress(*RawTarget))
        {
            RelocatedPointerTargets.insert(*RawTarget);
            if(ExactIdaPointerStorage)
                ++ExactIdaMappedExecutableTargets;
        }
    }

    std::set<uint64_t> StrongPointerTargets;
    for(auto &Tuple : *Program.getRelation("analyzer_pointer_slot"))
    {
        gtirb::Addr SlotAddress, TargetAddress;
        uint64_t Size;
        Tuple >> SlotAddress >> TargetAddress >> Size;
        const uint64_t Slot = static_cast<uint64_t>(SlotAddress);
        const uint64_t Target = static_cast<uint64_t>(TargetAddress);
        if(Size != 4 || HighlowRelocations.count(Slot) == 0
           || !IsStrongPointerStorage(Slot)
           || !IsExecutableAddress(Target))
            continue;
        const auto RawTarget = Reader.read(Slot, 4);
        if(RawTarget && *RawTarget == Target && Reader.mapped(Target))
            StrongPointerTargets.insert(Target);
    }

    std::set<uint64_t> ProcedureStarts;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_procedure_start_final"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        ProcedureStarts.insert(static_cast<uint64_t>(Address));
    }

    std::map<uint64_t, uint64_t> IdaProcedureExtents;
    std::set<uint64_t> AmbiguousIdaProcedureExtents;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_procedure_extent_final"))
    {
        gtirb::Addr BeginAddress, EndAddress;
        Tuple >> BeginAddress >> EndAddress;
        const uint64_t Begin = static_cast<uint64_t>(BeginAddress);
        const uint64_t End = static_cast<uint64_t>(EndAddress);
        if(Begin >= End || End - Begin > 4096)
            continue;
        auto [It, Inserted] = IdaProcedureExtents.emplace(Begin, End);
        if(!Inserted && It->second != End)
            AmbiguousIdaProcedureExtents.insert(Begin);
    }
    std::map<uint64_t, std::set<uint64_t>> IdaProcedureInstructionStarts;
    for(auto &Tuple :
        *Program.getRelation(
            "analyzer_ida_procedure_instruction_start_final"))
    {
        gtirb::Addr InstructionAddress, OwnerAddress;
        Tuple >> InstructionAddress >> OwnerAddress;
        IdaProcedureInstructionStarts[static_cast<uint64_t>(OwnerAddress)]
            .insert(static_cast<uint64_t>(InstructionAddress));
    }

    // Most relocated procedure pointers already name the beginning of a
    // selected CodeBlock.  Re-decoding all of them is both expensive and
    // unnecessary.  A repair candidate must instead expose an actual lattice
    // conflict at its entry: a positive code block crosses the entry, or data
    // currently owns it, and no positive CodeBlock already begins there.
    const auto EntryNeedsRepair = [&](uint64_t Entry) {
        bool ExactCodeStart = false;
        bool CrossingCode = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Entry)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin == Entry)
                ExactCodeStart = true;
            else if(Begin < Entry && Entry - Begin < Block.getSize())
                CrossingCode = true;
        }
        if(ExactCodeStart)
            return false;
        if(CrossingCode)
            return true;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Entry)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin <= Entry && Entry - Begin < Block.getSize())
                return true;
        }
        return false;
    };

    std::map<uint64_t, uint64_t> AnalyzerBlocks;
    std::set<uint64_t> AmbiguousAnalyzerBlocks;
    for(auto &Tuple : *Program.getRelation("analyzer_code_block_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size == 0 || Begin > std::numeric_limits<uint64_t>::max() - Size)
            continue;
        auto [It, Inserted] = AnalyzerBlocks.emplace(Begin, Size);
        if(!Inserted && It->second != Size)
            AmbiguousAnalyzerBlocks.insert(Begin);
    }
    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size == 0 || Begin > std::numeric_limits<uint64_t>::max() - Size)
            continue;
        auto [It, Inserted] = AnalyzerInstructions.emplace(Begin, Size);
        if(!Inserted && It->second != Size)
            It->second = 0;
    }

    const auto MergeRanges = [](std::vector<AddressRange> Ranges) {
        std::sort(Ranges.begin(), Ranges.end());
        std::vector<AddressRange> Merged;
        for(const AddressRange &Range : Ranges)
        {
            if(Range.first >= Range.second)
                continue;
            if(Merged.empty() || Merged.back().second < Range.first)
                Merged.push_back(Range);
            else
                Merged.back().second =
                    std::max(Merged.back().second, Range.second);
        }
        return Merged;
    };
    std::vector<AddressRange> IdaDataRanges;
    const auto AddRelationRanges = [&](const char *Name) {
        for(auto &Tuple : *Program.getRelation(Name))
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Begin = static_cast<uint64_t>(Address);
            if(Size != 0
               && Begin <= std::numeric_limits<uint64_t>::max() - Size)
                IdaDataRanges.emplace_back(Begin, Begin + Size);
        }
    };
    AddRelationRanges("analyzer_ida_exact_data_item_final");
    AddRelationRanges("analyzer_ida_explicit_data_run_final");
    IdaDataRanges = MergeRanges(std::move(IdaDataRanges));
    const auto IsIdaDataCovered = [&](uint64_t Begin, uint64_t End) {
        auto It = std::upper_bound(
            IdaDataRanges.begin(), IdaDataRanges.end(), Begin,
            [](uint64_t Address, const AddressRange &Range) {
                return Address < Range.first;
            });
        if(It == IdaDataRanges.begin())
            return false;
        --It;
        return It->first <= Begin && End <= It->second;
    };

    std::vector<AddressRange> PointerRecords;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_pointer_record_overlap_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        if(Size != 0
           && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            PointerRecords.emplace_back(Begin, Begin + Size);
    }
    PointerRecords = MergeRanges(std::move(PointerRecords));
    const auto HasPointerRecordOverlap = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            PointerRecords.begin(), PointerRecords.end(), Begin,
            [](const AddressRange &Range, uint64_t Address) {
                return Range.second <= Address;
            });
        return It != PointerRecords.end() && It->first < End;
    };
    std::set<uint64_t> JumpTableEntries;
    if(auto *Relation =
           Program.getRelation("analyzer_jump_table_entry_start"))
    {
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Address;
            Tuple >> Address;
            JumpTableEntries.insert(static_cast<uint64_t>(Address));
        }
    }

    csh Decoder = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Decoder) != CS_ERR_OK)
        return Result;
    cs_option(Decoder, CS_OPT_DETAIL, CS_OPT_ON);

    const auto HasExactRawLattice = [&](uint64_t Begin, uint64_t End,
                                        const auto &MatchesInstruction) {
        if(Begin >= End || End - Begin > 4096)
            return false;
        std::vector<uint8_t> Bytes;
        Bytes.reserve(static_cast<size_t>(End - Begin));
        for(uint64_t Address = Begin; Address < End; ++Address)
        {
            const auto Byte = Reader.read(Address, 1);
            if(!Byte)
                return false;
            Bytes.push_back(static_cast<uint8_t>(*Byte));
        }
        cs_insn *Decoded = nullptr;
        const size_t Count = cs_disasm(
            Decoder, Bytes.data(), Bytes.size(), Begin, 0, &Decoded);
        uint64_t Cursor = Begin;
        bool Exact = Count != 0;
        std::set<uint64_t> ExactFourByteSlots;
        for(size_t Index = 0; Exact && Index < Count; ++Index)
        {
            const cs_insn &Instruction = Decoded[Index];
            if(Instruction.address != Cursor || Instruction.size == 0
               || !MatchesInstruction(Instruction.address,
                                      Instruction.size)
               || Instruction.address
                      > std::numeric_limits<uint64_t>::max()
                            - Instruction.size)
            {
                Exact = false;
                break;
            }
            if(Instruction.detail)
            {
                const cs_x86 &X86 = Instruction.detail->x86;
                if(X86.encoding.imm_size == 4)
                    ExactFourByteSlots.insert(
                        Instruction.address + X86.encoding.imm_offset);
                if(X86.encoding.disp_size == 4)
                    ExactFourByteSlots.insert(
                        Instruction.address + X86.encoding.disp_offset);
            }
            Cursor += Instruction.size;
        }
        Exact = Exact && Cursor == End;
        if(Exact)
        {
            const uint64_t SearchBegin = Begin >= 3 ? Begin - 3 : 0;
            auto Relocation = HighlowRelocations.lower_bound(SearchBegin);
            for(; Relocation != HighlowRelocations.end()
                  && *Relocation < End;
                ++Relocation)
            {
                const uint64_t Slot = *Relocation;
                if(Slot > std::numeric_limits<uint64_t>::max() - 4
                   || Slot + 4 <= Begin)
                    continue;
                if(Slot < Begin || Slot + 4 > End
                   || ExactFourByteSlots.count(Slot) == 0)
                {
                    Exact = false;
                    break;
                }
            }
        }
        if(Decoded)
            cs_free(Decoded, Count);
        return Exact;
    };
    const auto HasExactAnalyzerLattice = [&](uint64_t Begin, uint64_t End) {
        return HasExactRawLattice(
            Begin, End, [&](uint64_t Address, uint64_t Size) {
                auto Analyzer = AnalyzerInstructions.find(Address);
                return Analyzer != AnalyzerInstructions.end()
                       && Analyzer->second == Size;
            });
    };
    const auto HasExactIdaProcedureLattice = [&](uint64_t Begin,
                                                 uint64_t End) {
        auto Owner = IdaProcedureInstructionStarts.find(Begin);
        if(Owner == IdaProcedureInstructionStarts.end()
           || Owner->second.empty() || *Owner->second.begin() != Begin)
            return false;
        size_t DecodedInstructions = 0;
        const bool Exact = HasExactRawLattice(
            Begin, End, [&](uint64_t Address, uint64_t Size) {
                (void)Size;
                ++DecodedInstructions;
                return Owner->second.count(Address) != 0;
            });
        return Exact && DecodedInstructions == Owner->second.size();
    };

    struct AnalyzerCandidate
    {
        uint64_t Begin;
        uint64_t End;
        bool CollapsedReturn;
    };
    std::map<uint64_t, AnalyzerCandidate> CandidatesByEntry;
    size_t RelocatedProcedureStarts = 0;
    size_t ConflictingProcedureStarts = 0;
    size_t ExactIdaProcedureCandidates = 0;
    size_t CollapsedReturnFacts = 0;
    size_t RelocatedCollapsedReturns = 0;
    size_t ConflictingCollapsedReturns = 0;
    size_t ExactCollapsedReturnCandidates = 0;

    // A one-instruction collapsed function is not present in the Ghidra
    // instruction relation by construction.  Accept only architectural RET
    // encodings whose exact entry is the value of a real loader relocation;
    // the same atomic fragment checks below must still prove the surrounding
    // bytes to be data rather than a competing code lattice.
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_collapsed_function_final"))
    {
        gtirb::Addr EntryAddress;
        uint64_t Size;
        Tuple >> EntryAddress >> Size;
        const uint64_t Entry = static_cast<uint64_t>(EntryAddress);
        ++CollapsedReturnFacts;
        if(RelocatedPointerTargets.count(Entry) == 0)
            continue;
        ++RelocatedCollapsedReturns;
        if(!EntryNeedsRepair(Entry))
            continue;
        ++ConflictingCollapsedReturns;
        if(JumpTableEntries.count(Entry) != 0
           || (Size != 1 && Size != 3)
           || Entry > std::numeric_limits<uint64_t>::max() - Size
           || HasPointerRecordOverlap(Entry, Entry + Size))
            continue;
        const auto Encoding = Reader.read(Entry, Size);
        const bool IsReturn =
            Encoding
            && ((Size == 1 && static_cast<uint8_t>(*Encoding) == 0xc3)
                || (Size == 3
                    && static_cast<uint8_t>(*Encoding) == 0xc2));
        if(IsReturn)
        {
            CandidatesByEntry.emplace(
                Entry, AnalyzerCandidate{Entry, Entry + Size, true});
            ++ExactCollapsedReturnCandidates;
        }
    }

    for(uint64_t Entry : ProcedureStarts)
    {
        if(RelocatedPointerTargets.count(Entry) != 0
           && AmbiguousIdaProcedureExtents.count(Entry) == 0)
        {
            ++RelocatedProcedureStarts;
            if(!EntryNeedsRepair(Entry))
                continue;
            ++ConflictingProcedureStarts;
            auto Extent = IdaProcedureExtents.find(Entry);
            if(Extent != IdaProcedureExtents.end()
               && JumpTableEntries.count(Entry) == 0
               && !HasPointerRecordOverlap(Entry, Extent->second)
               && HasExactIdaProcedureLattice(Entry, Extent->second))
            {
                CandidatesByEntry.emplace(
                    Entry, AnalyzerCandidate{Entry, Extent->second, false});
                ++ExactIdaProcedureCandidates;
                continue;
            }
        }

        auto Block = AnalyzerBlocks.find(Entry);
        if(StrongPointerTargets.count(Entry) == 0
           || !EntryNeedsRepair(Entry)
           || AmbiguousAnalyzerBlocks.count(Entry) != 0
           || Block == AnalyzerBlocks.end()
           || AnalyzerInstructions.count(Entry) == 0
           || JumpTableEntries.count(Entry) != 0)
            continue;
        const uint64_t End = Entry + Block->second;
        if(HasPointerRecordOverlap(Entry, End)
           || !HasExactAnalyzerLattice(Entry, End))
            continue;
        CandidatesByEntry.emplace(Entry,
                                  AnalyzerCandidate{Entry, End, false});
    }
    std::vector<AnalyzerCandidate> Candidates;
    Candidates.reserve(CandidatesByEntry.size());
    for(const auto &[Entry, Candidate] : CandidatesByEntry)
    {
        (void)Entry;
        Candidates.push_back(Candidate);
    }
    std::sort(Candidates.begin(), Candidates.end(),
              [](const AnalyzerCandidate &Left,
                 const AnalyzerCandidate &Right) {
                  return std::tie(Left.Begin, Left.End)
                       < std::tie(Right.Begin, Right.End);
              });
    Candidates.erase(
        std::unique(Candidates.begin(), Candidates.end(),
                    [](const AnalyzerCandidate &Left,
                       const AnalyzerCandidate &Right) {
                        return Left.Begin == Right.Begin
                               && Left.End == Right.End;
                    }),
        Candidates.end());

    std::vector<std::vector<AnalyzerCandidate>> Groups;
    for(const AnalyzerCandidate &Candidate : Candidates)
    {
        if(Groups.empty()
           || Groups.back().back().End != Candidate.Begin)
            Groups.push_back({Candidate});
        else
            Groups.back().push_back(Candidate);
    }

    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    size_t RepairedGroups = 0;
    size_t RepairedBlocks = 0;
    size_t RebasedLocalSymbols = 0;
    size_t RejectedCoverage = 0;
    size_t RejectedComplexGeometry = 0;
    size_t RejectedFragments = 0;
    size_t RejectedSymbols = 0;
    for(const std::vector<AnalyzerCandidate> &Group : Groups)
    {
        const uint64_t GroupBegin = Group.front().Begin;
        const uint64_t GroupEnd = Group.back().End;
        if(GroupEnd - GroupBegin > 4096)
        {
            ++RejectedCoverage;
            continue;
        }

        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(GroupBegin));
        gtirb::ByteInterval *ByteInterval = nullptr;
        size_t IntervalMatches = 0;
        for(gtirb::ByteInterval &Interval : Intervals)
        {
            if(!Interval.getAddress())
                continue;
            const uint64_t IntervalBegin =
                static_cast<uint64_t>(*Interval.getAddress());
            if(GroupBegin >= IntervalBegin
               && GroupEnd <= IntervalBegin + Interval.getInitializedSize())
            {
                ByteInterval = &Interval;
                ++IntervalMatches;
            }
        }
        if(IntervalMatches != 1 || !ByteInterval
           || !ByteInterval->getAddress())
        {
            ++RejectedCoverage;
            continue;
        }
        const uint64_t IntervalBegin =
            static_cast<uint64_t>(*ByteInterval->getAddress());

        struct OldBlock
        {
            gtirb::Node *Node;
            uint64_t Begin;
            uint64_t End;
            bool Code;
            gtirb::DecodeMode DecodeMode;
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
        };
        std::vector<OldBlock> OldBlocks;
        std::vector<AddressRange> Coverage;
        const auto AddOldBlock = [&](gtirb::Node *Node, uint64_t Begin,
                                     uint64_t End, bool Code,
                                     gtirb::DecodeMode DecodeMode) {
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
            if(Alignments)
                if(auto It = Alignments->find(Node->getUUID());
                   It != Alignments->end())
                    Alignment = It->second;
            if(!Code && Encodings)
                if(auto It = Encodings->find(Node->getUUID());
                   It != Encodings->end())
                    Encoding = It->second;
            OldBlocks.push_back(
                {Node, Begin, End, Code, DecodeMode, Alignment, Encoding});
            Coverage.emplace_back(std::max(Begin, GroupBegin),
                                  std::min(End, GroupEnd));
        };
        for(gtirb::CodeBlock &Block : ByteInterval->code_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin < GroupEnd && GroupBegin < End)
                AddOldBlock(&Block, Begin, End, true,
                            Block.getDecodeMode());
        }
        for(gtirb::DataBlock &Block : ByteInterval->data_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin < GroupEnd && GroupBegin < End)
                AddOldBlock(&Block, Begin, End, false,
                            gtirb::DecodeMode::Default);
        }
        std::sort(Coverage.begin(), Coverage.end());
        uint64_t CoveredThrough = GroupBegin;
        for(const AddressRange &Range : Coverage)
        {
            if(Range.first > CoveredThrough)
                break;
            CoveredThrough = std::max(CoveredThrough, Range.second);
        }
        if(OldBlocks.empty() || CoveredThrough != GroupEnd)
        {
            ++RejectedCoverage;
            continue;
        }

        // Accept one unambiguous swallowed procedure lattice.  The selected
        // prefix block must cross the true entry and the bytes before the
        // entry must independently be IDA data.  A recursive-descent split at
        // a later instruction boundary is harmless and must not make the
        // procedure unreachable: retain a contiguous chain of positive code
        // blocks when every internal boundary is an exact instruction start
        // in this same IDA procedure.  Reject overlaps, gaps, data fragments,
        // and blocks which escape the proved procedure extent.
        OldBlock *CrossingOwner = nullptr;
        const bool IsCollapsedReturn =
            Group.size() == 1 && Group.front().CollapsedReturn;
        bool CompatibleSelectedChain =
            Group.size() == 1
            && ((IsCollapsedReturn && OldBlocks.size() == 1)
                || (!IsCollapsedReturn
                    && (OldBlocks.size() == 1
                        || DynamicMethodHandlerTargets.count(GroupBegin) != 0)));
        auto IdaStarts = IdaProcedureInstructionStarts.find(GroupBegin);
        if(CompatibleSelectedChain && !IsCollapsedReturn
           && IdaStarts == IdaProcedureInstructionStarts.end())
            CompatibleSelectedChain = false;
        std::vector<OldBlock *> OrderedOldBlocks;
        OrderedOldBlocks.reserve(OldBlocks.size());
        for(OldBlock &Block : OldBlocks)
            OrderedOldBlocks.push_back(&Block);
        std::sort(
            OrderedOldBlocks.begin(), OrderedOldBlocks.end(),
            [](const OldBlock *Left, const OldBlock *Right) {
                return std::tie(Left->Begin, Left->End, Left->Code)
                     < std::tie(Right->Begin, Right->End, Right->Code);
            });
        for(OldBlock *Block : OrderedOldBlocks)
        {
            if(Block->Begin < GroupBegin && GroupBegin < Block->End)
            {
                if(CrossingOwner || !Block->Code)
                    CompatibleSelectedChain = false;
                CrossingOwner = Block;
            }
            else if(Block->Begin >= GroupBegin)
            {
                if(IsCollapsedReturn || !Block->Code
                   || Block->End > GroupEnd
                   || Block->Begin == GroupBegin
                   || IdaStarts == IdaProcedureInstructionStarts.end()
                   || !IdaStarts->second.count(Block->Begin)
                   || (Block->End != GroupEnd
                       && !IdaStarts->second.count(Block->End)))
                    CompatibleSelectedChain = false;
            }
            else
                CompatibleSelectedChain = false;
        }
        if(CompatibleSelectedChain && CrossingOwner)
        {
            uint64_t Cursor = std::min(CrossingOwner->End, GroupEnd);
            for(const OldBlock *Block : OrderedOldBlocks)
            {
                if(Block == CrossingOwner)
                    continue;
                if(Block->Begin != Cursor || Block->End <= Cursor)
                {
                    CompatibleSelectedChain = false;
                    break;
                }
                Cursor = Block->End;
            }
            CompatibleSelectedChain = CompatibleSelectedChain
                                      && Cursor == GroupEnd;
        }
        if(!CompatibleSelectedChain || !CrossingOwner
           || !IsIdaDataCovered(CrossingOwner->Begin, GroupBegin))
        {
            ++RejectedComplexGeometry;
            continue;
        }

        bool AlreadyExact = true;
        for(const AnalyzerCandidate &Candidate : Group)
        {
            size_t ExactBlocks = 0;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksAt(gtirb::Addr(Candidate.Begin)))
            {
                if(Block.getAddress()
                   && static_cast<uint64_t>(*Block.getAddress())
                          == Candidate.Begin
                   && Block.getSize() == Candidate.End - Candidate.Begin)
                    ++ExactBlocks;
            }
            AlreadyExact = AlreadyExact && ExactBlocks == 1;
        }
        if(AlreadyExact)
        {
            for(const OldBlock &Block : OldBlocks)
            {
                const bool Desired = Block.Code
                    && std::any_of(
                        Group.begin(), Group.end(),
                        [&](const AnalyzerCandidate &Candidate) {
                            return Block.Begin == Candidate.Begin
                                   && Block.End == Candidate.End;
                        });
                if(!Desired)
                {
                    AlreadyExact = false;
                    break;
                }
            }
        }
        if(AlreadyExact)
            continue;

        struct PlannedBlock
        {
            uint64_t Begin;
            uint64_t End;
            bool Code;
            gtirb::DecodeMode DecodeMode;
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
            gtirb::Node *Reuse{nullptr};
            gtirb::Node *Node{nullptr};
        };
        std::vector<PlannedBlock> Planned;
        std::set<gtirb::UUID> AffectedUuids;
        for(const OldBlock &Block : OldBlocks)
            AffectedUuids.insert(Block.Node->getUUID());
        for(const AnalyzerCandidate &Candidate : Group)
        {
            std::set<uint64_t> Boundaries{Candidate.Begin, Candidate.End};
            auto CandidateIdaStarts =
                IdaProcedureInstructionStarts.find(Candidate.Begin);
            for(const OldBlock &Block : OldBlocks)
            {
                if(!Block.Code)
                    continue;
                if(Candidate.Begin < Block.Begin
                   && Block.Begin < Candidate.End
                   && CandidateIdaStarts
                          != IdaProcedureInstructionStarts.end()
                   && CandidateIdaStarts->second.count(Block.Begin))
                    Boundaries.insert(Block.Begin);
                if(Candidate.Begin < Block.End
                   && Block.End < Candidate.End
                   && CandidateIdaStarts
                          != IdaProcedureInstructionStarts.end()
                   && CandidateIdaStarts->second.count(Block.End))
                    Boundaries.insert(Block.End);
            }
            for(gtirb::Symbol &Symbol : Module.symbols())
            {
                const gtirb::Node *Referent =
                    Symbol.getReferent<gtirb::CodeBlock>();
                if(!Referent)
                    Referent = Symbol.getReferent<gtirb::DataBlock>();
                if(!Referent
                   || AffectedUuids.count(Referent->getUUID()) == 0)
                    continue;
                const auto Address = Symbol.getAddress();
                if(!Address)
                    continue;
                const uint64_t Value = static_cast<uint64_t>(*Address);
                if(Value <= Candidate.Begin || Value >= Candidate.End)
                    continue;
                const bool IsInstructionStart =
                    AnalyzerInstructions.count(Value) != 0
                    || (CandidateIdaStarts
                            != IdaProcedureInstructionStarts.end()
                        && CandidateIdaStarts->second.count(Value) != 0);
                if(IsInstructionStart)
                    Boundaries.insert(Value);
            }
            for(auto Boundary = Boundaries.begin();
                std::next(Boundary) != Boundaries.end(); ++Boundary)
            {
                Planned.push_back(
                    {*Boundary, *std::next(Boundary), true,
                     gtirb::DecodeMode::Default, std::nullopt,
                     std::nullopt});
            }
        }

        bool ValidFragments = true;
        for(const OldBlock &Block : OldBlocks)
        {
            const auto AddOutside = [&](uint64_t Begin, uint64_t End) {
                if(!ValidFragments || Begin >= End)
                    return;
                bool Code = Block.Code;
                if(Code && !HasExactAnalyzerLattice(Begin, End))
                {
                    if(!IsIdaDataCovered(Begin, End))
                    {
                        ValidFragments = false;
                        return;
                    }
                    Code = false;
                }
                Planned.push_back(
                    {Begin, End, Code, Block.DecodeMode, Block.Alignment,
                     Code ? std::nullopt : Block.Encoding});
            };
            AddOutside(Block.Begin, std::min(Block.End, GroupBegin));
            AddOutside(std::max(Block.Begin, GroupEnd), Block.End);
        }
        if(!ValidFragments)
        {
            ++RejectedFragments;
            continue;
        }
        std::sort(Planned.begin(), Planned.end(),
                  [](const PlannedBlock &Left, const PlannedBlock &Right) {
                      return std::tie(Left.Begin, Left.End, Left.Code)
                           < std::tie(Right.Begin, Right.End, Right.Code);
                  });
        Planned.erase(
            std::unique(Planned.begin(), Planned.end(),
                        [](const PlannedBlock &Left,
                           const PlannedBlock &Right) {
                            return Left.Begin == Right.Begin
                                   && Left.End == Right.End
                                   && Left.Code == Right.Code;
                        }),
            Planned.end());
        for(size_t Index = 1; Index < Planned.size(); ++Index)
        {
            if(Planned[Index].Begin < Planned[Index - 1].End)
            {
                ValidFragments = false;
                break;
            }
        }
        if(!ValidFragments)
        {
            ++RejectedFragments;
            continue;
        }

        std::set<gtirb::UUID> ReusedUuids;
        for(PlannedBlock &Plan : Planned)
        {
            OldBlock *Best = nullptr;
            for(OldBlock &Old : OldBlocks)
            {
                if(Old.Begin != Plan.Begin || Old.Code != Plan.Code
                   || ReusedUuids.count(Old.Node->getUUID()) != 0)
                    continue;
                if(!Best || (Old.End == Plan.End && Best->End != Plan.End))
                    Best = &Old;
            }
            if(Best)
            {
                Plan.Reuse = Best->Node;
                Plan.DecodeMode = Best->DecodeMode;
                if(!Plan.Alignment)
                    Plan.Alignment = Best->Alignment;
                if(!Plan.Encoding)
                    Plan.Encoding = Best->Encoding;
                ReusedUuids.insert(Best->Node->getUUID());
            }
            else
            {
                for(const OldBlock &Old : OldBlocks)
                {
                    if(Old.Begin == Plan.Begin && Old.Alignment)
                    {
                        Plan.Alignment = Old.Alignment;
                        break;
                    }
                }
            }
        }

        struct ExpressionRewrite
        {
            gtirb::ByteInterval *Interval;
            uint64_t Offset;
            int64_t Addend;
            gtirb::Symbol *Symbol;
            gtirb::SymAttributeSet Attributes;
        };
        struct SymbolBinding
        {
            gtirb::Symbol *Symbol;
            gtirb::Addr Address;
            bool AtEnd;
            size_t PlanIndex;
            bool Interior;
            std::vector<ExpressionRewrite> Rewrites;
        };
        const std::set<gtirb::UUID> &RemovedUuids = AffectedUuids;
        std::vector<SymbolBinding> Bindings;
        bool ValidSymbols = true;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            const gtirb::Node *Referent =
                Symbol.getReferent<gtirb::CodeBlock>();
            if(!Referent)
                Referent = Symbol.getReferent<gtirb::DataBlock>();
            if(!Referent || RemovedUuids.count(Referent->getUUID()) == 0)
                continue;
            const auto Address = Symbol.getAddress();
            if(!Address)
            {
                ValidSymbols = false;
                break;
            }
            const uint64_t Value = static_cast<uint64_t>(*Address);
            std::vector<size_t> Matches;
            for(size_t Index = 0; Index < Planned.size(); ++Index)
            {
                if((!Symbol.getAtEnd() && Planned[Index].Begin == Value)
                   || (Symbol.getAtEnd() && Planned[Index].End == Value))
                    Matches.push_back(Index);
            }
            bool Interior = false;
            if(Matches.empty() && !Symbol.getAtEnd()
               && (Symbol.getName().rfind(".L_", 0) == 0
                   || Symbol.getName().rfind("$L_", 0) == 0))
            {
                for(size_t Index = 0; Index < Planned.size(); ++Index)
                {
                    if(Planned[Index].Begin < Value
                       && Value < Planned[Index].End)
                        Matches.push_back(Index);
                }
                Interior = Matches.size() == 1;
            }
            if(Matches.size() != 1)
            {
                ValidSymbols = false;
                break;
            }

            SymbolBinding Binding{&Symbol, *Address, Symbol.getAtEnd(),
                                  Matches.front(), Interior, {}};
            if(Interior)
            {
                const uint64_t Delta = Value - Planned[Matches.front()].Begin;
                if(Delta
                   > static_cast<uint64_t>(
                       std::numeric_limits<int64_t>::max()))
                {
                    ValidSymbols = false;
                    break;
                }
                for(gtirb::ByteInterval &Interval : Module.byte_intervals())
                {
                    for(auto Expression : Interval.symbolic_expressions())
                    {
                        const uint64_t Offset = Expression.getOffset();
                        const auto &ValueExpression =
                            Expression.getSymbolicExpression();
                        if(const auto *ValueConst =
                               std::get_if<gtirb::SymAddrConst>(
                                   &ValueExpression))
                        {
                            if(ValueConst->Sym != &Symbol)
                                continue;
                            if(ValueConst->Offset
                               > std::numeric_limits<int64_t>::max()
                                     - static_cast<int64_t>(Delta))
                            {
                                ValidSymbols = false;
                                break;
                            }
                            Binding.Rewrites.push_back(
                                {&Interval, Offset,
                                 ValueConst->Offset
                                     + static_cast<int64_t>(Delta),
                                 &Symbol, ValueConst->Attributes});
                        }
                        else if(const auto *ValuePair =
                                    std::get_if<gtirb::SymAddrAddr>(
                                        &ValueExpression);
                                ValuePair
                                && (ValuePair->Sym1 == &Symbol
                                    || ValuePair->Sym2 == &Symbol))
                        {
                            ValidSymbols = false;
                            break;
                        }
                    }
                    if(!ValidSymbols)
                        break;
                }
            }
            if(!ValidSymbols)
                break;
            Bindings.push_back(std::move(Binding));
        }
        if(!ValidSymbols)
        {
            ++RejectedSymbols;
            continue;
        }

        for(const SymbolBinding &Binding : Bindings)
        {
            if(!Module.removeSymbol(Binding.Symbol))
                throw std::runtime_error(
                    "pointer procedure repair: failed to detach symbol");
            Binding.Symbol->setAtEnd(false);
            Binding.Symbol->setAddress(Binding.Address);
            Module.addSymbol(Binding.Symbol);
        }
        for(const OldBlock &Block : OldBlocks)
        {
            if(Alignments)
                Alignments->erase(Block.Node->getUUID());
            if(Encodings)
                Encodings->erase(Block.Node->getUUID());
            const gtirb::ChangeStatus Removed =
                Block.Code
                    ? ByteInterval->removeBlock(
                          gtirb::dyn_cast<gtirb::CodeBlock>(Block.Node))
                    : ByteInterval->removeBlock(
                          gtirb::dyn_cast<gtirb::DataBlock>(Block.Node));
            if(Removed != gtirb::ChangeStatus::Accepted)
                throw std::runtime_error(
                    "pointer procedure repair: failed to remove old block");
        }
        for(PlannedBlock &Plan : Planned)
        {
            if(Plan.Code)
            {
                auto *Block =
                    gtirb::dyn_cast_or_null<gtirb::CodeBlock>(Plan.Reuse);
                if(Block)
                {
                    Block->setSize(Plan.End - Plan.Begin);
                    if(ByteInterval->addBlock(Plan.Begin - IntervalBegin,
                                               Block)
                       != gtirb::ChangeStatus::Accepted)
                        throw std::runtime_error(
                            "pointer procedure repair: failed to reuse code block");
                }
                else
                    Block = ByteInterval->addBlock<gtirb::CodeBlock>(
                        Context, Plan.Begin - IntervalBegin,
                        Plan.End - Plan.Begin, Plan.DecodeMode);
                Plan.Node = Block;
            }
            else
            {
                auto *Block =
                    gtirb::dyn_cast_or_null<gtirb::DataBlock>(Plan.Reuse);
                if(Block)
                {
                    Block->setSize(Plan.End - Plan.Begin);
                    if(ByteInterval->addBlock(Plan.Begin - IntervalBegin,
                                               Block)
                       != gtirb::ChangeStatus::Accepted)
                        throw std::runtime_error(
                            "pointer procedure repair: failed to reuse data block");
                }
                else
                    Block = ByteInterval->addBlock<gtirb::DataBlock>(
                        Context, Plan.Begin - IntervalBegin,
                        Plan.End - Plan.Begin);
                Plan.Node = Block;
            }
            if(Plan.Alignment && Alignments)
                (*Alignments)[Plan.Node->getUUID()] = *Plan.Alignment;
            if(!Plan.Code && Plan.Encoding && Encodings)
                (*Encodings)[Plan.Node->getUUID()] = *Plan.Encoding;
        }

        for(const SymbolBinding &Binding : Bindings)
        {
            PlannedBlock &Plan = Planned[Binding.PlanIndex];
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Plan.Node))
                rebindIndexedSymbol(
                    Module, Binding.Symbol, Code,
                    Binding.Interior ? false : Binding.AtEnd,
                    Binding.Interior ? gtirb::Addr(Plan.Begin)
                                     : Binding.Address,
                    "pointer-backed procedure repair");
            else if(auto *Data =
                        gtirb::dyn_cast<gtirb::DataBlock>(Plan.Node))
                rebindIndexedSymbol(
                    Module, Binding.Symbol, Data,
                    Binding.Interior ? false : Binding.AtEnd,
                    Binding.Interior ? gtirb::Addr(Plan.Begin)
                                     : Binding.Address,
                    "pointer-backed procedure repair");
            for(const ExpressionRewrite &Rewrite : Binding.Rewrites)
            {
                Rewrite.Interval->removeSymbolicExpression(Rewrite.Offset);
                Rewrite.Interval->addSymbolicExpression<gtirb::SymAddrConst>(
                    Rewrite.Offset, Rewrite.Addend, Rewrite.Symbol,
                    Rewrite.Attributes);
            }
            if(Binding.Interior)
                ++RebasedLocalSymbols;
        }

        for(const AnalyzerCandidate &Candidate : Group)
            Result.push_back({Candidate.Begin, Candidate.End});
        ++RepairedGroups;
        RepairedBlocks += Group.size();
    }
    cs_close(&Decoder);
    std::cerr << "INFO: Pointer-backed procedure lattice repair: "
              << RepairedGroups << " groups, " << RepairedBlocks
              << " analyzer blocks, " << RebasedLocalSymbols
              << " rebased local anchors; HIGHLOW slots "
              << HighlowRelocations.size() << ", exact IDA DWORDs "
              << ExactIdaDwordItems.size() << ", exact IDA/HIGHLOW slots "
              << ExactIdaRelocatedSlots << ", mapped executable targets "
              << ExactIdaMappedExecutableTargets << ", procedure targets "
              << RelocatedProcedureStarts << ", geometry conflicts "
              << ConflictingProcedureStarts << ", exact candidates "
              << ExactIdaProcedureCandidates << ", procedure extents "
              << IdaProcedureExtents.size() << ", instruction owners "
              << IdaProcedureInstructionStarts.size() << ", collapsed RETs "
              << CollapsedReturnFacts << '/' << RelocatedCollapsedReturns
              << '/' << ConflictingCollapsedReturns << '/'
              << ExactCollapsedReturnCandidates
              << "; rejected coverage "
              << RejectedCoverage << ", complex geometry "
              << RejectedComplexGeometry << ", fragments "
              << RejectedFragments << ", symbols "
              << RejectedSymbols << '\n';
    return Result;
}

// FunctionInference ran on the pre-repair block lattice.  Recovered procedure
// entries therefore need their function AuxData rebuilt from the exact IDA
// instruction-owner relation after symbols have been connected to the new
// blocks.  Only blocks completely tiled by instructions owned by the same
// procedure are moved; a competing function entry rejects the update.
void materializePeIa32PointerProcedureFunctions(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program,
    const std::vector<PeIa32PointerProcedureRepair> &Repairs)
{
    if(Repairs.empty())
        return;
    auto *FunctionEntries =
        Module.getAuxData<gtirb::schema::FunctionEntries>();
    auto *FunctionBlocks =
        Module.getAuxData<gtirb::schema::FunctionBlocks>();
    auto *FunctionNames =
        Module.getAuxData<gtirb::schema::FunctionNames>();
    if(!FunctionEntries || !FunctionBlocks || !FunctionNames)
        return;

    std::map<uint64_t, uint64_t> RepairExtents;
    for(const PeIa32PointerProcedureRepair &Repair : Repairs)
        RepairExtents.emplace(Repair.Entry, Repair.End);

    const ModuleByteReader Reader(Module);
    std::map<uint64_t, uint64_t> RelocatedTargetsBySlot;
    if(const auto *Relocations =
           Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[Address, Type, Name, Addend, SymbolIndex, Section,
                         RelType] : *Relocations)
        {
            (void)Name;
            (void)Addend;
            (void)SymbolIndex;
            (void)Section;
            (void)RelType;
            if(Type != "HIGHLOW")
                continue;
            const auto Target = Reader.read(Address, 4);
            if(Target && RepairExtents.count(*Target) != 0)
                RelocatedTargetsBySlot.emplace(Address, *Target);
        }
    }
    struct PointerExpressionRewrite
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        uint64_t Target;
        gtirb::SymAttributeSet Attributes;
    };
    std::vector<PointerExpressionRewrite> PointerExpressionRewrites;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
        for(auto Expression : Interval.symbolic_expressions())
        {
            const uint64_t Address = Begin + Expression.getOffset();
            auto Target = RelocatedTargetsBySlot.find(Address);
            if(Target == RelocatedTargetsBySlot.end())
                continue;
            if(const auto *Value = std::get_if<gtirb::SymAddrConst>(
                   &Expression.getSymbolicExpression()))
            {
                PointerExpressionRewrites.push_back(
                    {&Interval, Expression.getOffset(), Target->second,
                     Value->Attributes});
            }
        }
    }

    std::map<uint64_t, std::map<uint64_t, uint64_t>> OwnerInstructions;
    std::set<uint64_t> AmbiguousOwners;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_function_instruction_owner"))
    {
        gtirb::Addr Address, Owner;
        uint64_t Size;
        Tuple >> Address >> Size >> Owner;
        const uint64_t OwnerAddress = static_cast<uint64_t>(Owner);
        const uint64_t InstructionAddress = static_cast<uint64_t>(Address);
        if(RepairExtents.count(OwnerAddress) == 0 || Size == 0
           || InstructionAddress
                  > std::numeric_limits<uint64_t>::max() - Size)
            continue;
        auto [It, Inserted] =
            OwnerInstructions[OwnerAddress].emplace(InstructionAddress, Size);
        if(!Inserted && It->second != Size)
            AmbiguousOwners.insert(OwnerAddress);
    }

    const auto FindExactEntryBlock = [&](uint64_t Entry) {
        gtirb::CodeBlock *Result = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Entry)))
        {
            if(!Block.getAddress() || Block.getSize() == 0
               || static_cast<uint64_t>(*Block.getAddress()) != Entry)
                continue;
            if(Result && Result != &Block)
                return static_cast<gtirb::CodeBlock *>(nullptr);
            Result = &Block;
        }
        return Result;
    };
    const auto FindFunctionSymbol = [&](uint64_t Entry,
                                        gtirb::CodeBlock *EntryBlock) {
        for(gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(Entry)))
        {
            if(Symbol.getAtEnd() || !Symbol.getAddress()
               || static_cast<uint64_t>(*Symbol.getAddress()) != Entry
               || Symbol.getReferent<gtirb::CodeBlock>() != EntryBlock)
                continue;
            if(Symbol.getName().rfind(".L_", 0) != 0
               && Symbol.getName().rfind("$L_", 0) != 0)
                return &Symbol;
        }
        std::ostringstream Base;
        Base << "FUN_" << std::hex << std::nouppercase << Entry;
        std::string Name = Base.str();
        uint64_t Suffix = 0;
        while(Module.findSymbols(Name))
        {
            std::ostringstream Candidate;
            Candidate << Base.str() << '_' << std::dec << ++Suffix;
            Name = Candidate.str();
        }
        return Module.addSymbol(Context, EntryBlock, Name);
    };

    size_t MaterializedFunctions = 0;
    size_t MaterializedBlocks = 0;
    size_t RejectedOwners = 0;
    std::map<uint64_t, gtirb::Symbol *> ExactEntryLabels;
    boost::uuids::random_generator GenerateUuid;
    for(const auto &[Entry, RepairEnd] : RepairExtents)
    {
        if(AmbiguousOwners.count(Entry) != 0)
        {
            ++RejectedOwners;
            continue;
        }
        gtirb::CodeBlock *EntryBlock = FindExactEntryBlock(Entry);
        auto Owner = OwnerInstructions.find(Entry);
        if(!EntryBlock)
        {
            ++RejectedOwners;
            continue;
        }

        std::set<gtirb::UUID> OwnedBlocks;
        if(Owner != OwnerInstructions.end()
           && Owner->second.count(Entry) != 0)
        {
            for(gtirb::CodeBlock &Block : Module.code_blocks())
            {
                if(!Block.getAddress() || Block.getSize() == 0)
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                if(Begin
                   > std::numeric_limits<uint64_t>::max()
                         - Block.getSize())
                    continue;
                const uint64_t End = Begin + Block.getSize();
                uint64_t Cursor = Begin;
                while(Cursor < End)
                {
                    auto Instruction = Owner->second.find(Cursor);
                    if(Instruction == Owner->second.end()
                       || Instruction->second > End - Cursor)
                        break;
                    Cursor += Instruction->second;
                }
                if(Cursor == End)
                    OwnedBlocks.insert(Block.getUUID());
            }
        }
        else
        {
            std::vector<std::tuple<uint64_t, uint64_t, gtirb::UUID>> Parts;
            for(gtirb::CodeBlock &Block : Module.code_blocks())
            {
                if(!Block.getAddress() || Block.getSize() == 0)
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                if(Begin < Entry || Begin >= RepairEnd
                   || Block.getSize() > RepairEnd - Begin)
                    continue;
                Parts.emplace_back(Begin, Begin + Block.getSize(),
                                   Block.getUUID());
            }
            std::sort(Parts.begin(), Parts.end());
            uint64_t Cursor = Entry;
            bool ExactCoverage = !Parts.empty();
            for(const auto &[Begin, End, Block] : Parts)
            {
                if(Begin != Cursor || End <= Begin)
                {
                    ExactCoverage = false;
                    break;
                }
                Cursor = End;
                OwnedBlocks.insert(Block);
            }
            if(!ExactCoverage || Cursor != RepairEnd)
                OwnedBlocks.clear();
        }
        if(OwnedBlocks.count(EntryBlock->getUUID()) == 0)
        {
            ++RejectedOwners;
            continue;
        }

        std::vector<gtirb::UUID> ExistingFunctions;
        for(const auto &[Function, Entries] : *FunctionEntries)
            if(Entries.count(EntryBlock->getUUID()) != 0)
                ExistingFunctions.push_back(Function);
        if(ExistingFunctions.size() > 1)
        {
            ++RejectedOwners;
            continue;
        }
        gtirb::UUID Function = ExistingFunctions.empty()
                                   ? GenerateUuid()
                                   : ExistingFunctions.front();

        bool EntryConflict = false;
        for(const auto &[OtherFunction, Entries] : *FunctionEntries)
        {
            if(OtherFunction == Function)
                continue;
            for(const gtirb::UUID &Block : OwnedBlocks)
                if(Entries.count(Block) != 0)
                    EntryConflict = true;
        }
        if(EntryConflict)
        {
            ++RejectedOwners;
            continue;
        }

        std::ostringstream LocalName;
        LocalName << ".L_" << std::hex << std::nouppercase << Entry;
        gtirb::Symbol *ExactLabel =
            findSymbol(Module, gtirb::Addr(Entry), LocalName.str());
        if(!ExactLabel)
            ExactLabel = Module.addSymbol(Context, EntryBlock,
                                          LocalName.str());
        if(!ExactLabel || !ExactLabel->getAddress()
           || static_cast<uint64_t>(*ExactLabel->getAddress()) != Entry)
        {
            ++RejectedOwners;
            continue;
        }
        ExactEntryLabels.emplace(Entry, ExactLabel);

        gtirb::Symbol *Name = FindFunctionSymbol(Entry, EntryBlock);
        if(!Name)
        {
            ++RejectedOwners;
            continue;
        }
        if(ExistingFunctions.empty())
            (*FunctionEntries)[Function].insert(EntryBlock->getUUID());
        (*FunctionNames)[Function] = Name->getUUID();
        for(auto &[OtherFunction, Blocks] : *FunctionBlocks)
        {
            if(OtherFunction == Function)
                continue;
            for(const gtirb::UUID &Block : OwnedBlocks)
                Blocks.erase(Block);
        }
        for(const gtirb::UUID &Block : OwnedBlocks)
            if((*FunctionBlocks)[Function].insert(Block).second)
                ++MaterializedBlocks;
        ++MaterializedFunctions;
    }
    size_t RewrittenPointers = 0;
    for(const PointerExpressionRewrite &Rewrite : PointerExpressionRewrites)
    {
        auto Target = ExactEntryLabels.find(Rewrite.Target);
        if(Target == ExactEntryLabels.end())
            continue;
        Rewrite.Interval->removeSymbolicExpression(Rewrite.Offset);
        Rewrite.Interval->addSymbolicExpression<gtirb::SymAddrConst>(
            Rewrite.Offset, 0, Target->second, Rewrite.Attributes);
        ++RewrittenPointers;
    }
    if(MaterializedFunctions != 0 || RejectedOwners != 0)
    {
        std::cerr << "INFO: Materialized " << MaterializedFunctions
                  << " pointer-backed IA32 functions with "
                  << MaterializedBlocks << " owned blocks; rejected "
                  << RejectedOwners << " ambiguous owners; rebound "
                  << RewrittenPointers << " relocated entry pointers\n";
    }
}

// Restore direct internal branches which belong to an exact, pointer-backed
// IDA procedure lattice. Ghidra may have no rows for such a procedure, so the
// normal analyzer PC-relative stream cannot symbolize these operands. This
// is fill-only and never creates a block solely for a branch target.
void recoverPeIa32PointerProcedureInternalBranches(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program,
    const std::vector<PeIa32PointerProcedureRepair> &Repairs)
{
    if(Repairs.empty() || Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
        return;

    std::map<uint64_t, std::set<uint64_t>> InstructionStarts;
    for(auto &Tuple :
        *Program.getRelation(
            "analyzer_ida_procedure_instruction_start_final"))
    {
        gtirb::Addr Instruction, Owner;
        Tuple >> Instruction >> Owner;
        InstructionStarts[static_cast<uint64_t>(Owner)].insert(
            static_cast<uint64_t>(Instruction));
    }

    auto *ExpressionSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!ExpressionSizes)
    {
        Module.addAuxData<gtirb::schema::SymbolicExpressionSizes>(
            gtirb::schema::SymbolicExpressionSizes::Type{});
        ExpressionSizes =
            Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    }
    auto *MasmBranches =
        Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    if(!MasmBranches)
    {
        Module.addAuxData<gtirb::schema::MasmPCRelativeBranches>(
            gtirb::schema::MasmPCRelativeBranches::Type{});
        MasmBranches =
            Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    }
    if(!ExpressionSizes || !MasmBranches)
        return;

    const ModuleByteReader Reader(Module);
    csh Decoder = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Decoder) != CS_ERR_OK)
        return;
    cs_option(Decoder, CS_OPT_DETAIL, CS_OPT_ON);

    const auto FindUniqueCodeOwner = [&](uint64_t Address, uint64_t Size) {
        gtirb::CodeBlock *Result = nullptr;
        if(Address > std::numeric_limits<uint64_t>::max() - Size)
            return Result;
        const uint64_t End = Address + Size;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(!Block.getAddress() || Block.getSize() == 0
               || !Block.getByteInterval())
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin > Address
               || Begin > std::numeric_limits<uint64_t>::max()
                              - Block.getSize()
               || End > Begin + Block.getSize())
                continue;
            if(Result && Result != &Block)
                return static_cast<gtirb::CodeBlock *>(nullptr);
            Result = &Block;
        }
        return Result;
    };
    const auto ExpressionResolvesTo = [](const gtirb::SymbolicExpression &Expr,
                                         uint64_t Target) {
        const auto *Value = std::get_if<gtirb::SymAddrConst>(&Expr);
        if(!Value || !Value->Sym || !Value->Sym->getAddress())
            return false;
        const uint64_t Base =
            static_cast<uint64_t>(*Value->Sym->getAddress());
        if(Value->Offset >= 0)
        {
            const uint64_t Delta = static_cast<uint64_t>(Value->Offset);
            return Base <= std::numeric_limits<uint64_t>::max() - Delta
                   && Base + Delta == Target;
        }
        const uint64_t Delta =
            static_cast<uint64_t>(-(Value->Offset + 1)) + 1;
        return Base >= Delta && Base - Delta == Target;
    };
    const auto FindOrCreateCodeAnchor = [&](gtirb::CodeBlock *Block) {
        gtirb::Symbol *Best = nullptr;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            if(Symbol.getAtEnd()
               || Symbol.getReferent<gtirb::CodeBlock>() != Block
               || !Symbol.getAddress())
                continue;
            if(!Best)
                Best = &Symbol;
            const bool Preferred =
                Symbol.getName().rfind(".L_", 0) != 0
                && Symbol.getName().rfind("$L_", 0) != 0;
            const bool BestPreferred =
                Best->getName().rfind(".L_", 0) != 0
                && Best->getName().rfind("$L_", 0) != 0;
            if(Preferred && !BestPreferred)
                Best = &Symbol;
        }
        if(Best)
            return Best;

        const uint64_t Begin =
            static_cast<uint64_t>(*Block->getAddress());
        std::ostringstream BaseName;
        BaseName << "L_" << std::hex << std::nouppercase << Begin
                 << "_ida_branch_base";
        std::string Name = BaseName.str();
        uint64_t Suffix = 0;
        while(Module.findSymbols(Name))
        {
            std::ostringstream Candidate;
            Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
            Name = Candidate.str();
        }
        return Module.addSymbol(Context, Block, Name);
    };

    size_t Recovered = 0;
    size_t Existing = 0;
    size_t Rejected = 0;
    for(const PeIa32PointerProcedureRepair &Repair : Repairs)
    {
        auto Starts = InstructionStarts.find(Repair.Entry);
        if(Starts == InstructionStarts.end() || Starts->second.empty()
           || Starts->second.count(Repair.Entry) == 0
           || Repair.Entry >= Repair.End || Repair.End - Repair.Entry > 4096)
        {
            ++Rejected;
            continue;
        }

        std::vector<uint8_t> Bytes;
        Bytes.reserve(static_cast<size_t>(Repair.End - Repair.Entry));
        bool Readable = true;
        for(uint64_t Address = Repair.Entry; Address < Repair.End; ++Address)
        {
            const auto Byte = Reader.read(Address, 1);
            if(!Byte)
            {
                Readable = false;
                break;
            }
            Bytes.push_back(static_cast<uint8_t>(*Byte));
        }
        if(!Readable)
        {
            ++Rejected;
            continue;
        }

        cs_insn *Decoded = nullptr;
        const size_t Count = cs_disasm(
            Decoder, Bytes.data(), Bytes.size(), Repair.Entry, 0, &Decoded);
        uint64_t Cursor = Repair.Entry;
        bool ExactLattice = Count != 0;
        for(size_t Index = 0; ExactLattice && Index < Count; ++Index)
        {
            const cs_insn &Instruction = Decoded[Index];
            if(Instruction.address != Cursor || Instruction.size == 0
               || Starts->second.count(Instruction.address) == 0
               || Instruction.address
                      > std::numeric_limits<uint64_t>::max()
                            - Instruction.size)
                ExactLattice = false;
            else
                Cursor += Instruction.size;
        }
        ExactLattice = ExactLattice && Cursor == Repair.End
                       && Count == Starts->second.size();
        if(!ExactLattice)
        {
            if(Decoded)
                cs_free(Decoded, Count);
            ++Rejected;
            continue;
        }

        for(size_t Index = 0; Index < Count; ++Index)
        {
            const cs_insn &Instruction = Decoded[Index];
            if(!Instruction.detail
               || !cs_insn_group(Decoder, &Instruction, CS_GRP_JUMP))
                continue;
            const cs_x86 &X86 = Instruction.detail->x86;
            if((X86.encoding.imm_size != 1 && X86.encoding.imm_size != 4)
               || X86.encoding.imm_offset == 0
               || X86.encoding.imm_offset + X86.encoding.imm_size
                      > Instruction.size)
                continue;

            const cs_x86_op *Immediate = nullptr;
            bool AmbiguousImmediate = false;
            for(uint8_t OperandIndex = 0; OperandIndex < X86.op_count;
                ++OperandIndex)
            {
                if(X86.operands[OperandIndex].type != X86_OP_IMM)
                    continue;
                if(Immediate)
                {
                    AmbiguousImmediate = true;
                    break;
                }
                Immediate = &X86.operands[OperandIndex];
            }
            if(!Immediate || AmbiguousImmediate)
                continue;
            const uint64_t Target = static_cast<uint32_t>(Immediate->imm);
            if(Target < Repair.Entry || Target >= Repair.End
               || Starts->second.count(Target) == 0)
                continue;

            const uint64_t Operand =
                Instruction.address + X86.encoding.imm_offset;
            const uint64_t OperandSize = X86.encoding.imm_size;
            const auto Raw = Reader.read(Operand, OperandSize);
            if(!Raw)
                continue;
            const int64_t Displacement = OperandSize == 1
                ? static_cast<int8_t>(static_cast<uint8_t>(*Raw))
                : static_cast<int32_t>(static_cast<uint32_t>(*Raw));
            const uint32_t RawTarget = static_cast<uint32_t>(
                static_cast<int64_t>(Instruction.address + Instruction.size)
                + Displacement);
            if(RawTarget != static_cast<uint32_t>(Target))
            {
                ++Rejected;
                continue;
            }

            gtirb::CodeBlock *SourceBlock =
                FindUniqueCodeOwner(Instruction.address, Instruction.size);
            gtirb::CodeBlock *TargetBlock = FindUniqueCodeOwner(Target, 1);
            if(!SourceBlock || !TargetBlock
               || SourceBlock->getByteInterval()
                      != TargetBlock->getByteInterval())
            {
                ++Rejected;
                continue;
            }
            gtirb::ByteInterval *Interval = SourceBlock->getByteInterval();
            if(!Interval || !Interval->getAddress())
            {
                ++Rejected;
                continue;
            }
            const uint64_t IntervalBegin =
                static_cast<uint64_t>(*Interval->getAddress());
            const uint64_t ExpressionOffset = Operand - IntervalBegin;
            const uint64_t InstructionOffset =
                Instruction.address - IntervalBegin;

            size_t ExactExpressions = 0;
            bool ExistingMatches = false;
            for(auto Expression :
                Interval->findSymbolicExpressionsAtOffset(ExpressionOffset))
            {
                ++ExactExpressions;
                ExistingMatches = ExistingMatches
                    || ExpressionResolvesTo(
                        Expression.getSymbolicExpression(), Target);
            }
            bool Overlap = false;
            for(auto Expression : Interval->symbolic_expressions())
            {
                const uint64_t OtherOffset = Expression.getOffset();
                if(OtherOffset == ExpressionOffset)
                    continue;
                const auto SizeIt = ExpressionSizes->find(
                    gtirb::Offset(Interval->getUUID(), OtherOffset));
                if(SizeIt == ExpressionSizes->end() || SizeIt->second == 0
                   || OtherOffset
                          > std::numeric_limits<uint64_t>::max()
                                - SizeIt->second)
                    continue;
                if(OtherOffset < ExpressionOffset + OperandSize
                   && ExpressionOffset < OtherOffset + SizeIt->second)
                {
                    Overlap = true;
                    break;
                }
            }
            if(Overlap || ExactExpressions > 1
               || (ExactExpressions == 1 && !ExistingMatches))
            {
                ++Rejected;
                continue;
            }

            if(ExactExpressions == 0)
            {
                gtirb::Symbol *Anchor = FindOrCreateCodeAnchor(TargetBlock);
                if(!Anchor || !Anchor->getAddress())
                {
                    ++Rejected;
                    continue;
                }
                const uint64_t AnchorAddress =
                    static_cast<uint64_t>(*Anchor->getAddress());
                int64_t Addend = 0;
                if(AnchorAddress <= Target)
                {
                    const uint64_t Delta = Target - AnchorAddress;
                    if(Delta > static_cast<uint64_t>(
                                   std::numeric_limits<int64_t>::max()))
                    {
                        ++Rejected;
                        continue;
                    }
                    Addend = static_cast<int64_t>(Delta);
                }
                else
                {
                    const uint64_t Delta = AnchorAddress - Target;
                    if(Delta > static_cast<uint64_t>(
                                   std::numeric_limits<int64_t>::max()))
                    {
                        ++Rejected;
                        continue;
                    }
                    Addend = -static_cast<int64_t>(Delta);
                }
                Interval->addSymbolicExpression<gtirb::SymAddrConst>(
                    ExpressionOffset, Addend, Anchor,
                    gtirb::SymAttributeSet{});
                ++Recovered;
            }
            else
                ++Existing;

            (*ExpressionSizes)[gtirb::Offset(
                Interval->getUUID(), ExpressionOffset)] = OperandSize;
            if(Instruction.id == X86_INS_JE
               || Instruction.id == X86_INS_JNE
               || Instruction.id == X86_INS_JMP)
            {
                const gtirb::Offset Marker(
                    Interval->getUUID(), InstructionOffset);
                auto [It, Inserted] =
                    MasmBranches->emplace(Marker, OperandSize);
                if(!Inserted && It->second != OperandSize)
                    throw std::runtime_error(
                        "conflicting pointer-procedure branch width");
            }
        }
        if(Decoded)
            cs_free(Decoded, Count);
    }
    cs_close(&Decoder);
    if(Recovered != 0 || Existing != 0 || Rejected != 0)
        std::cerr << "INFO: Pointer-backed IA32 internal branches: recovered "
                  << Recovered << ", existing " << Existing
                  << ", rejected " << Rejected << '\n';
}

// IDA procedure declarations and Ghidra basic-block/instruction boundaries
// independently identify function entries that weighted interval selection
// occasionally swallowed into a preceding positive CodeBlock.  Partition the
// existing code before functions and the CFG are attached.  Every byte in the
// complete recovered analyzer block must also match the raw Capstone/Ghidra
// instruction lattice.  This permits atomic repair of a swallowed entry even
// when the old selection overlaps data or starts in the middle of an
// instruction, while leaving analyzer disagreements untouched.
struct IdaProcedurePartition
{
    uint64_t Entry;
    gtirb::UUID Parent;
    gtirb::UUID Block;
    std::vector<gtirb::UUID> Blocks;
    std::vector<std::pair<gtirb::UUID, gtirb::UUID>> Fallthroughs;
};

std::vector<IdaProcedurePartition>
splitAnalyzerIdaProcedureEntries(gtirb::Context &Context,
                                 gtirb::Module &Module,
                                 souffle::SouffleProgram &Program,
                                 SplitCodeBlockSourceOverrides
                                     *SourceOverrides = nullptr)
{
    std::vector<IdaProcedurePartition> Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::IA32)
    {
        return Result;
    }

    std::set<uint64_t> ProcedureStarts;
    // Only an explicit IDA PROC marker can authorize this topology change.
    // Generic procedure candidates also contain inferred analyzer entries and
    // are deliberately too broad for partitioning an existing code block.
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_procedure_start_final"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        ProcedureStarts.insert(static_cast<uint64_t>(Address));
    }
    std::map<uint64_t, uint64_t> AnalyzerBlocks;
    std::set<uint64_t> AmbiguousAnalyzerBlocks;
    for(auto &Tuple : *Program.getRelation("analyzer_code_block_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size == 0)
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(Address);
        auto [It, Inserted] = AnalyzerBlocks.emplace(Begin, Size);
        if(!Inserted && It->second != Size)
        {
            AmbiguousAnalyzerBlocks.insert(Begin);
        }
    }
    std::map<uint64_t, uint64_t> AnalyzerInstructions;
    for(auto &Tuple : *Program.getRelation("analyzer_ghidra_instruction_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            const uint64_t Begin = static_cast<uint64_t>(Address);
            auto [It, Inserted] = AnalyzerInstructions.emplace(Begin, Size);
            if(!Inserted && It->second != Size)
                It->second = 0;
        }
    }
    using AddressRange = std::pair<uint64_t, uint64_t>;
    std::vector<std::pair<uint64_t, uint64_t>> PointerRecords;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_pointer_record_overlap_final"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            const uint64_t Begin = static_cast<uint64_t>(Address);
            PointerRecords.emplace_back(Begin, Begin + Size);
        }
    }
    std::sort(PointerRecords.begin(), PointerRecords.end());
    std::set<uint64_t> JumpTableEntries;
    if(souffle::Relation *Relation =
           Program.getRelation("analyzer_jump_table_entry_start"))
    {
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Address;
            Tuple >> Address;
            JumpTableEntries.insert(static_cast<uint64_t>(Address));
        }
    }
    const auto OverlapsPointerRecord = [&](uint64_t Begin, uint64_t End) {
        auto It = std::lower_bound(
            PointerRecords.begin(), PointerRecords.end(), Begin,
            [](const auto &Range, uint64_t Address) {
                return Range.second <= Address;
            });
        return It != PointerRecords.end() && It->first < End;
    };

    struct Candidate
    {
        uint64_t Begin;
        uint64_t End;
        uint64_t OwnerBegin;
        uint64_t OwnerEnd;
    };
    std::vector<Candidate> Candidates;
    for(uint64_t Entry : ProcedureStarts)
    {
        if(AmbiguousAnalyzerBlocks.count(Entry) != 0
           || JumpTableEntries.count(Entry) != 0)
        {
            continue;
        }
        auto AnalyzerBlock = AnalyzerBlocks.find(Entry);
        auto FirstInstruction = AnalyzerInstructions.find(Entry);
        if(AnalyzerBlock == AnalyzerBlocks.end()
           || FirstInstruction == AnalyzerInstructions.end()
           || AnalyzerBlock->second > 4096
           || Entry > std::numeric_limits<uint64_t>::max()
                          - AnalyzerBlock->second)
        {
            continue;
        }
        const uint64_t End = Entry + AnalyzerBlock->second;
        if(OverlapsPointerRecord(Entry, End))
        {
            continue;
        }
        // The explicit IDA PROC marker is already independent evidence for
        // the boundary.  Requiring the listing parser to attach the following
        // instruction to that same owner is unnecessarily fragile: IDA emits
        // aliases, function chunks and repeated-address annotation lines at
        // PROC starts.  Exact agreement on both the Ghidra basic-block start
        // and its first instruction is the relevant byte-level invariant.
        if(FirstInstruction->second == 0
           || FirstInstruction->second > End - Entry)
        {
            continue;
        }

        const gtirb::CodeBlock *SwallowingCode = nullptr;
        bool AmbiguousSwallowingCode = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Entry)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin < Entry && Entry < Begin + Block.getSize())
            {
                if(SwallowingCode && SwallowingCode != &Block)
                {
                    AmbiguousSwallowingCode = true;
                    break;
                }
                SwallowingCode = &Block;
            }
        }
        if(!SwallowingCode || AmbiguousSwallowingCode
           || !SwallowingCode->getAddress())
            continue;

        const uint64_t OwnerBegin =
            static_cast<uint64_t>(*SwallowingCode->getAddress());
        Candidates.push_back(
            {Entry, End, OwnerBegin, OwnerBegin + SwallowingCode->getSize()});
    }
    std::sort(Candidates.begin(), Candidates.end(), [](const Candidate &Left,
                                                       const Candidate &Right) {
        return std::tie(Left.Begin, Left.End, Left.OwnerBegin, Left.OwnerEnd)
             < std::tie(Right.Begin, Right.End, Right.OwnerBegin,
                        Right.OwnerEnd);
    });
    Candidates.erase(
        std::unique(Candidates.begin(), Candidates.end(),
                    [](const Candidate &Left, const Candidate &Right) {
                        return Left.Begin == Right.Begin
                               && Left.End == Right.End
                               && Left.OwnerBegin == Right.OwnerBegin
                               && Left.OwnerEnd == Right.OwnerEnd;
                    }),
        Candidates.end());

    csh Decoder = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_32, &Decoder) != CS_ERR_OK)
        return Result;
    cs_option(Decoder, CS_OPT_DETAIL, CS_OPT_ON);

    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    size_t Partitioned = 0;
    size_t RejectedAlignedBoundary = 0;
    size_t RejectedLattice = 0;
    size_t RejectedCoverage = 0;
    std::cerr << "INFO: IDA procedure partition evidence: "
              << ProcedureStarts.size() << " starts, " << Candidates.size()
              << " swallowed exact analyzer blocks\n";
    for(const Candidate &Candidate : Candidates)
    {
        auto Intervals =
            Module.findByteIntervalsOn(gtirb::Addr(Candidate.Begin));
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress())
            continue;
        const uint64_t IntervalBegin =
            static_cast<uint64_t>(*ByteInterval.getAddress());
        if(Candidate.End > IntervalBegin + ByteInterval.getInitializedSize())
            continue;

        // An interior PROC marker is actionable only when the currently
        // selected CodeBlock really swallowed it in the middle of a decoded
        // instruction.  Merely sharing a coarse CodeBlock is common and does
        // not prove a bad boundary.  Decode from the selected owner's real
        // start, and fail closed on large/partial owners.
        if(Candidate.OwnerBegin < IntervalBegin
           || Candidate.OwnerEnd
                  > IntervalBegin + ByteInterval.getInitializedSize()
           || Candidate.OwnerBegin >= Candidate.Begin
           || Candidate.OwnerEnd <= Candidate.Begin
           || Candidate.Begin - Candidate.OwnerBegin > 4096)
        {
            ++RejectedAlignedBoundary;
            continue;
        }
        const uint64_t OwnerProofEnd =
            std::min(Candidate.OwnerEnd, Candidate.Begin + uint64_t{15});
        cs_insn *OwnerDecoded = nullptr;
        const size_t OwnerDecodedCount = cs_disasm(
            Decoder,
            ByteInterval.rawBytes<const uint8_t>()
                + (Candidate.OwnerBegin - IntervalBegin),
            static_cast<size_t>(OwnerProofEnd - Candidate.OwnerBegin),
            Candidate.OwnerBegin, 0, &OwnerDecoded);
        bool CrossesEntry = false;
        for(size_t Index = 0; Index < OwnerDecodedCount; ++Index)
        {
            const uint64_t InstructionBegin = OwnerDecoded[Index].address;
            const uint64_t InstructionEnd =
                InstructionBegin + OwnerDecoded[Index].size;
            if(InstructionBegin < Candidate.Begin
               && Candidate.Begin < InstructionEnd)
            {
                CrossesEntry = true;
                break;
            }
            if(InstructionBegin >= Candidate.Begin)
                break;
        }
        if(OwnerDecoded)
            cs_free(OwnerDecoded, OwnerDecodedCount);
        if(!CrossesEntry)
        {
            ++RejectedAlignedBoundary;
            continue;
        }

        // Capstone and Ghidra must agree on every instruction boundary in the
        // complete analyzer block.  A PROC marker alone is never sufficient
        // to override a code/data disagreement.
        cs_insn *Decoded = nullptr;
        const size_t DecodedCount = cs_disasm(
            Decoder,
            ByteInterval.rawBytes<const uint8_t>()
                + (Candidate.Begin - IntervalBegin),
            static_cast<size_t>(Candidate.End - Candidate.Begin),
            Candidate.Begin, 0, &Decoded);
        uint64_t Cursor = Candidate.Begin;
        bool ExactLattice = DecodedCount != 0;
        // analyzer_code_block_final already supplies the complete basic-block
        // extent. Do not split it again at calls or branch instructions: that
        // would manufacture a per-instruction topology which neither analyzer
        // requested and which changes FunctionBlocks/CFG ownership.
        std::vector<uint64_t> CodeCuts{Candidate.Begin, Candidate.End};
        for(size_t Index = 0; ExactLattice && Index < DecodedCount; ++Index)
        {
            auto It = AnalyzerInstructions.find(Decoded[Index].address);
            if(Decoded[Index].address != Cursor || Decoded[Index].size == 0
               || It == AnalyzerInstructions.end()
               || It->second != Decoded[Index].size)
            {
                ExactLattice = false;
                break;
            }
            const uint64_t InstructionEnd =
                Decoded[Index].address + Decoded[Index].size;
            Cursor = InstructionEnd;

            (void)InstructionEnd;
        }
        ExactLattice = ExactLattice && Cursor == Candidate.End;
        if(!ExactLattice)
        {
            if(Decoded)
                cs_free(Decoded, DecodedCount);
            ++RejectedLattice;
            continue;
        }
        std::sort(CodeCuts.begin(), CodeCuts.end());
        CodeCuts.erase(std::unique(CodeCuts.begin(), CodeCuts.end()),
                       CodeCuts.end());
        if(Decoded)
            cs_free(Decoded, DecodedCount);

        struct OldBlock
        {
            gtirb::Node *Node;
            uint64_t Begin;
            uint64_t End;
            bool Code;
            gtirb::DecodeMode DecodeMode;
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
        };
        std::vector<OldBlock> OldBlocks;
        std::vector<AddressRange> Coverage;
        for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin >= Candidate.End || Candidate.Begin >= End)
                continue;
            std::optional<uint64_t> Alignment;
            if(Alignments)
                if(auto It = Alignments->find(Block.getUUID());
                   It != Alignments->end())
                    Alignment = It->second;
            OldBlocks.push_back({&Block, Begin, End, true,
                                 Block.getDecodeMode(), Alignment,
                                 std::nullopt});
            Coverage.emplace_back(std::max(Begin, Candidate.Begin),
                                  std::min(End, Candidate.End));
        }
        for(gtirb::DataBlock &Block : ByteInterval.data_blocks())
        {
            if(!Block.getAddress())
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin >= Candidate.End || Candidate.Begin >= End)
                continue;
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
            if(Alignments)
                if(auto It = Alignments->find(Block.getUUID());
                   It != Alignments->end())
                    Alignment = It->second;
            if(Encodings)
                if(auto It = Encodings->find(Block.getUUID());
                   It != Encodings->end())
                    Encoding = It->second;
            OldBlocks.push_back({&Block, Begin, End, false,
                                 gtirb::DecodeMode::Default, Alignment,
                                 Encoding});
            Coverage.emplace_back(std::max(Begin, Candidate.Begin),
                                  std::min(End, Candidate.End));
        }
        std::sort(Coverage.begin(), Coverage.end());
        uint64_t CoveredThrough = Candidate.Begin;
        for(const auto &[Begin, End] : Coverage)
        {
            if(Begin > CoveredThrough)
                break;
            CoveredThrough = std::max(CoveredThrough, End);
        }
        if(CoveredThrough != Candidate.End || OldBlocks.empty())
        {
            ++RejectedCoverage;
            continue;
        }

        struct SymbolBinding
        {
            gtirb::Symbol *Symbol;
            gtirb::Addr Address;
            bool AtEnd;
        };
        std::set<gtirb::UUID> RemovedUuids;
        for(const OldBlock &Block : OldBlocks)
            RemovedUuids.insert(Block.Node->getUUID());
        std::vector<SymbolBinding> Bindings;
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            const gtirb::Node *Referent =
                Symbol.getReferent<gtirb::CodeBlock>();
            if(!Referent)
            {
                Referent = Symbol.getReferent<gtirb::DataBlock>();
            }
            if(Referent && RemovedUuids.count(Referent->getUUID()) != 0)
            {
                if(auto Address = Symbol.getAddress())
                {
                    Bindings.push_back({&Symbol, *Address, Symbol.getAtEnd()});
                }
            }
        }
        for(const SymbolBinding &Binding : Bindings)
        {
            if(!Module.removeSymbol(Binding.Symbol))
                throw std::runtime_error(
                    "procedure partition: failed to detach symbol");
            Binding.Symbol->setAtEnd(false);
            Binding.Symbol->setAddress(Binding.Address);
            Module.addSymbol(Binding.Symbol);
        }

        // Remember a code object at the exact entry so its UUID can survive
        // resizing.  If the entry was swallowed, preserve the crossing code
        // object's UUID on its prefix instead.
        gtirb::CodeBlock *ReusableEntry = nullptr;
        gtirb::CodeBlock *ReusablePrefix = nullptr;
        OldBlock *ReusableEntryInfo = nullptr;
        OldBlock *ReusablePrefixInfo = nullptr;
        for(OldBlock &Block : OldBlocks)
        {
            if(!Block.Code)
                continue;
            auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Block.Node);
            if(Block.Begin == Candidate.Begin && !ReusableEntry)
            {
                ReusableEntry = Code;
                ReusableEntryInfo = &Block;
            }
            if(Block.Begin < Candidate.Begin && Candidate.Begin < Block.End
               && !ReusablePrefix)
            {
                ReusablePrefix = Code;
                ReusablePrefixInfo = &Block;
            }
        }

        for(const OldBlock &Block : OldBlocks)
        {
            if(Alignments)
                Alignments->erase(Block.Node->getUUID());
            if(Encodings)
                Encodings->erase(Block.Node->getUUID());
            if(Block.Code)
                ByteInterval.removeBlock(
                    gtirb::dyn_cast<gtirb::CodeBlock>(Block.Node));
            else
                ByteInterval.removeBlock(
                    gtirb::dyn_cast<gtirb::DataBlock>(Block.Node));
        }

        struct Fragment
        {
            uint64_t Begin;
            uint64_t End;
            bool Code;
            gtirb::DecodeMode DecodeMode;
            std::optional<uint64_t> Alignment;
            std::optional<std::string> Encoding;
            gtirb::Node *Reuse;
        };
        std::vector<Fragment> Fragments;
        for(const OldBlock &Block : OldBlocks)
        {
            const auto AddFragment = [&](uint64_t Begin, uint64_t End) {
                if(Begin >= End)
                    return;
                // The procedure evidence proves only Candidate itself.  Keep
                // every outside byte under its existing owner kind; changing
                // a swallowed prefix from code to data here would mix a sound
                // boundary repair with an unrelated analyzer-policy choice.
                const bool Code = Block.Code;
                gtirb::Node *Reuse = nullptr;
                if(Code && ReusablePrefixInfo == &Block
                   && Begin == Block.Begin && End == Candidate.Begin)
                    Reuse = ReusablePrefix;
                Fragments.push_back({Begin, End, Code, Block.DecodeMode,
                                     Block.Alignment, Block.Encoding, Reuse});
            };
            AddFragment(Block.Begin, std::min(Block.End, Candidate.Begin));
            AddFragment(std::max(Block.Begin, Candidate.End), Block.End);
        }
        std::sort(Fragments.begin(), Fragments.end(),
                  [](const Fragment &Left, const Fragment &Right) {
                      return std::tie(Left.Begin, Left.End, Left.Code)
                           < std::tie(Right.Begin, Right.End, Right.Code);
                  });
        Fragments.erase(
            std::unique(Fragments.begin(), Fragments.end(),
                        [](const Fragment &Left, const Fragment &Right) {
                            return Left.Begin == Right.Begin
                                   && Left.End == Right.End
                                   && Left.Code == Right.Code;
                        }),
            Fragments.end());

        std::vector<gtirb::CodeBlock *> NewCode;
        std::vector<gtirb::DataBlock *> NewData;
        for(const Fragment &Fragment : Fragments)
        {
            if(Fragment.Code)
            {
                gtirb::CodeBlock *Block =
                    gtirb::dyn_cast_or_null<gtirb::CodeBlock>(Fragment.Reuse);
                if(Block)
                {
                    Block->setSize(Fragment.End - Fragment.Begin);
                    if(ByteInterval.addBlock(Fragment.Begin - IntervalBegin,
                                             Block)
                       != gtirb::ChangeStatus::Accepted)
                        throw std::runtime_error(
                            "procedure partition: failed to preserve prefix UUID");
                }
                else
                {
                    Block = ByteInterval.addBlock<gtirb::CodeBlock>(
                        Context, Fragment.Begin - IntervalBegin,
                        Fragment.End - Fragment.Begin, Fragment.DecodeMode);
                }
                if(Fragment.Alignment && Alignments)
                    (*Alignments)[Block->getUUID()] = *Fragment.Alignment;
                NewCode.push_back(Block);
            }
            else
            {
                auto *Block = ByteInterval.addBlock<gtirb::DataBlock>(
                    Context, Fragment.Begin - IntervalBegin,
                    Fragment.End - Fragment.Begin);
                if(Fragment.Alignment && Alignments)
                    (*Alignments)[Block->getUUID()] = *Fragment.Alignment;
                if(Fragment.Encoding && Encodings)
                    (*Encodings)[Block->getUUID()] = *Fragment.Encoding;
                NewData.push_back(Block);
            }
        }

        gtirb::CodeBlock *EntryBlock = nullptr;
        std::vector<gtirb::CodeBlock *> ProcedureBlocks;
        for(size_t Index = 0; Index + 1 < CodeCuts.size(); ++Index)
        {
            const uint64_t Begin = CodeCuts[Index];
            const uint64_t End = CodeCuts[Index + 1];
            if(Begin >= End)
                continue;
            gtirb::CodeBlock *Block = nullptr;
            if(Index == 0 && ReusableEntry)
            {
                Block = ReusableEntry;
                Block->setSize(End - Begin);
                if(ByteInterval.addBlock(Begin - IntervalBegin, Block)
                   != gtirb::ChangeStatus::Accepted)
                    throw std::runtime_error(
                        "procedure partition: failed to preserve entry UUID");
                if(ReusableEntryInfo && ReusableEntryInfo->Alignment
                   && Alignments)
                    (*Alignments)[Block->getUUID()] =
                        *ReusableEntryInfo->Alignment;
            }
            else
            {
                Block = ByteInterval.addBlock<gtirb::CodeBlock>(
                    Context, Begin - IntervalBegin, End - Begin,
                    gtirb::DecodeMode::Default);
            }
            if(!EntryBlock)
                EntryBlock = Block;
            ProcedureBlocks.push_back(Block);
            NewCode.push_back(Block);
        }
        if(!EntryBlock || ProcedureBlocks.empty())
            throw std::runtime_error(
                "procedure partition: empty analyzer code partition");

        const gtirb::UUID ParentUuid =
            ReusablePrefix ? ReusablePrefix->getUUID() : EntryBlock->getUUID();
        IdaProcedurePartition Partition{Candidate.Begin, ParentUuid,
                                        EntryBlock->getUUID(), {}, {}};
        for(gtirb::CodeBlock *Block : ProcedureBlocks)
            Partition.Blocks.push_back(Block->getUUID());
        Result.push_back(std::move(Partition));
        ++Partitioned;

        const auto CodeForAddress = [&](uint64_t Address, bool AtEnd) {
            gtirb::CodeBlock *Found = nullptr;
            for(gtirb::CodeBlock *Block : NewCode)
            {
                if(!Block->getAddress())
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block->getAddress());
                const uint64_t End = Begin + Block->getSize();
                if((!AtEnd && Begin == Address)
                   || (AtEnd && End == Address))
                {
                    if(Found)
                        return static_cast<gtirb::CodeBlock *>(nullptr);
                    Found = Block;
                }
            }
            return Found;
        };
        const auto DataForAddress = [&](uint64_t Address, bool AtEnd) {
            gtirb::DataBlock *Found = nullptr;
            for(gtirb::DataBlock *Block : NewData)
            {
                if(!Block->getAddress())
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block->getAddress());
                const uint64_t End = Begin + Block->getSize();
                if((!AtEnd && Begin == Address)
                   || (AtEnd && End == Address))
                {
                    if(Found)
                        return static_cast<gtirb::DataBlock *>(nullptr);
                    Found = Block;
                }
            }
            return Found;
        };

        for(const SymbolBinding &Binding : Bindings)
        {
            const uint64_t BindingAddress =
                static_cast<uint64_t>(Binding.Address);
            if(auto *Referent =
                   CodeForAddress(BindingAddress, Binding.AtEnd))
                rebindIndexedSymbol(Module, Binding.Symbol, Referent,
                                    Binding.AtEnd, Binding.Address,
                                    "splitAnalyzerIdaProcedureEntries");
            else if(auto *Referent =
                        DataForAddress(BindingAddress, Binding.AtEnd))
                rebindIndexedSymbol(Module, Binding.Symbol, Referent,
                                    Binding.AtEnd, Binding.Address,
                                    "splitAnalyzerIdaProcedureEntries");
        }

        // Redirect every surviving split parent (including an earlier
        // procedure split whose tail is being split again) to the code block
        // that now owns the original terminal byte.
        if(SourceOverrides)
        {
            std::map<gtirb::UUID, gtirb::UUID> Redirected;
            for(auto &[Parent, Tail] : *SourceOverrides)
            {
                if(RemovedUuids.count(Tail) == 0)
                    continue;
                const OldBlock *Old = nullptr;
                for(const OldBlock &Block : OldBlocks)
                    if(Block.Node->getUUID() == Tail)
                        Old = &Block;
                if(!Old || Old->End == 0)
                    continue;
                for(gtirb::CodeBlock *Block : NewCode)
                {
                    if(!Block->getAddress())
                        continue;
                    const uint64_t Begin =
                        static_cast<uint64_t>(*Block->getAddress());
                    const uint64_t End = Begin + Block->getSize();
                    if(Begin < Old->End && Old->End <= End)
                    {
                        Redirected[Parent] = Block->getUUID();
                        break;
                    }
                }
            }
            for(const auto &[Parent, Tail] : Redirected)
                (*SourceOverrides)[Parent] = Tail;
            if(ReusablePrefix && ReusablePrefixInfo)
            {
                for(gtirb::CodeBlock *Block : NewCode)
                {
                    if(Block == ReusablePrefix || !Block->getAddress())
                        continue;
                    const uint64_t Begin =
                        static_cast<uint64_t>(*Block->getAddress());
                    const uint64_t End = Begin + Block->getSize();
                    if(Begin < ReusablePrefixInfo->End
                       && ReusablePrefixInfo->End <= End)
                    {
                        (*SourceOverrides)[ReusablePrefix->getUUID()] =
                            Block->getUUID();
                        break;
                    }
                }
            }
            if(ProcedureBlocks.size() > 1)
                (*SourceOverrides)[EntryBlock->getUUID()] =
                    ProcedureBlocks.back()->getUUID();
        }
    }
    cs_close(&Decoder);
    if(Partitioned != 0)
    {
        std::cerr << "INFO: Partitioned " << Partitioned
                  << " exact IDA/Ghidra procedure-entry blocks; rejected "
                  << RejectedAlignedBoundary
                  << " already-aligned entries, "
                  << RejectedLattice << " instruction-lattice mismatches and "
                  << RejectedCoverage << " incomplete coverages\n";
    }
    return Result;
}

void propagateSplitIdaProcedureOwnership(
    gtirb::Context &Context, gtirb::Module &Module,
    const std::vector<IdaProcedurePartition> &Partitions)
{
    if(Partitions.empty())
    {
        return;
    }
    auto *FunctionBlocks =
        Module.getAuxData<gtirb::schema::FunctionBlocks>();
    if(!FunctionBlocks)
    {
        return;
    }
    size_t PropagatedBlocks = 0;
    for(const IdaProcedurePartition &Partition : Partitions)
    {
        std::vector<gtirb::UUID> Owners;
        for(auto &[Function, Blocks] : *FunctionBlocks)
        {
            if(Blocks.count(Partition.Parent) != 0)
                Owners.push_back(Function);
        }
        for(const gtirb::UUID &Function : Owners)
        {
            auto &Blocks = (*FunctionBlocks)[Function];
            for(const gtirb::UUID &BlockUuid : Partition.Blocks)
            {
                if(gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                       gtirb::Node::getByUUID(Context, BlockUuid))
                   && Blocks.insert(BlockUuid).second)
                    ++PropagatedBlocks;
            }
        }
    }
    if(PropagatedBlocks != 0)
    {
        std::cerr << "INFO: Propagated " << PropagatedBlocks
                  << " split procedure blocks to existing function owners\n";
    }
}

// PE64 UnwindInfoAddress/ExceptionData targets in non-executable sections are
// the one narrow transparent-anchor class: a positive DataBlock owns bytes at
// A, while an independent zero CodeBlock at A owns the exact PD_ identity.
void materializePeRuntimeTargetAnchors(gtirb::Context &Context,
                                       gtirb::Module &Module,
                                       souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() == gtirb::ISA::IA32)
    {
        return;
    }

    size_t Added = 0;
    size_t Reused = 0;
    size_t MissingInterval = 0;
    size_t MissingSymbol = 0;
    size_t MissingDataOwner = 0;
    size_t AmbiguousDataOwner = 0;
    size_t PositiveCodeConflict = 0;
    size_t AmbiguousZero = 0;
    for(auto &Tuple : *Program.getRelation("pe_runtime_pd_zero_anchor"))
    {
        gtirb::Addr Target;
        std::string PdName;
        Tuple >> Target >> PdName;

        // Resolve through the stable name index, but accept a symbol only
        // after its real referent-derived address equals Target.
        std::vector<gtirb::Symbol *> PdSymbols =
            findSymbolsByNameAt(Module, Target, PdName);
        if(PdSymbols.empty())
        {
            ++MissingSymbol;
            continue;
        }

        gtirb::DataBlock *DataOwner = nullptr;
        bool MultipleDataOwners = false;
        gtirb::CodeBlock *Anchor = nullptr;
        bool MultipleZeros = false;
        bool HasPositiveCode = false;
        for(gtirb::Node &Node : Module.findBlocksAt(Target))
        {
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(&Node))
            {
                if(Code->getSize() == 0)
                {
                    if(Anchor)
                    {
                        MultipleZeros = true;
                    }
                    else
                    {
                        Anchor = Code;
                    }
                }
                else
                {
                    HasPositiveCode = true;
                }
            }
            else if(auto *Data = gtirb::dyn_cast<gtirb::DataBlock>(&Node))
            {
                if(Data->getSize() == 0 || !Data->getAddress()
                   || *Data->getAddress() != Target)
                {
                    continue;
                }
                if(DataOwner && DataOwner != Data)
                {
                    MultipleDataOwners = true;
                }
                else
                {
                    DataOwner = Data;
                }
            }
        }
        if(MultipleDataOwners)
        {
            ++AmbiguousDataOwner;
            continue;
        }
        if(!DataOwner)
        {
            ++MissingDataOwner;
            continue;
        }
        if(HasPositiveCode)
        {
            ++PositiveCodeConflict;
            continue;
        }
        if(MultipleZeros)
        {
            ++AmbiguousZero;
            continue;
        }

        gtirb::ByteInterval *ByteInterval = DataOwner->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress()
           || Target < *ByteInterval->getAddress())
        {
            ++MissingInterval;
            continue;
        }
        if(Anchor && Anchor->getByteInterval() != ByteInterval)
        {
            ++AmbiguousZero;
            continue;
        }

        const uint64_t DataSize = DataOwner->getSize();
        if(!Anchor)
        {
            const uint64_t Offset =
                static_cast<uint64_t>(Target - *ByteInterval->getAddress());
            Anchor = ByteInterval->addBlock<gtirb::CodeBlock>(Context, Offset, 0);
            ++Added;
        }
        else
        {
            ++Reused;
        }

        for(gtirb::Symbol *Symbol : PdSymbols)
        {
            rebindIndexedSymbol(Module, Symbol, Anchor, false, Target,
                                "PE runtime data anchor");
        }
        if(DataOwner->getSize() != DataSize)
        {
            throw std::runtime_error(
                "PE runtime data anchor changed the positive DataBlock size");
        }
    }

    std::cerr << "PE runtime data anchors: added " << Added << ", reused " << Reused
              << ", missing interval " << MissingInterval << ", missing symbol "
              << MissingSymbol << ", missing data owner " << MissingDataOwner
              << ", ambiguous data owner " << AmbiguousDataOwner
              << ", positive code conflict " << PositiveCodeConflict
              << ", ambiguous zero " << AmbiguousZero << std::endl;
}

enum class PeRvaSourceClass
{
    NonExecutableData,
    ExecutableData,
    ExecutableCode
};

struct PeDecodedRvaField
{
    uint64_t Source{0};
    uint64_t Target{0};
    bool CodeTarget{false};
    PeRvaSourceClass SourceClass{PeRvaSourceClass::NonExecutableData};
};

struct PeRttiSelfRecovery
{
    std::vector<PeDecodedRvaField> Fields;
    size_t Dir64Relocations{0};
    size_t CandidateVftables{0};
    size_t AcceptedLocators{0};
    size_t RejectedCandidates{0};
    std::string Diagnostic;
};

// Return the unique initialized-section execution class covering the complete
// byte range.  Ambiguous or partially mapped ranges are rejected instead of
// being guessed from a section name.
std::optional<bool> peRangeExecutableClass(const gtirb::Module &Module,
                                            const ModuleByteReader &Reader,
                                            uint64_t Address, uint64_t Size)
{
    if(Size == 0 || !Reader.mapped(Address, Size))
    {
        return std::nullopt;
    }

    std::optional<bool> Result;
    for(const gtirb::Section &Section :
        Module.findSectionsOn(gtirb::Addr(Address)))
    {
        if(!Section.isFlagSet(gtirb::SectionFlag::Loaded)
           || !Section.isFlagSet(gtirb::SectionFlag::Initialized))
        {
            continue;
        }
        for(const gtirb::ByteInterval &Interval :
            Section.findByteIntervalsOn(gtirb::Addr(Address)))
        {
            if(!Interval.getAddress())
            {
                continue;
            }
            const uint64_t Begin =
                static_cast<uint64_t>(*Interval.getAddress());
            if(Address < Begin || Address - Begin > Interval.getInitializedSize()
               || Size > Interval.getInitializedSize() - (Address - Begin))
            {
                continue;
            }
            const bool Executable =
                Section.isFlagSet(gtirb::SectionFlag::Executable);
            if(Result && *Result != Executable)
            {
                return std::nullopt;
            }
            Result = Executable;
        }
    }
    return Result;
}

// Recover only the PE32+ CompleteObjectLocator self-RVA fields required by
// the native RTTI ABI.  The evidence is the same fail-closed seed used by the
// historical native RTTI decoder: two exact consecutive DIR64 slots for
// vftable[-1]/vftable[0], a non-code revision-1 COL, an executable first
// virtual function, and pSelf equal to the COL's own original image RVA.
// No analyzer type, symbol spelling, project identity, or reference GTIRB is
// consulted.
PeRttiSelfRecovery recoverPeRttiSelfFields(const gtirb::Module &Module)
{
    PeRttiSelfRecovery Result;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        Result.Diagnostic = "applies only to PE32+ x64 modules";
        return Result;
    }

    const auto *Relocations =
        Module.getAuxData<gtirb::schema::Relocations>();
    if(!Relocations)
    {
        Result.Diagnostic = "PE base-relocation data is unavailable";
        return Result;
    }

    std::set<uint64_t> Dir64Slots;
    for(const auto &[Address, Type, Name, Addend, SymbolIndex, Section,
                     RelocationType] : *Relocations)
    {
        (void)Name;
        (void)Addend;
        (void)SymbolIndex;
        (void)Section;
        (void)RelocationType;
        if(Type == "DIR64")
        {
            Dir64Slots.insert(Address);
        }
    }
    Result.Dir64Relocations = Dir64Slots.size();
    if(Dir64Slots.empty())
    {
        Result.Diagnostic = "PE image contains no DIR64 relocations";
        return Result;
    }

    // Loader writes covered by DIR64 must not overlap.  Refuse the complete
    // recovery if relocation provenance itself is contradictory.
    std::optional<uint64_t> Previous;
    for(uint64_t Slot : Dir64Slots)
    {
        if(Slot > std::numeric_limits<uint64_t>::max() - 8
           || (Previous && *Previous + 8 > Slot))
        {
            Result.Diagnostic = "overlapping or overflowing DIR64 extents";
            return Result;
        }
        Previous = Slot;
    }

    const uint64_t ImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    const ModuleByteReader Reader(Module);
    std::map<uint64_t, PeDecodedRvaField> FieldsByLocator;
    for(uint64_t Source : Dir64Slots)
    {
        if((Source & 7) != 0
           || Source > std::numeric_limits<uint64_t>::max() - 16
           || Dir64Slots.count(Source + 8) == 0)
        {
            continue;
        }
        ++Result.CandidateVftables;

        const std::optional<bool> SeedClass =
            peRangeExecutableClass(Module, Reader, Source, 16);
        const std::optional<uint64_t> Locator = Reader.read(Source, 8);
        const std::optional<uint64_t> FirstFunction = Reader.read(Source + 8, 8);
        if(!SeedClass || *SeedClass || !Locator || !FirstFunction
           || *Locator < ImageBase
           || *Locator - ImageBase > std::numeric_limits<uint32_t>::max()
           || ((*Locator - ImageBase) & 3) != 0)
        {
            ++Result.RejectedCandidates;
            continue;
        }

        const std::optional<bool> LocatorClass =
            peRangeExecutableClass(Module, Reader, *Locator, 24);
        const std::optional<bool> FunctionClass =
            peRangeExecutableClass(Module, Reader, *FirstFunction, 1);
        const std::optional<uint64_t> Signature = Reader.read(*Locator, 4);
        const std::optional<uint64_t> SelfRva = Reader.read(*Locator + 20, 4);
        if(!LocatorClass || *LocatorClass || !FunctionClass || !*FunctionClass
           || !Signature || *Signature != 1 || !SelfRva
           || *SelfRva != *Locator - ImageBase)
        {
            ++Result.RejectedCandidates;
            continue;
        }

        FieldsByLocator.emplace(
            *Locator,
            PeDecodedRvaField{*Locator + 20, *Locator, false});
    }

    Result.Fields.reserve(FieldsByLocator.size());
    for(const auto &[Locator, Field] : FieldsByLocator)
    {
        (void)Locator;
        Result.Fields.push_back(Field);
    }
    Result.AcceptedLocators = Result.Fields.size();
    std::ostringstream Message;
    Message << "DIR64=" << Result.Dir64Relocations
            << ", candidate_vftables=" << Result.CandidateVftables
            << ", accepted_locators=" << Result.AcceptedLocators
            << ", rejected_candidates=" << Result.RejectedCandidates;
    Result.Diagnostic = Message.str();
    return Result;
}

struct PeRvaExpressionStats
{
    size_t Fields{0};
    size_t CodeFields{0};
    size_t DataFields{0};
    size_t NullFields{0};
    size_t Added{0};
    size_t Existing{0};
    size_t CreatedAnchorSymbols{0};
    size_t AddendMarkers{0};
    size_t InvalidSource{0};
    size_t SourceInCode{0};
    size_t RawMismatch{0};
    size_t ConflictingSlot{0};
    size_t MissingAnchor{0};
    size_t MissingCodeAnchor{0};
    size_t MissingDataAnchor{0};
    size_t AmbiguousTarget{0};
    size_t AmbiguousCodeTarget{0};
    size_t AmbiguousDataTarget{0};
};

struct PeRvaSourceLocation
{
    gtirb::ByteInterval *Interval{nullptr};
    uint64_t Offset{0};
};

struct PeRvaAnchor
{
    gtirb::Symbol *Symbol{nullptr};
    int64_t Addend{0};
};

enum class PeRvaAnchorStatus
{
    Found,
    Missing,
    Ambiguous
};

struct PeRvaAnchorResult
{
    PeRvaAnchorStatus Status{PeRvaAnchorStatus::Missing};
    PeRvaAnchor Anchor;
};

std::optional<uint64_t> addSignedOffset(uint64_t Address, int64_t Offset)
{
    if(Offset >= 0)
    {
        const uint64_t Delta = static_cast<uint64_t>(Offset);
        if(Address > std::numeric_limits<uint64_t>::max() - Delta)
        {
            return std::nullopt;
        }
        return Address + Delta;
    }
    const uint64_t Delta = static_cast<uint64_t>(-(Offset + 1)) + 1;
    if(Address < Delta)
    {
        return std::nullopt;
    }
    return Address - Delta;
}

bool expressionResolvesToTarget(const gtirb::SymbolicExpression &Expression,
                                uint64_t Target,
                                const gtirb::Symbol *ImageBaseSymbol)
{
    const auto *Value = std::get_if<gtirb::SymAddrAddr>(&Expression);
    if(!Value || Value->Scale != 1 || !Value->Attributes.empty()
       || !Value->Sym1 || Value->Sym2 != ImageBaseSymbol)
    {
        return false;
    }
    const std::optional<gtirb::Addr> AnchorAddress = Value->Sym1->getAddress();
    if(!AnchorAddress)
    {
        return false;
    }
    const std::optional<uint64_t> Resolved =
        addSignedOffset(static_cast<uint64_t>(*AnchorAddress), Value->Offset);
    return Resolved && *Resolved == Target;
}

gtirb::Symbol *findUniqueImageBaseProxy(gtirb::Module &Module)
{
    gtirb::Symbol *Result = nullptr;
    for(gtirb::Symbol &Symbol : Module.findSymbols("__ImageBase"))
    {
        if(!Symbol.getReferent<gtirb::ProxyBlock>())
        {
            continue;
        }
        if(Result)
        {
            return nullptr;
        }
        Result = &Symbol;
    }
    return Result;
}

std::optional<PeRvaSourceLocation> findPeRvaSource(
    gtirb::Module &Module, uint64_t Source, PeRvaSourceClass SourceClass)
{
    if(Source > std::numeric_limits<uint64_t>::max() - 4)
    {
        return std::nullopt;
    }
    std::optional<PeRvaSourceLocation> Result;
    for(gtirb::ByteInterval &Interval : Module.findByteIntervalsOn(gtirb::Addr(Source)))
    {
        if(!Interval.getAddress() || !Interval.getSection())
        {
            continue;
        }
        const bool Executable =
            Interval.getSection()->isFlagSet(gtirb::SectionFlag::Executable);
        if((SourceClass == PeRvaSourceClass::NonExecutableData && Executable)
           || (SourceClass != PeRvaSourceClass::NonExecutableData
               && !Executable))
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
        if(Begin > std::numeric_limits<uint64_t>::max() - Interval.getInitializedSize()
           || Source < Begin || Source + 4 > Begin + Interval.getInitializedSize())
        {
            continue;
        }
        if(Result)
        {
            return std::nullopt;
        }
        Result = PeRvaSourceLocation{&Interval, Source - Begin};
    }
    return Result;
}

bool sourceOverlapsPositiveCode(gtirb::Module &Module, uint64_t Source)
{
    for(uint64_t Offset = 0; Offset < 4; ++Offset)
    {
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Source + Offset)))
        {
            if(Block.getSize() != 0)
            {
                return true;
            }
        }
    }
    return false;
}

bool sourceContainedInPositiveCode(gtirb::Module &Module, uint64_t Source)
{
    if(Source > std::numeric_limits<uint64_t>::max() - 4)
    {
        return false;
    }
    size_t Owners = 0;
    for(gtirb::CodeBlock &Block : Module.findCodeBlocksOn(gtirb::Addr(Source)))
    {
        if(Block.getSize() == 0 || !Block.getAddress())
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
        if(Begin <= Source && Source - Begin <= Block.getSize()
           && 4 <= Block.getSize() - (Source - Begin))
        {
            ++Owners;
        }
    }
    return Owners == 1;
}

PeRvaExpressionStats materializePeRvaExpressions(
    gtirb::Context &Context, gtirb::Module &Module,
    const std::vector<PeDecodedRvaField> &Fields,
    bool AllowCreatedAnchorSymbols = true,
    bool AllowLocalExactAnchor = false)
{
    PeRvaExpressionStats Stats;
    ddisasm::SymbolicExpressionIntervals ExpressionIntervals(Module);
    Stats.Fields = Fields.size();
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        return Stats;
    }

    gtirb::Symbol *ImageBaseSymbol = findUniqueImageBaseProxy(Module);
    auto *ExpressionSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!ImageBaseSymbol || !ExpressionSizes)
    {
        Stats.InvalidSource = Fields.size();
        return Stats;
    }
    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());

    auto *ImageRelativeAddends =
        Module.getAuxData<gtirb::schema::MasmImageRelativeAddends>();
    if(!ImageRelativeAddends)
    {
        Module.addAuxData<gtirb::schema::MasmImageRelativeAddends>(
            gtirb::schema::MasmImageRelativeAddends::Type{});
        ImageRelativeAddends =
            Module.getAuxData<gtirb::schema::MasmImageRelativeAddends>();
    }
    if(!ImageRelativeAddends)
    {
        Stats.InvalidSource = Fields.size();
        return Stats;
    }

    std::map<gtirb::UUID, std::vector<gtirb::Symbol *>> SymbolsByReferent;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        if(Symbol.getAtEnd() || !Symbol.getAddress())
        {
            continue;
        }
        if(gtirb::CodeBlock *Block = Symbol.getReferent<gtirb::CodeBlock>())
        {
            SymbolsByReferent[Block->getUUID()].push_back(&Symbol);
        }
        else if(gtirb::DataBlock *Block = Symbol.getReferent<gtirb::DataBlock>())
        {
            SymbolsByReferent[Block->getUUID()].push_back(&Symbol);
        }
    }
    for(auto &[Referent, Symbols] : SymbolsByReferent)
    {
        (void)Referent;
        std::sort(Symbols.begin(), Symbols.end(),
                   [](const gtirb::Symbol *Left, const gtirb::Symbol *Right) {
                       // A .L_ symbol is emitted as a MASM procedure-local
                       // $L_ name.  An image-relative metadata field can live
                       // outside that procedure, so prefer an existing global
                       // alias on the same referent.  This changes neither the
                       // referent nor the computed address.
                       const bool LeftLocal = Left->getName().rfind(".L_", 0) == 0;
                       const bool RightLocal = Right->getName().rfind(".L_", 0) == 0;
                       return std::tie(LeftLocal, Left->getName())
                            < std::tie(RightLocal, Right->getName());
                   });
    }

    std::map<std::pair<uint64_t, bool>, PeRvaAnchorResult> AnchorCache;
    const auto ResolveAnchor = [&](uint64_t Target, bool CodeTarget) {
        const std::pair<uint64_t, bool> Key{Target, CodeTarget};
        if(auto Cached = AnchorCache.find(Key); Cached != AnchorCache.end())
        {
            return Cached->second;
        }

        gtirb::UUID OwnerUuid;
        gtirb::ByteInterval *OwnerInterval = nullptr;
        gtirb::CodeBlock *CodeOwner = nullptr;
        gtirb::DataBlock *DataOwner = nullptr;
        uint64_t OwnerAddress = 0;
        size_t OwnerCount = 0;
        if(CodeTarget)
        {
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Target)))
            {
                if(Block.getSize() == 0 || !Block.getAddress())
                {
                    continue;
                }
                const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
                if(Begin > std::numeric_limits<uint64_t>::max() - Block.getSize()
                   || Target < Begin || Target >= Begin + Block.getSize())
                {
                    continue;
                }
                ++OwnerCount;
                OwnerUuid = Block.getUUID();
                OwnerInterval = Block.getByteInterval();
                OwnerAddress = Begin;
                CodeOwner = &Block;
            }
        }
        else
        {
            for(gtirb::DataBlock &Block :
                Module.findDataBlocksOn(gtirb::Addr(Target)))
            {
                if(Block.getSize() == 0 || !Block.getAddress())
                {
                    continue;
                }
                const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
                if(Begin > std::numeric_limits<uint64_t>::max() - Block.getSize()
                   || Target < Begin || Target >= Begin + Block.getSize())
                {
                    continue;
                }
                ++OwnerCount;
                OwnerUuid = Block.getUUID();
                OwnerInterval = Block.getByteInterval();
                OwnerAddress = Begin;
                DataOwner = &Block;
            }
        }
        if(OwnerCount != 1 || !OwnerInterval)
        {
            const PeRvaAnchorResult Result{
                OwnerCount > 1 ? PeRvaAnchorStatus::Ambiguous
                               : PeRvaAnchorStatus::Missing,
                {}};
            AnchorCache.emplace(Key, Result);
            return Result;
        }

        if(auto Symbols = SymbolsByReferent.find(OwnerUuid);
           Symbols != SymbolsByReferent.end())
        {
            for(gtirb::Symbol *Symbol : Symbols->second)
            {
                const std::string &Name = Symbol->getName();
                if(!AllowLocalExactAnchor
                   && (Name.rfind(".L_", 0) == 0
                       || Name.rfind("$L_", 0) == 0))
                {
                    // FH4/ThrowInfo fields live outside a PROC.  A MASM local
                    // label is therefore not a usable cross-procedure anchor,
                    // even when its GTIRB address is numerically correct.
                    continue;
                }
                const std::optional<gtirb::Addr> Address = Symbol->getAddress();
                if(Address && static_cast<uint64_t>(*Address) == OwnerAddress
                   && Target >= OwnerAddress
                   && Target - OwnerAddress
                          <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max()))
                {
                    const PeRvaAnchorResult Result{
                        PeRvaAnchorStatus::Found,
                        {Symbol, static_cast<int64_t>(Target - OwnerAddress)}};
                    AnchorCache.emplace(Key, Result);
                    return Result;
                }
            }
        }

        if(AllowCreatedAnchorSymbols)
        {
            // Keep the existing positive owner and give it a global base
            // identity only when the caller permits it.  The RTTI pSelf path
            // deliberately disables this branch: it is fill-only and may use
            // only an identity already present on the COL.
            std::ostringstream BaseName;
            BaseName << "L_" << std::hex << std::nouppercase << OwnerAddress
                     << "_pe_rva_base";
            std::string Name = BaseName.str();
            uint64_t Suffix = 0;
            while(Module.findSymbols(Name))
            {
                std::ostringstream Candidate;
                Candidate << BaseName.str() << '_' << std::dec << ++Suffix;
                Name = Candidate.str();
            }
            gtirb::Symbol *BaseSymbol = nullptr;
            if(CodeOwner)
            {
                BaseSymbol = Module.addSymbol(Context, CodeOwner, Name);
            }
            else if(DataOwner)
            {
                BaseSymbol = Module.addSymbol(Context, DataOwner, Name);
            }
            if(BaseSymbol && !BaseSymbol->getAtEnd() && BaseSymbol->getAddress()
               && static_cast<uint64_t>(*BaseSymbol->getAddress()) == OwnerAddress
               && Target >= OwnerAddress
               && Target - OwnerAddress
                      <= static_cast<uint64_t>(std::numeric_limits<int64_t>::max()))
            {
                SymbolsByReferent[OwnerUuid].push_back(BaseSymbol);
                ++Stats.CreatedAnchorSymbols;
                const PeRvaAnchorResult Result{
                    PeRvaAnchorStatus::Found,
                    {BaseSymbol, static_cast<int64_t>(Target - OwnerAddress)}};
                AnchorCache.emplace(Key, Result);
                return Result;
            }
        }

        // An existing zero-sized block at the exact byte is also a stable
        // anchor.  It is accepted only when it occupies the target owner's
        // very same ByteInterval offset; integral symbols are never used.
        if(!OwnerInterval->getAddress()
           || Target < static_cast<uint64_t>(*OwnerInterval->getAddress()))
        {
            const PeRvaAnchorResult Result{PeRvaAnchorStatus::Missing, {}};
            AnchorCache.emplace(Key, Result);
            return Result;
        }
        const uint64_t TargetOffset =
            Target - static_cast<uint64_t>(*OwnerInterval->getAddress());
        for(gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(Target)))
        {
            if(Symbol.getAtEnd() || !Symbol.getAddress()
               || static_cast<uint64_t>(*Symbol.getAddress()) != Target)
            {
                continue;
            }
            gtirb::CodeBlock *Zero = Symbol.getReferent<gtirb::CodeBlock>();
            if(Zero && Zero->getSize() == 0
               && Zero->getByteInterval() == OwnerInterval
               && Zero->getOffset() == TargetOffset)
            {
                const PeRvaAnchorResult Result{PeRvaAnchorStatus::Found,
                                               {&Symbol, 0}};
                AnchorCache.emplace(Key, Result);
                return Result;
            }
        }

        const PeRvaAnchorResult Result{PeRvaAnchorStatus::Missing, {}};
        AnchorCache.emplace(Key, Result);
        return Result;
    };

    for(const PeDecodedRvaField &Field : Fields)
    {
        if(Field.CodeTarget)
        {
            ++Stats.CodeFields;
        }
        else
        {
            ++Stats.DataFields;
        }
        if(Field.Target == 0)
        {
            ++Stats.NullFields;
            continue;
        }
        const std::optional<PeRvaSourceLocation> Source =
            findPeRvaSource(Module, Field.Source, Field.SourceClass);
        if(!Source)
        {
            ++Stats.InvalidSource;
            continue;
        }
        const bool SourceInCode =
            sourceOverlapsPositiveCode(Module, Field.Source);
        if(Field.SourceClass == PeRvaSourceClass::ExecutableCode)
        {
            if(!SourceInCode
               || !sourceContainedInPositiveCode(Module, Field.Source))
            {
                ++Stats.InvalidSource;
                continue;
            }
        }
        else if(SourceInCode)
        {
            ++Stats.SourceInCode;
            continue;
        }
        if(Field.Target < ImageBase
           || Field.Target - ImageBase > std::numeric_limits<uint32_t>::max())
        {
            ++Stats.RawMismatch;
            continue;
        }
        const uint8_t *Bytes = Source->Interval->rawBytes<const uint8_t>();
        const uint32_t Raw = static_cast<uint32_t>(Bytes[Source->Offset])
                           | (static_cast<uint32_t>(Bytes[Source->Offset + 1]) << 8)
                           | (static_cast<uint32_t>(Bytes[Source->Offset + 2]) << 16)
                           | (static_cast<uint32_t>(Bytes[Source->Offset + 3]) << 24);
        if(Raw != static_cast<uint32_t>(Field.Target - ImageBase))
        {
            ++Stats.RawMismatch;
            continue;
        }

        const gtirb::Offset ExpressionKey(Source->Interval->getUUID(),
                                          Source->Offset);
        size_t ExpressionCount = 0;
        bool ExistingMatches = false;
        int64_t ExistingAddend = 0;
        for(auto Existing :
            Source->Interval->findSymbolicExpressionsAtOffset(Source->Offset))
        {
            ++ExpressionCount;
            ExistingMatches = expressionResolvesToTarget(
                Existing.getSymbolicExpression(), Field.Target, ImageBaseSymbol);
            if(ExistingMatches)
            {
                if(const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                       &Existing.getSymbolicExpression()))
                {
                    ExistingAddend = Value->Offset;
                }
            }
        }
        if(ExpressionCount != 0)
        {
            const auto Size = ExpressionSizes->find(ExpressionKey);
            if(ExpressionCount == 1 && ExistingMatches
               && (Size == ExpressionSizes->end() || Size->second == 4))
            {
                (*ExpressionSizes)[ExpressionKey] = 4;
                if(ExistingAddend != 0
                   && ImageRelativeAddends->insert(ExpressionKey).second)
                {
                    ++Stats.AddendMarkers;
                }
                ++Stats.Existing;
            }
            else
            {
                ++Stats.ConflictingSlot;
            }
            continue;
        }

        if(ExpressionIntervals.overlaps(*Source->Interval, Source->Offset, 4))
        {
            ++Stats.ConflictingSlot;
            continue;
        }

        const PeRvaAnchorResult Anchor =
            ResolveAnchor(Field.Target, Field.CodeTarget);
        if(Anchor.Status == PeRvaAnchorStatus::Ambiguous)
        {
            ++Stats.AmbiguousTarget;
            if(Field.CodeTarget)
            {
                ++Stats.AmbiguousCodeTarget;
            }
            else
            {
                ++Stats.AmbiguousDataTarget;
            }
            continue;
        }
        if(Anchor.Status != PeRvaAnchorStatus::Found || !Anchor.Anchor.Symbol)
        {
            ++Stats.MissingAnchor;
            if(Field.CodeTarget)
            {
                ++Stats.MissingCodeAnchor;
            }
            else
            {
                ++Stats.MissingDataAnchor;
            }
            continue;
        }
        const std::optional<gtirb::Addr> AnchorAddress =
            Anchor.Anchor.Symbol->getAddress();
        const std::optional<uint64_t> Resolved =
            AnchorAddress
                ? addSignedOffset(static_cast<uint64_t>(*AnchorAddress),
                                  Anchor.Anchor.Addend)
                : std::nullopt;
        if(!Resolved || *Resolved != Field.Target)
        {
            ++Stats.MissingAnchor;
            if(Field.CodeTarget)
            {
                ++Stats.MissingCodeAnchor;
            }
            else
            {
                ++Stats.MissingDataAnchor;
            }
            continue;
        }

        Source->Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
            Source->Offset, int64_t{1}, Anchor.Anchor.Addend,
            Anchor.Anchor.Symbol, ImageBaseSymbol, gtirb::SymAttributeSet{});
        ExpressionIntervals.inserted(*Source->Interval, Source->Offset, 4);
        (*ExpressionSizes)[ExpressionKey] = 4;
        if(Anchor.Anchor.Addend != 0
           && ImageRelativeAddends->insert(ExpressionKey).second)
        {
            ++Stats.AddendMarkers;
        }
        ++Stats.Added;
    }
    return Stats;
}

void printPeRvaExpressionStats(const char *Kind,
                               const PeRvaExpressionStats &Stats)
{
    std::cerr << Kind << " RVA expressions: fields " << Stats.Fields
              << " (code " << Stats.CodeFields << ", data " << Stats.DataFields
              << ')'
              << ", added " << Stats.Added << ", existing " << Stats.Existing
              << ", created anchor symbols " << Stats.CreatedAnchorSymbols
              << ", addend markers " << Stats.AddendMarkers
              << ", null " << Stats.NullFields
              << ", invalid source " << Stats.InvalidSource
              << ", source in code " << Stats.SourceInCode
              << ", raw mismatch " << Stats.RawMismatch
              << ", conflicting slot " << Stats.ConflictingSlot
              << ", missing anchor " << Stats.MissingAnchor
              << " (code " << Stats.MissingCodeAnchor << ", data "
              << Stats.MissingDataAnchor << ')'
              << ", ambiguous target " << Stats.AmbiguousTarget << " (code "
              << Stats.AmbiguousCodeTarget << ", data "
               << Stats.AmbiguousDataTarget << ')' << std::endl;
}

struct PeNativeInlineRvaRecovery
{
    std::vector<PeDecodedRvaField> Fields;
    size_t Candidates{0};
    size_t Accepted{0};
    size_t Entries{0};
    size_t RejectedGeometry{0};
    size_t RejectedTable{0};
    size_t RejectedSelector{0};
    size_t VariantCandidates{0};
    size_t VariantAccepted{0};
    size_t VariantRejectedGeometry{0};
    size_t VariantRejectedTable{0};
};

bool isUniqueExactExecutableCodeTarget(const gtirb::Module &Module,
                                       const ModuleByteReader &Reader,
                                       uint64_t Target)
{
    const std::optional<bool> Executable =
        peRangeExecutableClass(Module, Reader, Target, 1);
    if(!Executable || !*Executable)
    {
        return false;
    }

    size_t Owners = 0;
    bool Exact = false;
    for(const gtirb::CodeBlock &Block :
        Module.findCodeBlocksOn(gtirb::Addr(Target)))
    {
        if(Block.getSize() == 0 || !Block.getAddress())
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
        if(Begin > std::numeric_limits<uint64_t>::max() - Block.getSize()
           || Target < Begin || Target >= Begin + Block.getSize())
        {
            continue;
        }
        ++Owners;
        Exact = Exact || Begin == Target;
    }
    return Owners == 1 && Exact;
}

std::optional<gtirb::UUID> uniquePositiveCodeOwner(
    gtirb::Module &Module, uint64_t Address)
{
    std::optional<gtirb::UUID> Owner;
    size_t Owners = 0;
    for(gtirb::CodeBlock &Block :
        Module.findCodeBlocksOn(gtirb::Addr(Address)))
    {
        if(Block.getSize() == 0 || !Block.getAddress())
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
        if(Begin > std::numeric_limits<uint64_t>::max() - Block.getSize()
           || Address < Begin || Address >= Begin + Block.getSize())
        {
            continue;
        }
        ++Owners;
        Owner = Block.getUUID();
    }
    return Owners == 1 ? Owner : std::nullopt;
}

PeNativeInlineRvaRecovery recoverLatePeNativeInlineRvaFields(
    gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    PeNativeInlineRvaRecovery Result;
    souffle::Relation *Candidates =
        Program.getRelation("pe_x64_native_inline_rva_consumer_candidate");
    if(!Candidates || Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        return Result;
    }

    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
    const ModuleByteReader Reader(Module);
    std::set<uint64_t> RelocatedSlots;
    if(const auto *Relocations =
           Module.getAuxData<gtirb::schema::Relocations>())
    {
        for(const auto &[Address, Type, Name, Addend, SymbolIndex, Section,
                         RelocationType] : *Relocations)
        {
            (void)Type;
            (void)Name;
            (void)Addend;
            (void)SymbolIndex;
            (void)Section;
            (void)RelocationType;
            RelocatedSlots.insert(static_cast<uint64_t>(Address));
        }
    }

    for(auto &Tuple : *Candidates)
    {
        gtirb::Addr IndexLoadAddress, TableLoadAddress, JumpAddress,
            IndexFieldAddress, TableFieldAddress, IndexTableAddress,
            TableAddress;
        Tuple >> IndexLoadAddress >> TableLoadAddress >> JumpAddress
            >> IndexFieldAddress >> TableFieldAddress >> IndexTableAddress
            >> TableAddress;
        ++Result.Candidates;

        const uint64_t IndexLoad = static_cast<uint64_t>(IndexLoadAddress);
        const uint64_t TableLoad = static_cast<uint64_t>(TableLoadAddress);
        const uint64_t Jump = static_cast<uint64_t>(JumpAddress);
        const uint64_t IndexField = static_cast<uint64_t>(IndexFieldAddress);
        const uint64_t TableField = static_cast<uint64_t>(TableFieldAddress);
        const uint64_t IndexTable = static_cast<uint64_t>(IndexTableAddress);
        const uint64_t Table = static_cast<uint64_t>(TableAddress);
        const std::optional<gtirb::UUID> IndexOwner =
            uniquePositiveCodeOwner(Module, IndexLoad);
        const std::optional<gtirb::UUID> TableOwner =
            uniquePositiveCodeOwner(Module, TableLoad);
        const std::optional<gtirb::UUID> JumpOwner =
            uniquePositiveCodeOwner(Module, Jump);
        if(!IndexOwner || !TableOwner || !JumpOwner
           || *IndexOwner != *TableOwner || *IndexOwner != *JumpOwner
           || Table >= IndexTable || IndexTable - Table < 8
           || IndexTable - Table > 65536
           || RelocatedSlots.count(IndexField) != 0
           || RelocatedSlots.count(TableField) != 0)
        {
            ++Result.RejectedGeometry;
            continue;
        }
        const std::optional<bool> TableExecutable =
            peRangeExecutableClass(Module, Reader, Table, IndexTable - Table);
        const std::optional<bool> SelectorExecutable =
            peRangeExecutableClass(Module, Reader, IndexTable, 2);
        if(!TableExecutable || !*TableExecutable || !SelectorExecutable
           || !*SelectorExecutable)
        {
            ++Result.RejectedGeometry;
            continue;
        }

        std::vector<PeDecodedRvaField> Entries;
        for(uint64_t Entry = Table; Entry <= IndexTable - 4; Entry += 4)
        {
            if(RelocatedSlots.count(Entry) != 0)
            {
                break;
            }
            const std::optional<uint64_t> Raw = Reader.read(Entry, 4);
            if(!Raw || ImageBase > std::numeric_limits<uint64_t>::max() - *Raw)
            {
                break;
            }
            const uint64_t Target = ImageBase + *Raw;
            if(!isUniqueExactExecutableCodeTarget(Module, Reader, Target))
            {
                break;
            }
            Entries.push_back(PeDecodedRvaField{
                Entry, Target, true, PeRvaSourceClass::ExecutableData});
        }
        if(Entries.size() < 2)
        {
            ++Result.RejectedTable;
            continue;
        }

        const std::optional<uint64_t> Selector0 = Reader.read(IndexTable, 1);
        const std::optional<uint64_t> Selector1 = Reader.read(IndexTable + 1, 1);
        if(!Selector0 || !Selector1 || *Selector0 >= Entries.size()
           || *Selector1 >= Entries.size())
        {
            ++Result.RejectedSelector;
            continue;
        }

        Result.Fields.push_back(PeDecodedRvaField{
            IndexField, IndexTable, false, PeRvaSourceClass::ExecutableCode});
        Result.Fields.push_back(PeDecodedRvaField{
            TableField, Table, false, PeRvaSourceClass::ExecutableCode});
        Result.Fields.insert(Result.Fields.end(), Entries.begin(), Entries.end());
        ++Result.Accepted;
        Result.Entries += Entries.size();
    }

    // A second common MSVC form obtains its selector from an object or stack
    // byte rather than from an adjacent byte table.  The instruction shape
    // alone is not sufficient proof that its numeric disp32 is an RVA: demand
    // unique physical data ownership for each of two adjacent, already-
    // symbolized table entries whose raw DWORDs resolve to exact executable
    // instructions.  This is fill-only;
    // it changes neither table bytes nor block topology.
    souffle::Relation *VariantCandidates =
        Program.getRelation("pe_x64_native_variant_rva_consumer_candidate");
    gtirb::Symbol *ImageBaseSymbol = findUniqueImageBaseProxy(Module);
    const auto *ExpressionSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    auto ExistingRvaEntryMatches =
        [&](uint64_t Entry) -> bool {
        if(!ImageBaseSymbol
           || Entry > std::numeric_limits<uint64_t>::max() - 4)
        {
            return false;
        }
        const std::optional<PeRvaSourceLocation> Source = findPeRvaSource(
            Module, Entry, PeRvaSourceClass::ExecutableData);
        if(!Source || sourceOverlapsPositiveCode(Module, Entry))
        {
            return false;
        }
        const std::optional<uint64_t> Raw = Reader.read(Entry, 4);
        if(!Raw || ImageBase > std::numeric_limits<uint64_t>::max() - *Raw)
        {
            return false;
        }
        const uint64_t Target = ImageBase + *Raw;
        if(!isUniqueExactExecutableCodeTarget(Module, Reader, Target))
        {
            return false;
        }

        auto Expressions =
            Source->Interval->findSymbolicExpressionsAtOffset(Source->Offset);
        if(Expressions.empty()
           || std::next(Expressions.begin()) != Expressions.end()
           || !expressionResolvesToTarget(
               Expressions.front().getSymbolicExpression(), Target,
               ImageBaseSymbol))
        {
            return false;
        }
        if(ExpressionSizes)
        {
            const auto It = ExpressionSizes->find(
                gtirb::Offset(Source->Interval->getUUID(), Source->Offset));
            if(It != ExpressionSizes->end() && It->second != 4)
            {
                return false;
            }
        }
        return true;
    };
    if(VariantCandidates && ImageBaseSymbol)
    {
        for(auto &Tuple : *VariantCandidates)
        {
            gtirb::Addr IndexLoadAddress, TableLoadAddress, AddAddress,
                JumpAddress, TableFieldAddress, TableAddress;
            Tuple >> IndexLoadAddress >> TableLoadAddress >> AddAddress
                >> JumpAddress >> TableFieldAddress >> TableAddress;
            ++Result.VariantCandidates;

            const uint64_t IndexLoad =
                static_cast<uint64_t>(IndexLoadAddress);
            const uint64_t TableLoad =
                static_cast<uint64_t>(TableLoadAddress);
            const uint64_t Add = static_cast<uint64_t>(AddAddress);
            const uint64_t Jump = static_cast<uint64_t>(JumpAddress);
            const uint64_t TableField =
                static_cast<uint64_t>(TableFieldAddress);
            const uint64_t Table = static_cast<uint64_t>(TableAddress);

            const std::optional<gtirb::UUID> IndexOwner =
                uniquePositiveCodeOwner(Module, IndexLoad);
            const std::optional<gtirb::UUID> TableOwner =
                uniquePositiveCodeOwner(Module, TableLoad);
            const std::optional<gtirb::UUID> AddOwner =
                uniquePositiveCodeOwner(Module, Add);
            const std::optional<gtirb::UUID> JumpOwner =
                uniquePositiveCodeOwner(Module, Jump);
            if(!IndexOwner || !TableOwner || !AddOwner || !JumpOwner
               || *IndexOwner != *TableOwner || *IndexOwner != *AddOwner
               || *IndexOwner != *JumpOwner
               || RelocatedSlots.count(TableField) != 0
               || Table < ImageBase
               || Table - ImageBase > std::numeric_limits<uint32_t>::max())
            {
                ++Result.VariantRejectedGeometry;
                continue;
            }

            const std::optional<PeRvaSourceLocation> TableSource =
                findPeRvaSource(Module, Table,
                                PeRvaSourceClass::ExecutableData);
            const std::optional<PeRvaSourceLocation> NextTableSource =
                findPeRvaSource(Module, Table + 4,
                                PeRvaSourceClass::ExecutableData);
            auto CountDataOwners = [&](uint64_t Entry) {
                size_t Owners = 0;
                for(gtirb::DataBlock &Block :
                    Module.findDataBlocksOn(gtirb::Addr(Entry)))
                {
                    if(Block.getSize() == 0 || !Block.getAddress())
                    {
                        continue;
                    }
                    const uint64_t Begin =
                        static_cast<uint64_t>(*Block.getAddress());
                    if(Begin <= Entry && Entry - Begin <= Block.getSize()
                       && 4 <= Block.getSize() - (Entry - Begin))
                    {
                        ++Owners;
                    }
                }
                return Owners;
            };
            if(!TableSource || !NextTableSource
               || TableSource->Interval != NextTableSource->Interval
               || NextTableSource->Offset != TableSource->Offset + 4
               || CountDataOwners(Table) != 1
               || CountDataOwners(Table + 4) != 1)
            {
                ++Result.VariantRejectedGeometry;
                continue;
            }
            const std::optional<uint64_t> RawField = Reader.read(TableField, 4);
            if(!RawField || *RawField != Table - ImageBase)
            {
                ++Result.VariantRejectedGeometry;
                continue;
            }

            if(!ExistingRvaEntryMatches(Table)
               || !ExistingRvaEntryMatches(Table + 4))
            {
                ++Result.VariantRejectedTable;
                continue;
            }

            Result.Fields.push_back(PeDecodedRvaField{
                TableField, Table, false,
                PeRvaSourceClass::ExecutableCode});
            ++Result.VariantAccepted;
        }
    }
    return Result;
}

void materializePeExceptionRvaExpressions(gtirb::Context &Context,
                                          gtirb::Module &Module,
                                          souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        return;
    }

    std::vector<PeDecodedRvaField> InlineRvaFields;
    if(souffle::Relation *Fields =
           Program.getRelation("pe_x64_native_inline_rva_field"))
    {
        InlineRvaFields.reserve(Fields->size());
        for(auto &Tuple : *Fields)
        {
            gtirb::Addr SourceAddress, TargetAddress;
            uint64_t SourceInCode = 0;
            uint64_t TargetIsCode = 0;
            Tuple >> SourceAddress >> TargetAddress >> SourceInCode
                >> TargetIsCode;
            if(SourceInCode > 1 || TargetIsCode > 1)
            {
                continue;
            }
            InlineRvaFields.push_back(PeDecodedRvaField{
                static_cast<uint64_t>(SourceAddress),
                static_cast<uint64_t>(TargetAddress), TargetIsCode != 0,
                SourceInCode != 0 ? PeRvaSourceClass::ExecutableCode
                                  : PeRvaSourceClass::ExecutableData});
        }
    }
    const PeNativeInlineRvaRecovery LateInline =
        recoverLatePeNativeInlineRvaFields(Module, Program);
    InlineRvaFields.insert(InlineRvaFields.end(), LateInline.Fields.begin(),
                           LateInline.Fields.end());
    std::cerr << "PE native inline dispatch late validation: candidates "
              << LateInline.Candidates << ", accepted " << LateInline.Accepted
              << ", entries " << LateInline.Entries << ", rejected geometry/table/selector "
              << LateInline.RejectedGeometry << '/' << LateInline.RejectedTable
              << '/' << LateInline.RejectedSelector
              << "; variant candidates/accepted "
              << LateInline.VariantCandidates << '/'
              << LateInline.VariantAccepted
              << ", rejected geometry/table "
              << LateInline.VariantRejectedGeometry << '/'
              << LateInline.VariantRejectedTable << std::endl;
    std::sort(InlineRvaFields.begin(), InlineRvaFields.end(),
              [](const PeDecodedRvaField &Left,
                 const PeDecodedRvaField &Right) {
                  return std::tie(Left.Source, Left.Target,
                                  Left.CodeTarget, Left.SourceClass)
                       < std::tie(Right.Source, Right.Target,
                                  Right.CodeTarget, Right.SourceClass);
              });
    InlineRvaFields.erase(
        std::unique(InlineRvaFields.begin(), InlineRvaFields.end(),
                    [](const PeDecodedRvaField &Left,
                       const PeDecodedRvaField &Right) {
                        return Left.Source == Right.Source
                            && Left.Target == Right.Target
                            && Left.CodeTarget == Right.CodeTarget
                            && Left.SourceClass == Right.SourceClass;
                    }),
        InlineRvaFields.end());
    printPeRvaExpressionStats(
        "PE native inline dispatch",
        materializePeRvaExpressions(Context, Module, InlineRvaFields,
                                    true, true));

    const ddisasm::PeEhMetadata EhMetadata =
        ddisasm::recoverPeEhMetadata(Module);
    std::vector<PeDecodedRvaField> EhFields;
    if(EhMetadata.Accepted)
    {
        EhFields.reserve(EhMetadata.Fields.size());
        for(const ddisasm::PeEhRvaField &Field : EhMetadata.Fields)
        {
            EhFields.push_back(
                PeDecodedRvaField{Field.Source, Field.Target,
                                  Field.CodeTarget});
        }
    }
    std::cerr << "PE FH4 metadata: " << EhMetadata.Diagnostic << std::endl;
    printPeRvaExpressionStats("PE FH4",
                              materializePeRvaExpressions(Context, Module,
                                                          EhFields));

    const ddisasm::PeSehMetadata SehMetadata =
        ddisasm::recoverPeSehMetadata(Module);
    std::vector<PeDecodedRvaField> SehFields;
    if(SehMetadata.Accepted)
    {
        SehFields.reserve(SehMetadata.Fields.size());
        for(const ddisasm::PeSehRvaField &Field : SehMetadata.Fields)
        {
            SehFields.push_back(
                PeDecodedRvaField{Field.Source, Field.Target, true});
        }
    }
    std::cerr << "PE x64 C scope metadata: " << SehMetadata.Diagnostic
              << std::endl;
    // Scope tables live outside their owning PROC.  Use only a pre-existing
    // global/exact anchor (or a pre-existing zero alias); never create target
    // symbols or alter block geometry for these fill-only RVA fields.
    printPeRvaExpressionStats(
        "PE x64 C scope",
        materializePeRvaExpressions(Context, Module, SehFields, false));

    const std::vector<ddisasm::PeThrowCallSite> CallSites =
        collectPeThrowCallSites(Module, Program);
    const ddisasm::PeThrowMetadata ThrowMetadata =
        ddisasm::recoverPeThrowMetadata(Module, CallSites);
    std::vector<PeDecodedRvaField> ThrowFields;
    if(ThrowMetadata.Accepted)
    {
        ThrowFields.reserve(ThrowMetadata.Fields.size());
        for(const ddisasm::PeThrowRvaField &Field : ThrowMetadata.Fields)
        {
            ThrowFields.push_back(
                PeDecodedRvaField{Field.Source, Field.Target,
                                  Field.CodeTarget});
        }
    }
    std::cerr << "PE ThrowInfo metadata: " << ThrowMetadata.Diagnostic
              << std::endl;
    printPeRvaExpressionStats(
        "PE ThrowInfo",
        materializePeRvaExpressions(Context, Module, ThrowFields));

    const PeRttiSelfRecovery RttiSelf = recoverPeRttiSelfFields(Module);
    std::cerr << "PE RTTI COL pSelf metadata: " << RttiSelf.Diagnostic
              << std::endl;
    printPeRvaExpressionStats(
        "PE RTTI COL pSelf",
        materializePeRvaExpressions(Context, Module, RttiSelf.Fields,
                                    false, true));

    // Recover the complete relocation-proven PE32+ MSVC RTTI graph.  This is
    // deliberately a late, fill-only address-semantics pass: it changes no
    // blocks or boundaries and it never replaces an existing expression.
    // The narrow pSelf recovery above remains independent so a damaged class
    // graph cannot discard an otherwise proven COL self-RVA.
    const ddisasm::PeRttiMetadata RttiMetadata =
        ddisasm::recoverPeRttiMetadata(Module);
    std::vector<PeDecodedRvaField> RttiFields;
    if(RttiMetadata.Accepted)
    {
        RttiFields.reserve(RttiMetadata.RvaFields.size());
        for(const ddisasm::PeRttiRvaField &Field : RttiMetadata.RvaFields)
        {
            RttiFields.push_back(PeDecodedRvaField{
                Field.Source, Field.Target, false,
                PeRvaSourceClass::NonExecutableData});
        }
    }
    std::cerr << "PE RTTI graph metadata: " << RttiMetadata.Diagnostic
              << std::endl;
    printPeRvaExpressionStats(
        "PE RTTI graph",
        materializePeRvaExpressions(Context, Module, RttiFields,
                                    false, true));
}

void buildFunctions(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    std::map<gtirb::UUID, std::set<gtirb::UUID>> FunctionEntries;
    std::map<gtirb::Addr, gtirb::UUID> FunctionEntry2Function;
    std::map<gtirb::UUID, gtirb::UUID> FunctionNames;
    boost::uuids::random_generator Generator;

    for(auto &T : *Program.getRelation("function_inference.function_entry_name"))
    {
        gtirb::Addr FunctionEntry;
        std::string FunctionName;
        T >> FunctionEntry >> FunctionName;

        auto BlockRange = Module.findCodeBlocksAt(FunctionEntry);
        if(!BlockRange.empty())
        {
            const gtirb::UUID &EntryBlockUUID = BlockRange.begin()->getUUID();
            gtirb::UUID FunctionUUID = Generator();

            FunctionEntry2Function[FunctionEntry] = FunctionUUID;
            FunctionEntries[FunctionUUID].insert(EntryBlockUUID);

            gtirb::Symbol *FunctionNameSymbol = findFirstSymbol(Module, FunctionName);

            FunctionNames.insert({FunctionUUID, FunctionNameSymbol->getUUID()});
        }
    }

    std::map<gtirb::UUID, std::set<gtirb::UUID>> FunctionBlocks;
    for(auto &T : *Program.getRelation("function_inference.in_function"))
    {
        gtirb::Addr BlockAddr, FunctionEntryAddr;
        T >> BlockAddr >> FunctionEntryAddr;
        auto BlockRange = Module.findCodeBlocksOn(BlockAddr);
        if(!BlockRange.empty())
        {
            gtirb::CodeBlock *Block = &*BlockRange.begin();
            gtirb::UUID FunctionEntryUUID = FunctionEntry2Function[FunctionEntryAddr];
            FunctionBlocks[FunctionEntryUUID].insert(Block->getUUID());
        }
    }

    Module.addAuxData<gtirb::schema::FunctionEntries>(std::move(FunctionEntries));
    Module.addAuxData<gtirb::schema::FunctionBlocks>(std::move(FunctionBlocks));
    Module.addAuxData<gtirb::schema::FunctionNames>(std::move(FunctionNames));
}

gtirb::EdgeType getEdgeType(const std::string &type)
{
    if(type == "branch")
        return gtirb::EdgeType::Branch;
    if(type == "call")
        return gtirb::EdgeType::Call;
    if(type == "return")
        return gtirb::EdgeType::Return;
    // TODO syscall and sysret
    return gtirb::EdgeType::Fallthrough;
}

std::map<gtirb::Addr, std::string> getPltBlocks(gtirb::Module &Module,
                                                souffle::SouffleProgram &Program)
{
    std::map<gtirb::Addr, std::string> Res;
    for(auto &Output : *Program.getRelation("plt_block"))
    {
        gtirb::Addr Ea;
        std::string Name;
        Output >> Ea >> Name;
        Res[Ea] = Name;
    }
    return Res;
}

void buildCFG(gtirb::Context &Context, gtirb::Module &Module,
               souffle::SouffleProgram &Program,
               const SplitCodeBlockChildren &SplitChildren,
               const SplitCodeBlockSourceOverrides &SourceOverrides,
               const std::vector<IdaProcedurePartition> &ProcedurePartitions)
{
    auto &Cfg = Module.getIR()->getCFG();
    std::map<gtirb::Addr, const gtirb::CodeBlock *> SplitSourceOverrides;
    for(const auto &[ParentUuid, ChildUuids] : SplitChildren)
    {
        if(ChildUuids.empty())
        {
            continue;
        }
        auto *Parent = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
            gtirb::Node::getByUUID(Context, ParentUuid));
        const gtirb::CodeBlock *Tail = nullptr;
        for(auto It = ChildUuids.rbegin(); It != ChildUuids.rend(); ++It)
        {
            auto *Candidate = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                gtirb::Node::getByUUID(Context, *It));
            if(Candidate && Candidate->getByteInterval()
               && Candidate->getAddress() && Candidate->getSize() != 0)
            {
                Tail = Candidate;
                break;
            }
        }
        if(Parent && Parent->getAddress() && Tail)
        {
            SplitSourceOverrides[*Parent->getAddress()] = Tail;
        }
    }
    for(const auto &[ParentUuid, TailUuid] : SourceOverrides)
    {
        auto *Parent = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
            gtirb::Node::getByUUID(Context, ParentUuid));
        auto *Tail = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
            gtirb::Node::getByUUID(Context, TailUuid));
        if(Parent && Parent->getAddress() && Tail)
            SplitSourceOverrides[*Parent->getAddress()] = Tail;
    }
    std::optional<gtirb::Addr> LastSourceAddress;
    const gtirb::CodeBlock *LastSourceBlock = nullptr;
    auto FindSourceBlock = [&](gtirb::Addr Address) -> const gtirb::CodeBlock * {
        if(!LastSourceAddress || *LastSourceAddress != Address)
        {
            LastSourceAddress = Address;
            if(auto Override = SplitSourceOverrides.find(Address);
               Override != SplitSourceOverrides.end())
            {
                LastSourceBlock = Override->second;
            }
            else
            {
                auto Blocks = Module.findCodeBlocksOn(Address);
                LastSourceBlock = Blocks.empty() ? nullptr : &*Blocks.begin();
            }
        }
        return LastSourceBlock;
    };
    for(auto &Output : *Program.getRelation("cfg_edge"))
    {
        gtirb::Addr SrcAddr, DestAddr;
        std::string Conditional, Indirect, Type;
        Output >> SrcAddr >> DestAddr >> Conditional >> Indirect >> Type;

        const gtirb::CodeBlock *Src = FindSourceBlock(SrcAddr);
        auto DestBlocks = Module.findCodeBlocksOn(DestAddr);
        if(!Src || DestBlocks.empty())
        {
            continue;
        }
        const gtirb::CodeBlock *Dest = &*DestBlocks.begin();

        auto IsConditional = Conditional == "true" ? gtirb::ConditionalEdge::OnTrue
                                                   : gtirb::ConditionalEdge::OnFalse;
        auto IsIndirect =
            Indirect == "true" ? gtirb::DirectEdge::IsIndirect : gtirb::DirectEdge::IsDirect;
        gtirb::EdgeType edgeType = getEdgeType(Type);

        auto E = addEdge(Src, Dest, Cfg);
        Cfg[*E] = std::make_tuple(IsConditional, IsIndirect, edgeType);
    }
    auto *TopBlock = Module.addProxyBlock(Context);
    LastSourceAddress.reset();
    LastSourceBlock = nullptr;
    for(auto &Output : *Program.getRelation("cfg_edge_to_top"))
    {
        gtirb::Addr SrcAddr;
        std::string Conditional, Type;
        Output >> SrcAddr >> Conditional >> Type;
        const gtirb::CodeBlock *Src = FindSourceBlock(SrcAddr);
        if(!Src)
        {
            continue;
        }
        auto isConditional = Conditional == "true" ? gtirb::ConditionalEdge::OnTrue
                                                   : gtirb::ConditionalEdge::OnFalse;
        gtirb::EdgeType EdgeType = getEdgeType(Type);
        auto E = addEdge(Src, TopBlock, Cfg);
        Cfg[*E] = std::make_tuple(isConditional, gtirb::DirectEdge::IsIndirect, EdgeType);
    }
    auto PltBlocks = getPltBlocks(Module, Program);
    LastSourceAddress.reset();
    LastSourceBlock = nullptr;
    for(auto &T : *Program.getRelation("cfg_edge_to_symbol"))
    {
        gtirb::Addr EA;
        std::string Name;
        std::string Conditional, Indirect, Type;
        T >> EA >> Name >> Conditional >> Indirect >> Type;

        const gtirb::CodeBlock *CodeBlock = FindSourceBlock(EA);
        if(!CodeBlock)
        {
            continue;
        }
        auto It = Module.findSymbols(Name);
        if(It.empty())
        {
            std::cerr << "WARNING: failed to find symbols for " << Name << " in cfg_edge_to_symbol("
                      << EA << "," << Name << "," << Type << ")\n";
            continue;
        }

        gtirb::Symbol &Symbol = *It.begin();
        gtirb::CfgNode *ExternalBlock = Symbol.getReferent<gtirb::ProxyBlock>();
        if(!ExternalBlock)
        {
            gtirb::CodeBlock *TgtCodeBlock = Symbol.getReferent<gtirb::CodeBlock>();
            if(TgtCodeBlock)
            {
                auto TgtAddr = TgtCodeBlock->getAddress();
                if(TgtAddr.has_value())
                {
                    // If TgtCodeBlock is a PltBlock, invalidate it here
                    // so that a ProxyBlock can be created instead.
                    // See the comment in examples/ex_plt_cfg_edge/ex.c
                    auto PltBlockIt = PltBlocks.find(TgtAddr.value());
                    if(PltBlockIt != PltBlocks.end())
                    {
                        TgtCodeBlock = nullptr;
                    }
                }
            }
            if(TgtCodeBlock)
            {
                std::cerr
                    << "WARNING: symbol " << Name
                    << " expected to be undefined, but it is attached to code block at address "
                    << TgtCodeBlock->getAddress() << std::endl;
                ExternalBlock = TgtCodeBlock;
            }
            else
            {
                // Create a ProxyBlock if the symbol does not already reference one.
                gtirb::ProxyBlock *NewProxyBlock = Module.addProxyBlock(Context);
                Symbol.setReferent(NewProxyBlock);
                ExternalBlock = NewProxyBlock;
            }
        }

        auto IsConditional = Conditional == "true" ? gtirb::ConditionalEdge::OnTrue
                                                   : gtirb::ConditionalEdge::OnFalse;
        auto IsIndirect =
            Indirect == "true" ? gtirb::DirectEdge::IsIndirect : gtirb::DirectEdge::IsDirect;
        gtirb::EdgeType EdgeType = getEdgeType(Type);
        auto E = addEdge(CodeBlock, ExternalBlock, Cfg);
        Cfg[*E] = {IsConditional, IsIndirect, EdgeType};
    }

    // A split only introduces labels inside one original basic block.  Preserve
    // its sequential execution explicitly: incoming edges still reach the
    // UUID-retaining first part, while the original outgoing edges originate
    // at the final child selected above.
    for(const auto &[ParentUuid, ChildUuids] : SplitChildren)
    {
        auto *Previous = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
            gtirb::Node::getByUUID(Context, ParentUuid));
        if(!Previous || !Previous->getByteInterval()
           || !Previous->getAddress() || Previous->getSize() == 0)
            continue;
        for(const gtirb::UUID &ChildUuid : ChildUuids)
        {
            auto *Child = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                gtirb::Node::getByUUID(Context, ChildUuid));
            if(!Child || !Child->getByteInterval() || !Child->getAddress()
               || Child->getSize() == 0)
                continue;
            auto E = addEdge(Previous, Child, Cfg);
            Cfg[*E] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
                                      gtirb::DirectEdge::IsDirect,
                                      gtirb::EdgeType::Fallthrough);
            Previous = Child;
        }
    }
    for(const IdaProcedurePartition &Partition : ProcedurePartitions)
    {
        for(const auto &[SourceUuid, TargetUuid] : Partition.Fallthroughs)
        {
            const auto *Source = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                gtirb::Node::getByUUID(Context, SourceUuid));
            const auto *Target = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                gtirb::Node::getByUUID(Context, TargetUuid));
            if(!Source || !Target)
                continue;
            auto E = addEdge(Source, Target, Cfg);
            Cfg[*E] = std::make_tuple(gtirb::ConditionalEdge::OnFalse,
                                      gtirb::DirectEdge::IsDirect,
                                      gtirb::EdgeType::Fallthrough);
        }
    }
}

// Datalog built its CFG before the alternative procedure lattice was chosen.
// Add back only edges which are independently present in the analyzer block
// export and originate in an instruction owned by a repaired procedure.  Old
// edges from the rejected crossing decode are intentionally not transplanted.
void materializePeIa32PointerProcedureCfg(
    gtirb::Module &Module, souffle::SouffleProgram &Program,
    const std::vector<PeIa32PointerProcedureRepair> &Repairs)
{
    if(Repairs.empty())
        return;
    std::set<uint64_t> Entries;
    for(const PeIa32PointerProcedureRepair &Repair : Repairs)
        Entries.insert(Repair.Entry);

    std::map<uint64_t, uint64_t> InstructionOwners;
    std::set<uint64_t> AmbiguousInstructionOwners;
    for(auto &Tuple :
        *Program.getRelation("analyzer_ida_function_instruction_owner"))
    {
        gtirb::Addr Address, Owner;
        uint64_t Size;
        Tuple >> Address >> Size >> Owner;
        if(Size == 0 || Entries.count(static_cast<uint64_t>(Owner)) == 0)
            continue;
        const uint64_t Begin = static_cast<uint64_t>(Address);
        const uint64_t OwnerAddress = static_cast<uint64_t>(Owner);
        auto [It, Inserted] =
            InstructionOwners.emplace(Begin, OwnerAddress);
        if(!Inserted && It->second != OwnerAddress)
            AmbiguousInstructionOwners.insert(Begin);
    }
    const auto IsRepairedSource = [&](uint64_t Address) {
        return AmbiguousInstructionOwners.count(Address) == 0
               && InstructionOwners.count(Address) != 0;
    };
    const auto FindSource = [&](uint64_t Address) {
        gtirb::CodeBlock *Result = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Begin <= Address && Address - Begin < Block.getSize())
            {
                if(Result && Result != &Block)
                    return static_cast<gtirb::CodeBlock *>(nullptr);
                Result = &Block;
            }
        }
        return Result;
    };
    const auto FindTarget = [&](uint64_t Address) {
        gtirb::CodeBlock *Result = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Address)))
        {
            if(!Block.getAddress() || Block.getSize() == 0
               || static_cast<uint64_t>(*Block.getAddress()) != Address)
                continue;
            if(Result && Result != &Block)
                return static_cast<gtirb::CodeBlock *>(nullptr);
            Result = &Block;
        }
        return Result;
    };

    auto &Cfg = Module.getIR()->getCFG();
    const auto AddUniqueEdge = [&](const gtirb::CodeBlock *Source,
                                   const gtirb::CodeBlock *Target,
                                   const gtirb::EdgeLabel &Label) {
        if(!Source || !Target)
            return false;
        const auto SourceVertex = gtirb::getVertex(Source, Cfg);
        const auto TargetVertex = gtirb::getVertex(Target, Cfg);
        if(SourceVertex && TargetVertex)
        {
            for(auto Edge : boost::make_iterator_range(
                    boost::out_edges(*SourceVertex, Cfg)))
                if(boost::target(Edge, Cfg) == *TargetVertex
                   && Cfg[Edge] == Label)
                    return false;
        }
        const auto Edge = addEdge(Source, Target, Cfg);
        if(!Edge)
            return false;
        Cfg[*Edge] = Label;
        return true;
    };

    std::set<std::pair<uint64_t, uint64_t>> Fallthroughs;
    size_t Added = 0;
    for(auto &Tuple :
        *Program.getRelation("analyzer_code_block_fallthrough_final"))
    {
        gtirb::Addr From, To;
        Tuple >> From >> To;
        const uint64_t SourceAddress = static_cast<uint64_t>(From);
        const uint64_t TargetAddress = static_cast<uint64_t>(To);
        if(!IsRepairedSource(SourceAddress))
            continue;
        Fallthroughs.emplace(SourceAddress, TargetAddress);
        if(AddUniqueEdge(
               FindSource(SourceAddress), FindTarget(TargetAddress),
               std::make_tuple(gtirb::ConditionalEdge::OnFalse,
                               gtirb::DirectEdge::IsDirect,
                               gtirb::EdgeType::Fallthrough)))
            ++Added;
    }
    for(auto &Tuple : *Program.getRelation("analyzer_intra_code_edge"))
    {
        gtirb::Addr From, To;
        Tuple >> From >> To;
        const uint64_t SourceAddress = static_cast<uint64_t>(From);
        const uint64_t TargetAddress = static_cast<uint64_t>(To);
        if(!IsRepairedSource(SourceAddress)
           || Fallthroughs.count({SourceAddress, TargetAddress}) != 0)
            continue;
        if(AddUniqueEdge(
               FindSource(SourceAddress), FindTarget(TargetAddress),
               std::make_tuple(gtirb::ConditionalEdge::OnTrue,
                               gtirb::DirectEdge::IsDirect,
                               gtirb::EdgeType::Branch)))
            ++Added;
    }
    for(auto &Tuple :
        *Program.getRelation("analyzer_pcrel_operand_final"))
    {
        gtirb::Addr Operand, Target, Instruction;
        uint64_t InstructionSize;
        std::string Kind;
        Tuple >> Operand >> Target >> Instruction >> InstructionSize >> Kind;
        (void)Operand;
        const uint64_t SourceAddress =
            static_cast<uint64_t>(Instruction);
        if(Kind != "call" || InstructionSize == 0
           || !IsRepairedSource(SourceAddress))
            continue;
        if(AddUniqueEdge(
               FindSource(SourceAddress),
               FindTarget(static_cast<uint64_t>(Target)),
               std::make_tuple(gtirb::ConditionalEdge::OnFalse,
                               gtirb::DirectEdge::IsDirect,
                               gtirb::EdgeType::Call)))
            ++Added;
    }
    if(Added != 0)
        std::cerr << "INFO: Added " << Added
                  << " analyzer CFG edges for pointer-backed IA32 procedures\n";
}

// In general, it is expected that findOffsets returns a vector with zero or one items
// because blocks and data objects typically do not overlap.
std::vector<gtirb::Offset> findOffsets(gtirb::Module &module, gtirb::Addr ea)
{
    std::vector<gtirb::Offset> offsets;
    for(auto &block : module.findCodeBlocksOn(ea))
    {
        offsets.push_back(gtirb::Offset(block.getUUID(), ea - block.getAddress().value()));
    }
    for(auto &dataObject : module.findDataBlocksOn(ea))
    {
        offsets.push_back(
            gtirb::Offset(dataObject.getUUID(), ea - dataObject.getAddress().value()));
    }
    return offsets;
}

void updateComment(gtirb::Module &module, std::map<gtirb::Offset, std::string> &comments,
                   gtirb::Addr ea, std::string newComment)
{
    std::vector<gtirb::Offset> matchingOffsets = findOffsets(module, ea);
    for(gtirb::Offset &offset : matchingOffsets)
    {
        auto existing = comments.find(offset);
        if(existing != comments.end())
        {
            existing->second += ", ";
            existing->second += newComment;
        }
        else
            comments[offset] = newComment;
    }
}

void buildCfiDirectives(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    std::map<gtirb::Offset, std::vector<std::tuple<std::string, std::vector<int64_t>, gtirb::UUID>>>
        CfiDirectives;
    for(auto &output : *Program.getRelation("cfi_directive"))
    {
        gtirb::Addr BlockAddr;
        std::string Directive, Reference;
        uint64_t Disp, LocalIndex, NumOperands;
        int64_t Op1, Op2;
        output >> BlockAddr >> Disp >> LocalIndex >> Directive >> Reference >> NumOperands >> Op1
            >> Op2;
        std::vector<int64_t> Operands;
        // cfi_escape directives have a sequence of bytes as operands (the raw bytes of the
        // dwarf instruction). The address 'Reference' points to these bytes.
        if(Directive == ".cfi_escape")
        {
            gtirb::Addr BytesLocation = gtirb::Addr(Op1);
            if(const auto It = Module.findByteIntervalsOn(BytesLocation); !It.empty())
            {
                if(const gtirb::ByteInterval &Interval = *It.begin(); Interval.getAddress())
                {
                    auto Begin =
                        Interval.bytes_begin<uint8_t>() + (BytesLocation - *Interval.getAddress());
                    auto End = Begin + NumOperands;
                    for(uint8_t Byte : boost::make_iterator_range(Begin, End))
                    {
                        Operands.push_back(static_cast<int64_t>(Byte));
                    }
                }
            }
        }
        else
        {
            if(NumOperands > 0)
                Operands.push_back(Op1);
            if(NumOperands > 1)
                Operands.push_back(Op2);
        }

        auto BlockRange = Module.findCodeBlocksOn(BlockAddr);
        if(BlockRange.begin() != BlockRange.end() && BlockAddr == BlockRange.begin()->getAddress())
        {
            gtirb::Offset Offset(BlockRange.begin()->getUUID(), Disp);
            if(CfiDirectives[Offset].size() < LocalIndex + 1)
                CfiDirectives[Offset].resize(LocalIndex + 1);

            if(Directive != ".cfi_escape" && Reference != "")
            {
                // for normal directives (not cfi_escape) the Reference points to a symbol.
                gtirb::Symbol *Symbol = findFirstSymbol(Module, Reference);
                CfiDirectives[Offset][LocalIndex] =
                    std::make_tuple(Directive, Operands, Symbol->getUUID());
            }
            else
            {
                gtirb::UUID Uuid;
                CfiDirectives[Offset][LocalIndex] = std::make_tuple(Directive, Operands, Uuid);
            }
        }
    }
    Module.addAuxData<gtirb::schema::CfiDirectives>(std::move(CfiDirectives));
}

void buildSehTable(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE)
    {
        return;
    }

    std::set<gtirb::UUID> Handlers;

    for(auto &T : *Program.getRelation("pe_exception_handler"))
    {
        gtirb::Addr EA;
        T >> EA;

        if(const auto It = Module.findCodeBlocksAt(EA); !It.empty())
        {
            gtirb::CodeBlock &Block = *It.begin();
            Handlers.insert(Block.getUUID());
        }
    };

    Module.addAuxData<gtirb::schema::PeSafeExceptionHandlers>(std::move(Handlers));
}

void buildPadding(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    std::map<gtirb::Offset, uint64_t> Padding;
    for(auto &Output : *Program.getRelation("padding"))
    {
        gtirb::Addr EA;
        uint64_t Size;
        Output >> EA >> Size;
        if(auto It = Module.findByteIntervalsOn(EA); !It.empty())
        {
            if(gtirb::ByteInterval &ByteInterval = *It.begin(); ByteInterval.getAddress())
            {
                uint64_t BlockOffset = EA - *ByteInterval.getAddress();
                gtirb::Offset Offset = gtirb::Offset(ByteInterval.getUUID(), BlockOffset);
                Padding[Offset] = Size;
            }
        }
    }
    Module.addAuxData<gtirb::schema::Padding>(std::move(Padding));
}

void buildComments(gtirb::Module &Module, souffle::SouffleProgram &Program, bool SelfDiagnose)
{
    std::map<gtirb::Offset, std::string> Comments;
    auto *data_access_pattern = Program.getRelation("data_access_pattern");
    if(data_access_pattern)
    {
        for(auto &Output : *data_access_pattern)
        {
            gtirb::Addr Ea;
            uint64_t Size, From;
            int64_t Multiplier;
            Output >> Ea >> Size >> Multiplier >> From;
            std::ostringstream NewComment;
            NewComment << "data_access(" << Size << ", " << Multiplier << ", " << std::hex << From
                       << std::dec << ")";
            updateComment(Module, Comments, Ea, NewComment.str());
        }
    }

    auto *preferred_data_access = Program.getRelation("preferred_data_access");
    if(preferred_data_access)
    {
        for(auto &Output : *preferred_data_access)
        {
            gtirb::Addr Ea;
            uint64_t Size, DataAccess;
            Output >> Ea >> Size >> DataAccess;
            std::ostringstream NewComment;
            NewComment << "preferred_data_access(" << Size << ", " << std::hex << DataAccess
                       << std::dec << ")";
            updateComment(Module, Comments, Ea, NewComment.str());
        }
    }

    auto *best_value_reg = Program.getRelation("best_value_reg");
    if(best_value_reg)
    {
        for(auto &Output : *best_value_reg)
        {
            gtirb::Addr Ea, EaOrigin;
            std::string Reg, Type;
            int64_t Multiplier, Offset;
            Output >> Ea >> Reg >> EaOrigin >> Multiplier >> Offset >> Type;
            std::ostringstream NewComment;
            NewComment << Reg << "=X*" << Multiplier << "+" << std::hex << Offset << std::dec
                       << " type(" << Type << ")";
            updateComment(Module, Comments, Ea, NewComment.str());
        }
    }

    auto *value_reg = Program.getRelation("value_reg");
    if(value_reg)
    {
        for(auto &Output : *value_reg)
        {
            gtirb::Addr Ea, Ea2;
            std::string Reg, Reg2;
            int64_t Multiplier, Offset;
            Output >> Ea >> Reg >> Ea2 >> Reg2 >> Multiplier >> Offset;
            std::ostringstream NewComment;
            NewComment << Reg << "=(" << Reg2 << "," << std::hex << Ea2 << std::dec << ")*"
                       << Multiplier << "+" << std::hex << Offset << std::dec;
            updateComment(Module, Comments, Ea, NewComment.str());
        }
    }

    auto *moved_label_class = Program.getRelation("moved_label_class");
    if(moved_label_class)
    {
        for(auto &Output : *moved_label_class)
        {
            gtirb::Addr Ea;
            uint64_t OpIndex;
            std::string Type;

            Output >> Ea >> OpIndex >> Type;
            std::ostringstream NewComment;
            NewComment << " moved label-" << Type;
            updateComment(Module, Comments, Ea, NewComment.str());
        }
    }

    auto *reg_def_use_def_used = Program.getRelation("reg_def_use.def_used");
    if(reg_def_use_def_used)
    {
        for(auto &Output : *reg_def_use_def_used)
        {
            gtirb::Addr EaUse, EaDef;
            uint64_t Index;
            std::string Reg;
            Output >> EaDef >> Reg >> EaUse >> Index;
            std::ostringstream NewComment;
            NewComment << "def(" << Reg << ", " << std::hex << EaDef << std::dec << ")";
            updateComment(Module, Comments, EaUse, NewComment.str());
        }
    }

    auto *missed_jump_table = Program.getRelation("missed_jump_table");
    if(missed_jump_table)
    {
        for(auto &Output : *missed_jump_table)
        {
            gtirb::Addr Ea;
            Output >> Ea;
            std::ostringstream NewComment;
            NewComment << "missed_jump_table";
            updateComment(Module, Comments, Ea, NewComment.str());
        }
    }

    auto *reg_has_base_image = Program.getRelation("reg_has_base_image");
    if(reg_has_base_image)
    {
        for(auto &Output : *reg_has_base_image)
        {
            gtirb::Addr Ea;
            std::string Reg;
            Output >> Ea >> Reg;
            std::ostringstream NewComment;
            NewComment << "hasImageBase(" << Reg << ")";
            updateComment(Module, Comments, Ea, NewComment.str());
        }
    }

    auto *reg_has_got = Program.getRelation("reg_has_got");
    if(reg_has_got)
    {
        for(auto &T : *reg_has_got)
        {
            gtirb::Addr EA;
            std::string Reg;
            T >> EA >> Reg;
            std::ostringstream Comment;
            Comment << "GOT(" << Reg << ")";
            updateComment(Module, Comments, EA, Comment.str());
        }
    }
    if(SelfDiagnose)
    {
        for(auto &Output : *Program.getRelation("false_positive"))
        {
            gtirb::Addr Ea;
            Output >> Ea;
            updateComment(Module, Comments, Ea, "false positive");
        }
        for(auto &Output : *Program.getRelation("false_negative"))
        {
            gtirb::Addr Ea;
            Output >> Ea;
            updateComment(Module, Comments, Ea, "false negative");
        }
        for(auto &Output : *Program.getRelation("bad_symbol_constant"))
        {
            gtirb::Addr Ea;
            uint64_t Index;
            Output >> Ea >> Index;
            std::ostringstream NewComment;
            NewComment << "bad_symbol_constant(" << Index << ")";
            updateComment(Module, Comments, Ea, NewComment.str());
        }
    }
    Module.addAuxData<gtirb::schema::Comments>(std::move(Comments));
}

void updateEntryPoint(gtirb::Module &module, souffle::SouffleProgram &Program)
{
    for(auto &output : *Program.getRelation("entry_point"))
    {
        gtirb::Addr ea;
        output >> ea;

        if(const auto it = module.findCodeBlocksAt(ea); !it.empty())
        {
            module.setEntryPoint(&*it.begin());
        }
    }

    if(module.getFileFormat() != gtirb::FileFormat::RAW && !module.getEntryPoint())
    {
        std::cerr << "WARNING: Failed to set module entry point.\n";
    }
}

void buildDynamicAuxdata(gtirb::Module &Module)
{
    auto DynamicEntries = Module.getAuxData<gtirb::schema::DynamicEntries>();
    if(DynamicEntries)
    {
        for(auto &[Key, Value] : *DynamicEntries)
        {
            if(Key == "INIT")
            {
                auto CB = Module.findCodeBlocksAt(gtirb::Addr(Value));
                if(CB.empty())
                {
                    std::cerr << "WARNING: No code block created at DT_INIT\n";
                }
                else
                {
                    gtirb::UUID UUID = CB.begin()->getUUID();
                    Module.addAuxData<gtirb::schema::ElfDynamicInit>(std::move(UUID));
                }
            }
            else if(Key == "FINI")
            {
                auto CB = Module.findCodeBlocksAt(gtirb::Addr(Value));
                if(CB.empty())
                {
                    std::cerr << "WARNING: No code block created at DT_FINI\n";
                    continue;
                }
                else
                {
                    gtirb::UUID UUID = CB.begin()->getUUID();
                    Module.addAuxData<gtirb::schema::ElfDynamicFini>(std::move(UUID));
                }
            }
        }
    }
}

void shiftThumbBlocks(gtirb::Module &Module)
{
    // Find thumb code blocks.
    std::vector<std::tuple<gtirb::CodeBlock *, uint64_t>> ThumbBlocks;
    for(auto &BI : Module.byte_intervals())
    {
        for(auto &CodeBlock : BI.code_blocks())
        {
            uint64_t Offset = CodeBlock.getOffset();
            if(Offset & 1)
            {
                ThumbBlocks.emplace_back(&CodeBlock, Offset);
            }
        }
    }
    // Shift thumb code blocks.
    for(auto [CodeBlock, Offset] : ThumbBlocks)
    {
        gtirb::ChangeStatus Status;
        gtirb::ByteInterval *BI = CodeBlock->getByteInterval();

        // Relocate the CodeBlock at the original offset less one.
        Status = BI->addBlock(Offset - 1, CodeBlock);
        if(Status != gtirb::ChangeStatus::Accepted)
        {
            std::cerr << "Failed to add thumb block: " << BI->getAddress() << "\n";
        }
    }
}

void buildArchInfo(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    if(Module.getISA() == gtirb::ISA::ARM)
    {
        // ArchInfo may have been extracted from the .ARM.attributes section.
        auto *ArchInfo0 = Module.getAuxData<gtirb::schema::ArchInfo>();
        if(!ArchInfo0)
        {
            // If the information is not found, see if the datalog inferred any
            // arch information.
            std::map<std::string, std::string> ArchInfo;
            for(auto &output : *Program.getRelation("inferred_arch_info"))
            {
                std::string Key;
                std::string Value;
                output >> Key >> Value;

                auto It = ArchInfo.find(Key);
                if(It != ArchInfo.end())
                {
                    std::cerr << "WARNING: Conflicting values for ArchInfo " << Key << ": "
                              << It->second << ", " << Value << "\n";
                }
                ArchInfo[Key] = Value;
            }

            if(ArchInfo.size() > 0)
            {
                Module.addAuxData<gtirb::schema::ArchInfo>(std::move(ArchInfo));
            }
        }
    }
}

void removePreviousModuleContent(gtirb::Module &Module)
{
    for(auto &Bi : Module.byte_intervals())
    {
        std::vector<gtirb::CodeBlock *> CodeToRemove;
        for(auto &Block : Bi.code_blocks())
        {
            CodeToRemove.push_back(&Block);
        }
        for(auto Block : CodeToRemove)
        {
            Bi.removeBlock(Block);
        }
        std::vector<gtirb::DataBlock *> DataToRemove;
        for(auto &Block : Bi.data_blocks())
        {
            DataToRemove.push_back(&Block);
        }
        for(auto Block : DataToRemove)
        {
            Bi.removeBlock(Block);
        }
        std::vector<uint64_t> SymExprOffset;
        for(auto SymExpr : Bi.symbolic_expressions())
        {
            SymExprOffset.push_back(SymExpr.getOffset());
        }
        for(auto Offset : SymExprOffset)
        {
            Bi.removeSymbolicExpression(Offset);
        }
    }
}
void traceIdaGeometryEvidence(gtirb::Module &Module, souffle::SouffleProgram &Program)
{
    auto &Trace = ddisasm::peIdaTrace();
    auto *Evidence = Program.getRelation("analyzer_ida_geometry_evidence");
    if(Trace.enabled() && Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::X64)
    {
        if(!Evidence) throw std::runtime_error("Missing IDA diagnostic relation in compiled rules");
        std::map<std::pair<std::string, std::string>, size_t> Counts;
        for(auto &Tuple : *Evidence)
        {
            std::string Stage, Reason;
            uint64_t Begin, Size;
            Tuple >> Stage >> Reason >> Begin >> Size;
            Trace.range(Module, Stage, Reason, "candidate", Begin, Size, false);
            // Late decisions get a before/after snapshot at the mutation site.
            // Early rules are inspected immediately after block selection.
            if(Stage != "late-functions")
                Trace.range(Module, Stage, Reason, "selected", Begin, Size);
            ++Counts[{Stage, Reason}];
        }
        for(const auto &[Key, Count] : Counts)
            std::cerr << "IDA_RULE_CANDIDATES stage=" << Key.first
                      << " rule=" << Key.second << " count=" << Count << '\n';
    }
    if(Evidence) Evidence->purge();
}

void disassembleModule(gtirb::Context &Context, gtirb::Module &Module,
                       souffle::SouffleProgram &Program, bool SelfDiagnose,
                       const std::vector<std::pair<uint64_t, uint64_t>> &PeRuntimeFunctions)
{
    TransformStageTimer TotalTimer("disassembleModule");
    removeSectionSymbols(Context, Module);
    removeEntryPoint(Module);
    removePreviousModuleContent(Module);
    buildInferredSymbols(Context, Module, Program);
    purgeRelations(Program, {"inferred_symbol", "abi_intrinsic"});
    buildSymbolForwarding(Context, Module, Program);
    purgeRelations(Program, {"copy_relocated_symbol"});
    purgeRelations(Program, {"refined_block"});
    buildCodeBlocks(Context, Module, Program);
    purgeRelations(Program, {"block_information"});
    buildDataBlocks(Context, Module, Program);
    traceIdaGeometryEvidence(Module, Program);
    {
        TransformStageTimer Timer("repairPeX64CanonicalUnwindMetadata");
        const ddisasm::PeUnwindRepairStats Stats =
            ddisasm::repairPeX64CanonicalUnwindMetadata(Module);
        if(Module.getFileFormat() == gtirb::FileFormat::PE
           && Module.getISA() == gtirb::ISA::X64)
        {
            std::cerr << "PE canonical unwind metadata: " << Stats.Diagnostic
                      << ", runtime functions=" << Stats.RuntimeFunctions
                      << ", candidate uses=" << Stats.CandidateUses
                      << ", candidate records=" << Stats.CandidateRecords
                      << ", patched records=" << Stats.PatchedRecords
                      << ", patched bytes=" << Stats.PatchedBytes
                      << ", skipped mixed=" << Stats.SkippedMixedOwners
                      << ", skipped shape=" << Stats.SkippedShape
                      << ", skipped encoding=" << Stats.SkippedEncoding
                      << '\n';
        }
    }
    purgeRelations(
        Program,
        {"analyzer_image_base_offset_symbolic_expr",
         "analyzer_pe_metadata_image_base_offset_symbolic_expr",
         "analyzer_optional_pe_image_base_offset_symbolic_expr",
         "analyzer_dir64_defined_data_symbolic_expr",
         "pe_readonly_contiguous_dir64_code_symbolic_expr", "pe_runtime_function_symbolic_expr",
         "analyzer_delay_import_absolute_symbolic_expr", "pe_ia32_tls_symbolic_expr", "string",
         "symbol_special_encoding", "data_object_boundary", "initialized_data_segment", "bss_data",
         "bss_section"});
    buildAlignments(Module, Program);
    purgeRelations(Program, {"alignment"});
    std::vector<NativePeX64LoopFallthroughCodeInstruction>
        NativeLoopFallthroughCodeInstructions;
    std::set<gtirb::UUID> NativeLoopFallthroughTargetSymbols;
    recoverNativePeX64LoopFallthroughPcRelativeCode(
        Context, Module, Program, PeRuntimeFunctions,
        NativeLoopFallthroughCodeInstructions,
        NativeLoopFallthroughTargetSymbols);
    buildCodeSymbolicInformation(Module, Program);
    purgeRelations(Program,
                   {"code_in_refined_block", "symbolic_expr",
                    "symbolic_expr_symbol_minus_symbol", "symbolic_expr_attribute", "op_immediate",
                    "op_indirect", "instruction"});
    retypeDelphiMetadataBlocks(Context, Module, Program);
    auto RecoveredAnalyzerStrongFlowRanges =
        recoverAnalyzerStrongFlowBlocks(Context, Module, Program);
    recoverAnalyzerMissingFunctions(Context, Module, Program);
    recoverAnalyzerCodeDataIslands(Context, Module, Program);
    recoverAnalyzerConsensusDataRuns(Context, Module, Program);
    recoverAnalyzerFunctionFallthroughBlocks(Context, Module, Program, false);
    recoverAnalyzerUd2Blocks(Context, Module, Program);
    recoverIdaCallFallthroughResynchronizations(Context, Module, Program);
    recoverIdaRel32TerminatedCodeBlocks(Context, Module, Program);
    splitAnalyzerControlFlowDataBoundaries(Context, Module, Program);
    const std::vector<PeIa32PointerProcedureRepair>
        PeIa32PointerProcedureRepairs =
            recoverPeIa32PointerBackedProcedureLattices(
                Context, Module, Program);
    // An interior IDA PROC marker is not by itself enough to choose a GTIRB
    // partition.  Even exact raw/Ghidra agreement admits many valid but
    // reference-incompatible partitions, so functional hidden code is handled
    // by the stricter raw/analyzer-flow recovery above.
    SplitCodeBlockSourceOverrides IdaProcedureSourceOverrides;
    const std::vector<IdaProcedurePartition> IdaProcedurePartitions;
    const SplitCodeBlockChildren AnalyzerCodeLabelChildren =
        splitAnalyzerConfirmedCodeLabels(Context, Module, Program);
    // Exact code-label partitioning can expose a selector table which was
    // previously buried inside a coarse CodeBlock.  Apply the structural
    // data-record recognizers after that partition exists.  Their predicates
    // still require the original listing/relocation evidence and never use a
    // reference GTIRB.
    retypeAnalyzerConfirmedLateDataRecords(Context, Module, Program);
    finalizeNativePeX64LoopFallthroughPcRelativeCode(
        Context, Module, Program, NativeLoopFallthroughCodeInstructions, true);
    buildCfiDirectives(Module, Program);
    // Do not preserve PE SafeSEH as linker-generated symbols.  The MASM
    // printer represents a non-empty table with .SAFESEH directives plus
    // ___safe_se_handler_{table,count} externals, which only exist when the
    // caller enables /SAFESEH.  Keeping this AuxData therefore makes otherwise
    // layout-free assembly depend on an out-of-band linker switch.  Omitting
    // it produces the same empty SafeSEH policy as the reassemblable PE
    // references and keeps the generated assembly self-contained.
    expandSymbolForwarding(Module, Program);
    purgeRelations(Program, {"got_reference"});
    buildFunctions(Module, Program);
    propagateSplitCodeBlockFunctionOwnership(
        Context, Module, AnalyzerCodeLabelChildren);
    propagateSplitIdaProcedureOwnership(
        Context, Module, IdaProcedurePartitions);
    // This should be done after creating all the symbols.
    connectSymbolsToBlocks(Context, Module, Program);
    materializePeIa32PointerProcedureFunctions(
        Context, Module, Program, PeIa32PointerProcedureRepairs);
    std::map<gtirb::UUID, uint64_t> RecoveredAnalyzerFallthroughBlockOwners;
    auto RecoveredAnalyzerFallthroughRanges =
        recoverAnalyzerFunctionFallthroughBlocks(
            Context, Module, Program, true,
            &RecoveredAnalyzerFallthroughBlockOwners);
    RecoveredAnalyzerStrongFlowRanges.insert(
        RecoveredAnalyzerStrongFlowRanges.end(),
        RecoveredAnalyzerFallthroughRanges.begin(),
        RecoveredAnalyzerFallthroughRanges.end());
    // Bounded fallthrough recovery can expose a selector table only after the
    // early reconciliation point.  Re-run the exact structural retyper before
    // CFG construction; it is idempotent for already-correct data.
    retypeAnalyzerConfirmedLateDataRecords(Context, Module, Program);
    if(!RecoveredAnalyzerFallthroughBlockOwners.empty())
    {
        std::set<gtirb::UUID> LiveCodeBlocks;
        for(const gtirb::CodeBlock &Block : Module.code_blocks())
            LiveCodeBlocks.insert(Block.getUUID());
        for(auto It = RecoveredAnalyzerFallthroughBlockOwners.begin();
            It != RecoveredAnalyzerFallthroughBlockOwners.end();)
        {
            if(LiveCodeBlocks.count(It->first) == 0)
                It = RecoveredAnalyzerFallthroughBlockOwners.erase(It);
            else
                ++It;
        }
    }
    if(!RecoveredAnalyzerFallthroughBlockOwners.empty())
    {
        Module.removeAuxData<
            gtirb::schema::AnalyzerFallthroughBlockOwners>();
        Module.addAuxData<gtirb::schema::AnalyzerFallthroughBlockOwners>(
            std::move(RecoveredAnalyzerFallthroughBlockOwners));
    }
    markAnalyzerX64RedundantSegmentPrefixes(Module, Program);
    materializeMasmIndexedImageRelativeDataLabels(Context, Module, Program);
    recoverAnalyzerTrailingBssOperands(Module, Program);
    repairMismatchedPeHighlowExpressions(Module);
    removeUnrelocatedWritableDataExpressions(Module);
    recoverAnalyzerPePcRelativeOperands(
        Context, Module, Program, RecoveredAnalyzerStrongFlowRanges,
        NativeLoopFallthroughTargetSymbols,
        NativeLoopFallthroughCodeInstructions);
    finalizeNativePeX64LoopFallthroughPcRelativeCode(
        Context, Module, Program, NativeLoopFallthroughCodeInstructions, true);
    // Analyzer-confirmed E8/E9 operands are PC-relative and therefore do not
    // carry PE HIGHLOW relocations.  Restore them only after pruning plain
    // absolute expressions from data blocks, otherwise the pruning pass can
    // erase a valid rel32 expression it has no relocation-based way to
    // distinguish from an absolute pointer.
    recoverAnalyzerRel32Operands(Context, Module, Program);
    recoverPeIa32PointerProcedureInternalBranches(
        Context, Module, Program, PeIa32PointerProcedureRepairs);
    // These functions should not create additional symbols.
    buildCFG(Context, Module, Program, AnalyzerCodeLabelChildren,
             IdaProcedureSourceOverrides, IdaProcedurePartitions);
    materializePeIa32PointerProcedureCfg(
        Module, Program, PeIa32PointerProcedureRepairs);
    recoverValidatedIdaCollapsedFunctions(Context, Module, Program);
    retypeMasmDataTargetShortBranches(Context, Module, Program);
    // The short-branch retyper gets first refusal on every real analyzer data
    // target.  Only then remove the remaining one-byte Jcc expressions whose
    // complete encodings belong to exact IDA data and overlap no Ghidra
    // instruction, relocation, pointer slot, or symbolic DWORD.
    removeAnalyzerConfirmedFalseDataExpressions(Module, Program);
    buildPadding(Module, Program);
    buildComments(Module, Program, SelfDiagnose);
    buildDynamicAuxdata(Module);
    updateEntryPoint(Module, Program);
    removeSymbolVersionsFromNames(Module);
    buildArchInfo(Module, Program);
    if(Module.getISA() == gtirb::ISA::ARM)
    {
        shiftThumbBlocks(Module);
    }
    materializePeRuntimeTargetAnchors(Context, Module, Program);
    materializePeExceptionRvaExpressions(Context, Module, Program);
    // Several late PE materializers intentionally add transparent aliases and
    // expressions after functions and the CFG are built.  Revalidate the
    // detector's tiny exact list against the geometry which will actually be
    // serialized.  This second call is idempotent when the instruction block
    // survived and atomically repairs only a surviving DataBlock owner when
    // it did not.
    finalizeNativePeX64LoopFallthroughPcRelativeCode(
        Context, Module, Program,
        std::move(NativeLoopFallthroughCodeInstructions), false);
    // Run after every late PE materializer so an analyzer-specific path cannot
    // reintroduce an unrelocated image-base mask as an address expression.
    removeUnrelocatedPeImageBaseLogicalImmediateExpressions(Module);
    removeOverlappingShortBranchExpressions(Module, Program);
    // PeCodeOperands remains available as a separately tested repair engine,
    // but is intentionally not part of the production PE64 pipeline yet.
    // Its current numeric-target check can reanchor an already-correct RIP
    // expression to a different movable owner and can discard useful local
    // aliases.  Re-enable this call only after the independent-owner movement
    // proof preserves valid existing representations; matching a VA once is
    // not sufficient relocation semantics.
    if(Module.getFileFormat() == gtirb::FileFormat::PE && Module.getISA() == gtirb::ISA::X64)
    {
        TransformStageTimer Timer("recoverPeInlineRvaTables");
        const auto RuntimeScopes=ddisasm::recoverPeRuntimeScopes(Module);
        std::set<uint64_t> OffsetDwords;
        std::vector<std::pair<uint64_t, uint64_t>> ByteRows;
        if(auto *Rows = Program.getRelation("pe_native_declared_offset_dword"))
            for(auto &Row : *Rows)
            {
                gtirb::Addr Address;
                Row >> Address;
                OffsetDwords.insert(static_cast<uint64_t>(Address));
            }
        if(auto *Rows = Program.getRelation("pe_native_declared_data_prefix"))
            for(auto &Row : *Rows)
            {
                gtirb::Addr Address;
                uint64_t Size;
                Row >> Address >> Size;
                const uint64_t Begin = static_cast<uint64_t>(Address);
                if(Size && Begin <= UINT64_MAX - Size) ByteRows.emplace_back(Begin, Begin + Size);
            }
        const auto Recovery = ddisasm::recoverPeInlineRvaTables(
            Context, Module, PeRuntimeFunctions, OffsetDwords, ByteRows, &RuntimeScopes.Scopes);
        if(Recovery.RemovedFalseCodeExpressions)
            std::cerr << "PE inline tables: removed false native branch expressions="
                      << Recovery.RemovedFalseCodeExpressions << '\n';
        std::vector<PeDecodedRvaField> Fields;
        for(const auto &F : Recovery.Fields)
            Fields.push_back({F.Source, F.Target, !F.SourceInCode,
                F.SourceInCode ? PeRvaSourceClass::ExecutableCode : PeRvaSourceClass::ExecutableData});
        std::cerr << "PE must-ImageBase inline tables: declarations=" << OffsetDwords.size()
                  << ", data prefixes=" << ByteRows.size() << ", candidates=" << Recovery.Candidates
                  << ", runtime families/chains/rejected=" << RuntimeScopes.Scopes.size()
                  << '/' << RuntimeScopes.ChainedFunctions << '/' << RuntimeScopes.RejectedFunctions
                  << ", proven bases=" << Recovery.ProvenBases << ", tables=" << Recovery.Tables
                  << ", entries=" << Recovery.Entries << ", retyped bytes=" << Recovery.RetypedBytes
                  << ", preserved leaf suffixes=" << Recovery.PreservedSuffixes
                  << ", rejected bounds/targets/geometry=" << Recovery.RejectedBounds << '/'
                  << Recovery.RejectedTargets << '/' << Recovery.RejectedGeometry
                  << ", flow regions/instructions/steps=" << Recovery.Flow.Regions << '/'
                  << Recovery.Flow.Instructions << '/' << Recovery.Flow.WorklistSteps << '\n';
        if(!Fields.empty())
            printPeRvaExpressionStats("PE must-ImageBase inline dispatch",
                materializePeRvaExpressions(Context, Module, Fields, true, true));
    }
    ddisasm::peIdaTrace().finish(Module);
}

void performSanityChecks(AnalysisPassResult &Result, souffle::SouffleProgram &Program,
                         bool selfDiagnose, bool ignoreErrors)
{
    std::list<std::string> &Messages = ignoreErrors ? Result.Warnings : Result.Errors;
    if(selfDiagnose)
    {
        Result.Warnings.push_back(
            "Perfoming self diagnose (this will only give the right results if "
            "the target program contains all the relocation information)");
        auto falsePositives = Program.getRelation("false_positive");
        if(falsePositives->size() > 0)
        {
            std::stringstream ErrMsg;
            ErrMsg << "False positives: " << falsePositives->size();
            Messages.push_back(ErrMsg.str());
        }
        auto falseNegatives = Program.getRelation("false_negative");
        if(falseNegatives->size() > 0)
        {
            std::stringstream ErrMsg;
            ErrMsg << "False negatives: " << falseNegatives->size();
            Messages.push_back(ErrMsg.str());
        }
        auto badSymbolCnt = Program.getRelation("bad_symbol_constant");
        if(badSymbolCnt->size() > 0)
        {
            std::stringstream ErrMsg;
            ErrMsg << "Bad symbol constants: " << badSymbolCnt->size();
            Messages.push_back(ErrMsg.str());
        }
    }
    auto blockOverlap = Program.getRelation("block_still_overlap");
    for(auto &output : *blockOverlap)
    {
        std::stringstream ErrMsg;
        uint64_t Block1, Block2, Size1, Size2;
        std::string BlockKind1, BlockKind2;
        output >> Block1 >> BlockKind1 >> Size1 >> Block2 >> BlockKind2 >> Size2;
        ErrMsg << "The following code blocks have equal points and remain overlapping: \n"
               << "\t" << BlockKind1 << " at 0x" << std::hex << Block1 << ", " << std::dec << Size1
               << " bytes\n"
               << "\t" << BlockKind2 << " at 0x" << std::hex << Block2 << ", " << std::dec << Size2
               << " bytes\n"
               << "\n\tTo select one of the blocks, re-run ddisasm with hints, e.g.:\n"
               << "\t$ printf 'disassembly.known_block\\t0x" << std::hex << Block1 << "\\t"
               << BlockKind1 << "\\t" << std::dec << Size1 << "\\thint\\n' >> hints.csv\n"
               << "\t$ ddisasm --hints ./hints.csv [...]\n";
        Messages.push_back(ErrMsg.str());
    }

    auto intervalScheduleTie = Program.getRelation("interval_schedule_tie");
    for(auto &output : *intervalScheduleTie)
    {
        std::stringstream WarnMsg;
        uint64_t StartA, BlockA, SizeA, StartB, BlockB, SizeB;
        std::string BlockKindA, BlockKindB;
        output >> BlockA >> BlockKindA >> SizeA >> BlockB >> BlockKindB >> SizeB;
        WarnMsg << "The following block intervals have equal weights (interval scheduling): \n"
                << "\t" << BlockKindA << " at 0x" << std::hex << BlockA << ", " << std::dec << SizeA
                << " bytes (selected)\n"
                << "\t" << BlockKindB << " at 0x" << std::hex << BlockB << ", " << std::dec << SizeB
                << " bytes (not selected)\n"
                << "\n\tTo select the other block, re-run ddisasm with hints, e.g.:\n"
                << "\t$ printf 'disassembly.known_block\\t0x" << std::hex << BlockB << "\\t"
                << BlockKindB << "\\t" << std::dec << SizeB << "\\thint\\n' >> hints.csv\n"
                << "\t$ ddisasm --hints ./hints.csv [...]\n";
        Result.Warnings.push_back(WarnMsg.str());
    }

    auto MissingWeight = Program.getRelation("missing_weight");
    for(auto &Output : *MissingWeight)
    {
        std::stringstream ErrorMsg;
        std::string Missing;
        Output >> Missing;
        ErrorMsg << "Missing Weight:" << Missing << std::endl;
        Messages.push_back(ErrorMsg.str());
    }

    auto UnexpectedNegativeWeight = Program.getRelation("unexpected_negative_heuristic_weight");
    for(auto &Output : *UnexpectedNegativeWeight)
    {
        std::stringstream WarnMsg;
        std::string Heuristic;
        int64_t Weight;
        Output >> Heuristic >> Weight;
        WarnMsg << Heuristic << " was assigned a negative weight " << Weight
                << " but it is designed as a positive heuristic.\n"
                << "Positive heuristics are only computed for unresolved blocks "
                << "but will not cause blocks to become unresolved." << std::endl;
        Result.Warnings.push_back(WarnMsg.str());
    }
}
