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
#include "PeEhMetadata.h"
#include "PeThrowMetadata.h"
#include "PeUnwindMetadata.h"
#include "PeVolatileMetadata.h"

#include <boost/uuid/uuid_generators.hpp>
#include <capstone/capstone.h>
#include <cctype>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <initializer_list>
#include <iostream>
#include <numeric>
#include <optional>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <type_traits>
#include <utility>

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

template <typename Function>
static void runTransformStage(const char *Name, Function &&Fn)
{
    TransformStageTimer Timer(Name);
    std::forward<Function>(Fn)();
}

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
    uint64_t Size;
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
        Insn.Size = Size;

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

// Two-address tuple used by late analyzer-validated RVA recovery.  The
// relation provides the expression source and its exact decoded target.
struct ImageBaseOffsetFallback
{
    ImageBaseOffsetFallback(gtirb::Addr ea) : EA(ea)
    {
    }

    ImageBaseOffsetFallback(souffle::tuple &tuple)
    {
        assert(tuple.size() == 2);
        tuple >> EA >> Target;
    }

    gtirb::Addr EA{0};
    gtirb::Addr Target{0};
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

    size_t RedundantPrefixCount = 0;
    if(Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::X64)
    {
        auto *PrefixNops =
            Module.getAuxData<gtirb::schema::MasmRedundantPrefixNops>();
        if(!PrefixNops)
        {
            Module.addAuxData<gtirb::schema::MasmRedundantPrefixNops>(
                gtirb::schema::MasmRedundantPrefixNops::Type{});
            PrefixNops =
                Module.getAuxData<gtirb::schema::MasmRedundantPrefixNops>();
        }
        for(const auto &[EA, Instruction] : decodedInstructions)
        {
            if(Instruction.Size < 2)
                continue;
            auto Intervals = Module.findByteIntervalsOn(EA);
            if(Intervals.empty())
                continue;
            gtirb::ByteInterval &Interval = *Intervals.begin();
            if(!Interval.getAddress() || EA < *Interval.getAddress())
                continue;
            const uint64_t Offset = static_cast<uint64_t>(EA - *Interval.getAddress());
            if(Offset + Instruction.Size > Interval.getInitializedSize())
                continue;
            const uint8_t *Bytes = Interval.rawBytes<const uint8_t>() + Offset;
            if(Bytes[0] != 0x3e && Bytes[0] != 0x36)
                continue;
            uint64_t Count = 1;
            while(Count < Instruction.Size && Bytes[Count] == Bytes[0])
                ++Count;
            if(Count == Instruction.Size)
                continue;
            (*PrefixNops)[gtirb::Offset(Interval.getUUID(), Offset)] = Count;
            ++RedundantPrefixCount;
        }
    }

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
    if(RedundantPrefixCount != 0)
        std::cerr << "INFO: Marked " << RedundantPrefixCount
                  << " redundant x64 DS/SS instruction-prefix runs\n";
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
    size_t FalsePointerRecordPrefixSplitCount = 0;
    size_t IdaDataPrefixedProcedureSplitCount = 0;
    for(const gtirb::CodeBlock &Block : Module.code_blocks())
    {
        if(!Block.getAddress() || Block.getSize() == 0)
        {
            continue;
        }
        const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
        const uint64_t End = Begin + Block.getSize();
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
    if(RetypedBlocks.empty())
    {
        return;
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
              << SplitShortStringBlockCount
              << " split string/metadata overlaps, " << FalsePointerRecordPrefixSplitCount
              << " analyzer-confirmed false-pointer record prefixes, "
              << IdaDataPrefixedProcedureSplitCount << " IDA data-prefixed procedures); removed "
              << RemovedExpressionCount << " non-relocation expressions\n";
}

struct AnalyzerConditionalReturnCandidate
{
    gtirb::Addr Jump;
    gtirb::Addr Block;
    uint64_t Size;
    gtirb::Addr Function;
};

std::vector<AnalyzerConditionalReturnCandidate>
findAnalyzerConditionalReturnCandidates(gtirb::Module &Module,
                                        souffle::SouffleProgram &Program)
{
    struct RawCandidate
    {
        uint64_t Jump;
        uint64_t Target;
        uint64_t TargetSize;
        uint64_t InstructionSize;
    };
    const ModuleByteReader Reader(Module);
    std::map<uint64_t, RawCandidate> RawCandidates;
    std::set<uint64_t> AmbiguousTargets;
    for(auto &Tuple : *Program.getRelation("analyzer_pcrel_operand"))
    {
        gtirb::Addr OperandAddress, TargetAddress, InstructionAddress;
        uint64_t InstructionSize;
        std::string Kind;
        Tuple >> OperandAddress >> TargetAddress >> InstructionAddress
              >> InstructionSize >> Kind;
        const uint64_t Operand = static_cast<uint64_t>(OperandAddress);
        const uint64_t Target = static_cast<uint64_t>(TargetAddress);
        const uint64_t Instruction =
            static_cast<uint64_t>(InstructionAddress);

        uint64_t OperandSize = 0;
        const auto First = Reader.read(Instruction, 1);
        if(!First)
            continue;
        if(*First >= 0x70 && *First <= 0x7f && InstructionSize == 2
           && Operand == Instruction + 1)
            OperandSize = 1;
        else if(*First == 0x0f && InstructionSize == 6
                && Operand == Instruction + 2)
        {
            const auto Second = Reader.read(Instruction + 1, 1);
            if(Second && *Second >= 0x80 && *Second <= 0x8f)
                OperandSize = 4;
        }
        if(OperandSize == 0)
            continue;
        const auto Raw = Reader.read(Operand, OperandSize);
        if(!Raw)
            continue;
        const int64_t Displacement =
            OperandSize == 1
                ? static_cast<int64_t>(static_cast<int8_t>(*Raw))
                : static_cast<int64_t>(static_cast<int32_t>(*Raw));
        const int64_t Computed =
            static_cast<int64_t>(Operand + OperandSize) + Displacement;
        if(Computed < 0 || static_cast<uint64_t>(Computed) != Target)
            continue;

        const auto RetOpcode = Reader.read(Target, 1);
        if(!RetOpcode)
            continue;
        const uint64_t TargetSize = *RetOpcode == 0xc3 ? 1 : *RetOpcode == 0xc2 ? 3 : 0;
        if(TargetSize == 0)
            continue;
        RawCandidate Candidate{Instruction, Target, TargetSize, InstructionSize};
        auto [It, Inserted] = RawCandidates.emplace(Target, Candidate);
        if(!Inserted
           && (It->second.Jump != Candidate.Jump
               || It->second.TargetSize != Candidate.TargetSize))
            AmbiguousTargets.insert(Target);
    }

    auto *ExpressionSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(ExpressionSizes)
    {
        for(gtirb::ByteInterval &Interval : Module.byte_intervals())
        {
            if(!Interval.getAddress())
                continue;
            const uint64_t IntervalAddress =
                static_cast<uint64_t>(*Interval.getAddress());
            for(auto Element : Interval.symbolic_expressions())
            {
                const uint64_t Offset = Element.getOffset();
                auto SizeIt = ExpressionSizes->find(
                    gtirb::Offset(Interval.getUUID(), Offset));
                if(SizeIt == ExpressionSizes->end()
                   || (SizeIt->second != 1 && SizeIt->second != 4))
                    continue;
                const auto *Value = std::get_if<gtirb::SymAddrConst>(
                    &Element.getSymbolicExpression());
                if(!Value || !Value->Sym || !Value->Sym->getAddress())
                    continue;
                const uint64_t Operand = IntervalAddress + Offset;
                const uint64_t OperandSize = SizeIt->second;
                uint64_t Instruction = 0;
                uint64_t InstructionSize = 0;
                if(OperandSize == 1 && Offset >= 1)
                {
                    const auto Opcode = Reader.read(Operand - 1, 1);
                    if(!Opcode || *Opcode < 0x70 || *Opcode > 0x7f)
                        continue;
                    Instruction = Operand - 1;
                    InstructionSize = 2;
                }
                else if(OperandSize == 4 && Offset >= 2)
                {
                    const auto Opcode = Reader.read(Operand - 2, 2);
                    if(!Opcode || (*Opcode & 0xff) != 0x0f
                       || ((*Opcode >> 8) & 0xff) < 0x80
                       || ((*Opcode >> 8) & 0xff) > 0x8f)
                        continue;
                    Instruction = Operand - 2;
                    InstructionSize = 6;
                }
                else
                {
                    continue;
                }
                const auto Raw = Reader.read(Operand, OperandSize);
                if(!Raw)
                    continue;
                const int64_t Displacement =
                    OperandSize == 1
                        ? static_cast<int64_t>(static_cast<int8_t>(*Raw))
                        : static_cast<int64_t>(static_cast<int32_t>(*Raw));
                const int64_t Computed =
                    static_cast<int64_t>(Operand + OperandSize) + Displacement;
                const int64_t Existing = static_cast<int64_t>(
                    static_cast<uint64_t>(*Value->Sym->getAddress()))
                    + Value->Offset;
                if(Computed < 0 || Existing != Computed)
                    continue;
                const uint64_t Target = static_cast<uint64_t>(Computed);
                const auto RetOpcode = Reader.read(Target, 1);
                if(!RetOpcode)
                    continue;
                const uint64_t TargetSize =
                    *RetOpcode == 0xc3 ? 1 : *RetOpcode == 0xc2 ? 3 : 0;
                if(TargetSize == 0)
                    continue;
                RawCandidate Candidate{
                    Instruction, Target, TargetSize, InstructionSize};
                auto [It, Inserted] = RawCandidates.emplace(Target, Candidate);
                if(!Inserted
                   && (It->second.Jump != Candidate.Jump
                       || It->second.TargetSize != Candidate.TargetSize))
                    AmbiguousTargets.insert(Target);
            }
        }
    }
    for(uint64_t Target : AmbiguousTargets)
        RawCandidates.erase(Target);
    if(RawCandidates.empty())
        return {};

    std::set<std::pair<uint64_t, uint64_t>> AnalyzerBlocks;
    std::map<uint64_t, uint64_t> SourceBlocks;
    std::set<uint64_t> AmbiguousSources;
    for(auto &Tuple : *Program.getRelation("analyzer_code_block"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        const uint64_t Value = static_cast<uint64_t>(Address);
        if(RawCandidates.count(Value) != 0)
            AnalyzerBlocks.emplace(Value, Size);
        for(const auto &[Target, Candidate] : RawCandidates)
        {
            if(Value <= Candidate.Jump
               && Candidate.Jump + Candidate.InstructionSize <= Value + Size)
            {
                auto [It, Inserted] = SourceBlocks.emplace(Target, Value);
                if(!Inserted && It->second != Value)
                    AmbiguousSources.insert(Target);
            }
        }
    }
    for(uint64_t Target : AmbiguousSources)
        SourceBlocks.erase(Target);

    std::set<std::pair<uint64_t, uint64_t>> NeededEdges;
    for(const auto &[Target, Source] : SourceBlocks)
        NeededEdges.emplace(Source, Target);
    std::set<std::pair<uint64_t, uint64_t>> AnalyzerEdges;
    for(auto &Tuple : *Program.getRelation("analyzer_intra_code_edge"))
    {
        gtirb::Addr Source, Target;
        Tuple >> Source >> Target;
        const std::pair<uint64_t, uint64_t> Edge{
            static_cast<uint64_t>(Source), static_cast<uint64_t>(Target)};
        if(NeededEdges.count(Edge) != 0)
            AnalyzerEdges.insert(Edge);
    }

    std::map<uint64_t, uint64_t> Owners;
    std::set<uint64_t> AmbiguousOwners;
    std::map<uint64_t, uint64_t> TargetOwners;
    std::set<uint64_t> AmbiguousTargetOwners;
    std::set<uint64_t> NeededSourceBlocks;
    for(const auto &[Target, Source] : SourceBlocks)
        NeededSourceBlocks.insert(Source);
    souffle::Relation *OwnerRelation =
        Program.getRelation("analyzer_code_block_owner");
    if(!OwnerRelation)
        return {};
    for(auto &Tuple : *OwnerRelation)
    {
        gtirb::Addr Block, Function;
        uint64_t Size;
        Tuple >> Block >> Size >> Function;
        const uint64_t BlockAddress = static_cast<uint64_t>(Block);
        const uint64_t FunctionAddress = static_cast<uint64_t>(Function);
        if(NeededSourceBlocks.count(BlockAddress) != 0)
        {
            auto [It, Inserted] = Owners.emplace(BlockAddress, FunctionAddress);
            if(!Inserted && It->second != FunctionAddress)
                AmbiguousOwners.insert(BlockAddress);
        }
        auto Candidate = RawCandidates.find(BlockAddress);
        if(Candidate != RawCandidates.end()
           && Size == Candidate->second.TargetSize)
        {
            auto [It, Inserted] =
                TargetOwners.emplace(BlockAddress, FunctionAddress);
            if(!Inserted && It->second != FunctionAddress)
                AmbiguousTargetOwners.insert(BlockAddress);
        }
    }

    std::vector<AnalyzerConditionalReturnCandidate> Result;
    for(const auto &[Target, Candidate] : RawCandidates)
    {
        if(AnalyzerBlocks.count({Target, Candidate.TargetSize}) == 0)
            continue;
        auto Source = SourceBlocks.find(Target);
        if(Source == SourceBlocks.end()
           || AmbiguousOwners.count(Source->second) != 0)
            continue;
        auto Owner = Owners.find(Source->second);
        auto TargetOwner = TargetOwners.find(Target);
        if(Owner == Owners.end() || TargetOwner == TargetOwners.end()
           || AmbiguousTargetOwners.count(Target) != 0
           || Owner->second != TargetOwner->second
           || AnalyzerEdges.count({Source->second, Target}) == 0)
            continue;
        Result.push_back(
            {gtirb::Addr(Candidate.Jump), gtirb::Addr(Target),
             Candidate.TargetSize, gtirb::Addr(Owner->second)});
    }
    std::sort(Result.begin(), Result.end(), [](const auto &Left, const auto &Right) {
        return std::tie(Left.Block, Left.Jump, Left.Function)
             < std::tie(Right.Block, Right.Jump, Right.Function);
    });
    return Result;
}

// Materialize procedure entries independently confirmed by Ghidra, IDA, and
// an incoming analyzer CFG edge when weighted interval selection retained the
// same bytes only as data.  The Datalog relation is already restricted to
// missing final code-block starts, so this pass remains proportional to the
// handful of actual conflicts rather than to every analyzer function.
void recoverAnalyzerMissingFunctions(gtirb::Context &Context, gtirb::Module &Module,
                                     souffle::SouffleProgram &Program,
                                     bool BranchTargetsOnly = false)
{
    struct IndexedBlock
    {
        gtirb::Addr Begin;
        gtirb::Addr End;
        gtirb::UUID Id;
    };
    struct ByteIntervalBlockIndex
    {
        std::vector<IndexedBlock> Code;
        std::vector<gtirb::Addr> CodePrefixMaxEnd;
        std::vector<IndexedBlock> Data;
        std::vector<gtirb::Addr> DataPrefixMaxEnd;
    };

    // The relation can be large for analyzer-heavy binaries.  Re-scanning
    // every block in the byte interval for every tuple makes this pass
    // quadratic.  Cache an overlap index and invalidate it only when this
    // pass actually mutates that byte interval.
    std::map<gtirb::ByteInterval *, ByteIntervalBlockIndex> BlockIndexes;
    auto GetBlockIndex = [&](gtirb::ByteInterval &ByteInterval)
        -> ByteIntervalBlockIndex & {
        auto [It, Inserted] = BlockIndexes.try_emplace(&ByteInterval);
        if(!Inserted)
        {
            return It->second;
        }

        ByteIntervalBlockIndex &Index = It->second;
        for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
        {
            if(Block.getAddress())
            {
                Index.Code.push_back(
                    {*Block.getAddress(), *Block.getAddress() + Block.getSize(), Block.getUUID()});
            }
        }
        for(gtirb::DataBlock &Block : ByteInterval.data_blocks())
        {
            if(Block.getAddress())
            {
                Index.Data.push_back(
                    {*Block.getAddress(), *Block.getAddress() + Block.getSize(), Block.getUUID()});
            }
        }

        auto Prepare = [](std::vector<IndexedBlock> &Blocks,
                          std::vector<gtirb::Addr> &PrefixMaxEnd) {
            std::stable_sort(Blocks.begin(), Blocks.end(),
                             [](const IndexedBlock &A, const IndexedBlock &B) {
                                 return A.Begin < B.Begin;
                             });
            PrefixMaxEnd.reserve(Blocks.size());
            for(const IndexedBlock &Block : Blocks)
            {
                gtirb::Addr MaxEnd = Block.End;
                if(!PrefixMaxEnd.empty() && MaxEnd < PrefixMaxEnd.back())
                {
                    MaxEnd = PrefixMaxEnd.back();
                }
                PrefixMaxEnd.push_back(MaxEnd);
            }
        };
        Prepare(Index.Code, Index.CodePrefixMaxEnd);
        Prepare(Index.Data, Index.DataPrefixMaxEnd);
        return Index;
    };

    size_t Recovered = 0;
    size_t SkippedPartialOverlap = 0;
    std::set<std::pair<gtirb::Addr, uint64_t>> BranchTargetBlocks;
    std::set<std::pair<gtirb::Addr, uint64_t>> RequestedSpans;
    size_t BranchTargetCandidateCount = 0;
    if(BranchTargetsOnly)
    {
        for(auto &Tuple : *Program.getRelation(
                "analyzer_conditional_branch_target_block_evidence"))
        {
            gtirb::Addr Jump, Block, Function;
            uint64_t Size;
            Tuple >> Jump >> Block >> Size >> Function;
            BranchTargetBlocks.emplace(Block, Size);
            RequestedSpans.emplace(Block, Size);
            ++BranchTargetCandidateCount;
        }
    }
    if(BranchTargetCandidateCount != 0)
        std::cerr << "INFO: Validated " << BranchTargetCandidateCount
                  << " analyzer conditional-branch target block candidates\n";
    if(!BranchTargetsOnly)
    {
        for(auto &Tuple :
            *Program.getRelation("analyzer_missing_reached_function_span"))
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            RequestedSpans.emplace(Address, Size);
        }
    }
    for(const auto &[Address, Size] : RequestedSpans)
    {
        if(Size == 0)
        {
            continue;
        }

        if(BranchTargetsOnly)
        {
            bool AlreadyCode = false;
            for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(Address))
            {
                if(Block.getSize() == Size)
                {
                    AlreadyCode = true;
                    break;
                }
            }
            if(AlreadyCode)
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
        gtirb::CodeBlock *PartialCodeBlock = nullptr;
        const bool AllowBranchTargetSplit =
            BranchTargetBlocks.count({Address, Size}) != 0;
        ByteIntervalBlockIndex &BlockIndex = GetBlockIndex(ByteInterval);
        const auto CodeHi = std::lower_bound(
            BlockIndex.Code.begin(), BlockIndex.Code.end(), End,
            [](const IndexedBlock &Block, gtirb::Addr Limit) { return Block.Begin < Limit; });
        const size_t CodeHiIndex =
            static_cast<size_t>(std::distance(BlockIndex.Code.begin(), CodeHi));
        const auto CodeLo = std::upper_bound(BlockIndex.CodePrefixMaxEnd.begin(),
                                             BlockIndex.CodePrefixMaxEnd.begin() + CodeHiIndex,
                                             Address);
        const size_t CodeLoIndex = static_cast<size_t>(
            std::distance(BlockIndex.CodePrefixMaxEnd.begin(), CodeLo));
        for(size_t I = CodeLoIndex; I < CodeHiIndex; ++I)
        {
            const IndexedBlock &Span = BlockIndex.Code[I];
            if(!(Span.Begin < End && Address < Span.End))
            {
                continue;
            }
            auto *Block = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                gtirb::Node::getByUUID(Context, Span.Id));
            if(!Block || !Block->getAddress())
            {
                continue;
            }
            const gtirb::Addr BlockEnd = *Block->getAddress() + Block->getSize();
            if(*Block->getAddress() < End && Address < BlockEnd)
            {
                if(*Block->getAddress() < Address || End < BlockEnd)
                {
                    if(!AllowBranchTargetSplit
                       || (PartialCodeBlock && PartialCodeBlock != Block))
                    {
                        PartialOverlap = true;
                        break;
                    }
                    PartialCodeBlock = Block;
                    continue;
                }
                CodeToRemove.push_back(Block);
            }
        }
        if(!PartialOverlap)
        {
            const auto DataHi = std::lower_bound(
                BlockIndex.Data.begin(), BlockIndex.Data.end(), End,
                [](const IndexedBlock &Block, gtirb::Addr Limit) {
                    return Block.Begin < Limit;
                });
            const size_t DataHiIndex =
                static_cast<size_t>(std::distance(BlockIndex.Data.begin(), DataHi));
            const auto DataLo = std::upper_bound(BlockIndex.DataPrefixMaxEnd.begin(),
                                                 BlockIndex.DataPrefixMaxEnd.begin()
                                                     + DataHiIndex,
                                                 Address);
            const size_t DataLoIndex = static_cast<size_t>(
                std::distance(BlockIndex.DataPrefixMaxEnd.begin(), DataLo));
            for(size_t I = DataLoIndex; I < DataHiIndex; ++I)
            {
                const IndexedBlock &Span = BlockIndex.Data[I];
                if(!(Span.Begin < End && Address < Span.End))
                {
                    continue;
                }
                auto *Block = gtirb::dyn_cast_or_null<gtirb::DataBlock>(
                    gtirb::Node::getByUUID(Context, Span.Id));
                if(!Block || !Block->getAddress())
                {
                    continue;
                }
                const gtirb::Addr BlockEnd = *Block->getAddress() + Block->getSize();
                if(*Block->getAddress() < End && Address < BlockEnd)
                {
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
        }
        if(PartialOverlap || DataToRemove.empty())
        {
            SkippedPartialOverlap += PartialOverlap ? 1 : 0;
            continue;
        }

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
        gtirb::CodeBlock *RecoveredBlock = nullptr;
        if(PartialCodeBlock)
        {
            const gtirb::Addr OriginalBegin = *PartialCodeBlock->getAddress();
            const gtirb::Addr OriginalEnd =
                OriginalBegin + PartialCodeBlock->getSize();
            const gtirb::DecodeMode DecodeMode =
                PartialCodeBlock->getDecodeMode();
            if(OriginalBegin < Address)
            {
                PartialCodeBlock->setSize(
                    static_cast<uint64_t>(Address - OriginalBegin));
            }
            else if(OriginalBegin == Address)
            {
                PartialCodeBlock->setSize(Size);
                RecoveredBlock = PartialCodeBlock;
            }
            else
            {
                throw std::runtime_error(
                    "conditional return split begins after recovered block");
            }
            if(End < OriginalEnd)
            {
                ByteInterval.addBlock<gtirb::CodeBlock>(
                    Context,
                    static_cast<uint64_t>(End - *ByteInterval.getAddress()),
                    static_cast<uint64_t>(OriginalEnd - End), DecodeMode);
            }
        }
        if(!RecoveredBlock)
        {
            const uint64_t Offset = Address - *ByteInterval.getAddress();
            RecoveredBlock = ByteInterval.addBlock<gtirb::CodeBlock>(
                Context, Offset, Size, gtirb::DecodeMode::Default);
        }
        if(Alignment && Alignments)
        {
            (*Alignments)[RecoveredBlock->getUUID()] = *Alignment;
        }
        BlockIndexes.erase(&ByteInterval);
        ++Recovered;
    }
    if(Recovered != 0 || SkippedPartialOverlap != 0)
    {
        if(BranchTargetsOnly)
            std::cerr << "INFO: Late-recovered " << Recovered
                      << " analyzer conditional-branch target spans as code; skipped "
                      << SkippedPartialOverlap << " partial overlaps\n";
        else
            std::cerr << "INFO: Recovered " << Recovered
                      << " missing analyzer-reached procedure spans as code; skipped "
                      << SkippedPartialOverlap << " partial overlaps\n";
    }
}

// Recover complete Ghidra basic-block graphs rooted at a structurally verified
// function-pointer-table entry.  The Datalog relation follows only
// jump/fallthrough edges, never calls.  Process address-contiguous graph runs
// atomically so an accidental surviving instruction which crosses an analyzer
// block boundary cannot prevent recovery of the surrounding real code.
void recoverAnalyzerStrongFlowBlocks(gtirb::Context &Context, gtirb::Module &Module,
                                     souffle::SouffleProgram &Program)
{
    struct AnalyzerBlock
    {
        uint64_t Begin;
        uint64_t Size;
    };
    std::vector<AnalyzerBlock> Blocks;
    for(auto &Tuple : *Program.getRelation("analyzer_missing_strong_flow_block"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size != 0)
        {
            Blocks.push_back({static_cast<uint64_t>(Address), Size});
        }
    }
    std::sort(Blocks.begin(), Blocks.end(), [](const auto &Left, const auto &Right) {
        if(Left.Begin != Right.Begin)
        {
            return Left.Begin < Right.Begin;
        }
        return Left.Size < Right.Size;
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
    for(size_t First = 0; First < Blocks.size();)
    {
        size_t Last = First + 1;
        uint64_t RunBegin = Blocks[First].Begin;
        uint64_t RunEnd = RunBegin + Blocks[First].Size;
        while(Last < Blocks.size() && Blocks[Last].Begin == RunEnd)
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
        for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
        {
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
        for(gtirb::DataBlock &Block : ByteInterval.data_blocks())
        {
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
        }
        for(size_t Index = First; Index < Last; ++Index)
        {
            gtirb::CodeBlock *Code = ByteInterval.addBlock<gtirb::CodeBlock>(
                Context,
                Blocks[Index].Begin - static_cast<uint64_t>(*ByteInterval.getAddress()),
                Blocks[Index].Size, gtirb::DecodeMode::Default);
            if(Index == First && RecoveredAlignment && Alignments)
            {
                (*Alignments)[Code->getUUID()] = *RecoveredAlignment;
            }
        }
        RecoveredBlocks += Last - First;
        First = Last;
    }
    if(RecoveredBlocks != 0 || SkippedRuns != 0)
    {
        std::cerr << "INFO: Recovered " << RecoveredBlocks
                  << " strong-flow analyzer blocks as code; skipped " << SkippedRuns
                  << " incomplete runs\n";
    }
}

// Recover a run that recursive descent left as data even though every
// instruction in the run was independently decoded by Ghidra and IDA inside
// an IDA procedure.  The data must form a complete island between two existing
// code blocks; this prevents the recovery from consuming an adjacent table.
void recoverAnalyzerCodeDataIslands(gtirb::Context &Context, gtirb::Module &Module,
                                    souffle::SouffleProgram &Program)
{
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
                if(Block.getAddress())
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
        auto Intervals = Module.findByteIntervalsOn(Item.Begin);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || Item.End > *ByteInterval.getAddress() + ByteInterval.getSize())
            continue;

        bool CodeOverlap = false;
        for(gtirb::CodeBlock &Block : ByteInterval.code_blocks())
        {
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
            ++SkippedCodeOverlap;
            continue;
        }

        std::vector<gtirb::DataBlock *> Overlaps;
        for(gtirb::DataBlock &Block : ByteInterval.data_blocks())
        {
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
            ++SkippedIncompleteCoverage;
            continue;
        }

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
// data.  Restore only an exact whole-DataBlock match; partial carving remains
// forbidden.
void recoverAnalyzerFunctionFallthroughBlocks(gtirb::Context &Context,
                                               gtirb::Module &Module,
                                               souffle::SouffleProgram &Program)
{
    size_t Recovered = 0;
    for(auto &Tuple : *Program.getRelation("analyzer_missing_function_fallthrough_block"))
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        if(Size == 0)
            continue;
        if(!Module.findCodeBlocksOn(Address).empty())
            continue;

        gtirb::DataBlock *Data = nullptr;
        for(gtirb::DataBlock &Block : Module.findDataBlocksOn(Address))
        {
            if(Block.getAddress() && *Block.getAddress() == Address
               && Block.getSize() == Size)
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
        ++Recovered;
    }
    if(Recovered != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " analyzer intra-function fallthrough blocks as code\n";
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

// Some PE64 metadata stores an ImageBaseOffset32 followed by a reserved zero
// DWORD in an eight-byte record.  A broad pointer inference can assign the
// expression the container width and make MASM emit `QWORD IMAGEREL`, which is
// not a valid initializer.  Narrow only when the raw high DWORD is zero and
// the low DWORD exactly equals the existing SymAddrAddr semantics.
void narrowPeX64ZeroExtendedImageRelativeExpressions(gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;
    auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!Sizes)
        return;

    const ModuleByteReader Reader(Module);
    size_t Narrowed = 0;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        const uint64_t Base = static_cast<uint64_t>(*Interval.getAddress());
        for(auto Element : Interval.symbolic_expressions())
        {
            const uint64_t Offset = Element.getOffset();
            auto SizeIt = Sizes->find(gtirb::Offset(Interval.getUUID(), Offset));
            if(SizeIt == Sizes->end() || SizeIt->second != 8)
                continue;
            const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                &Element.getSymbolicExpression());
            if(!Value || !Value->Sym1 || !Value->Sym2 || Value->Scale == 0
               || !Value->Attributes.empty() || !Value->Sym1->getAddress()
               || Value->Sym2->getName() != "__ImageBase")
                continue;
            const auto Raw = Reader.read(Base + Offset, 8);
            if(!Raw || *Raw > UINT32_MAX)
                continue;
            const int64_t Sym1 = static_cast<int64_t>(
                static_cast<uint64_t>(*Value->Sym1->getAddress()));
            const int64_t Sym2 = static_cast<int64_t>(
                static_cast<uint64_t>(Module.getPreferredAddr()));
            const int64_t Encoded = (Sym1 - Sym2) / Value->Scale + Value->Offset;
            if(Encoded < 0 || static_cast<uint64_t>(Encoded) != *Raw)
                continue;
            SizeIt->second = 4;
            ++Narrowed;
        }
    }
    if(Narrowed != 0)
        std::cerr << "INFO: Narrowed " << Narrowed
                  << " zero-extended PE64 IMAGEREL expressions from 8 to 4 bytes\n";
}

// A four-byte PE HIGHLOW expression can inherit accidental x86 instruction
// boundaries when code is later retyped as data.  A symbolic DWORD split over
// multiple DataBlocks is not useful to the printer and can preserve a stale
// one-byte opcode boundary inside the relocation field.  Repartition only
// fields which already have a four-byte symbolic expression, contain no final
// code, and are covered by multiple otherwise-unreferenced DataBlocks.  The
// relocation itself supplies both exact boundaries; no analyzer address or
// byte signature is involved.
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

    std::set<gtirb::UUID> ReferredDataBlocks;
    for(const gtirb::Symbol &Symbol : Module.symbols())
    {
        if(const auto *Block = Symbol.getReferent<gtirb::DataBlock>())
        {
            ReferredDataBlocks.insert(Block->getUUID());
        }
    }
    const auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();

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
        for(const gtirb::DataBlock *Block : Blocks)
        {
            if(!Block->getAddress()
               || static_cast<uint64_t>(*Block->getAddress()) != Cursor
               || ReferredDataBlocks.count(Block->getUUID()) != 0
               || (Alignments && Alignments->count(Block->getUUID()) != 0))
            {
                HasMetadata = true;
                break;
            }
            Cursor += Block->getSize();
        }
        if(HasMetadata || WindowBegin > Address || Cursor < Address + 4)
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
    for(auto &Tuple : *Program.getRelation("analyzer_ida_procedure_candidate"))
    {
        gtirb::Addr Address;
        Tuple >> Address;
        IdaProcedureEntries.insert(static_cast<uint64_t>(Address));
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
        bool ExactCodeTarget = false;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(gtirb::Addr(DecodedTarget)))
        {
            if(Block.getAddress()
               && static_cast<uint64_t>(*Block.getAddress())
                      == static_cast<uint64_t>(DecodedTarget))
            {
                ExactCodeTarget = true;
                break;
            }
        }
        if(!ExactCodeTarget)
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
        std::set<uint64_t> CutPoints{Begin, End};
        size_t DirectCalls = 0;
        size_t ConditionalBranches = 0;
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
            if(IsJump && !IsConditionalBranch)
            {
                Valid = false;
                break;
            }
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
            if(IsReturn)
                ++Returns;

            DecodedInstructions.push_back(
                {Instruction.address, Instruction.size,
                 Instruction.address + X86.encoding.imm_offset, X86.encoding.imm_size, Target,
                 IsCall, IsConditionalBranch, IsReturn});
        }
        Valid = Valid && Cursor == End && Returns == 1 && !DecodedInstructions.empty()
                && DecodedInstructions.back().Return
                && DirectCalls >= 4 && ConditionalBranches >= 2 && BackwardBranch;
        for(uint64_t Target : BranchTargets)
            Valid = Valid && InstructionStarts.count(Target) != 0;
        if(!Valid)
        {
            cs_free(Instructions, InstructionCount);
            continue;
        }

        auto Intervals = Module.findByteIntervalsOn(CollapsedAddress);
        if(Intervals.empty())
        {
            cs_free(Instructions, InstructionCount);
            continue;
        }
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || End > static_cast<uint64_t>(*ByteInterval.getAddress()) + ByteInterval.getSize())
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
            HasCodeOverlap = HasCodeOverlap || (BlockBegin < End && Begin < BlockEnd);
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
            if(BlockBegin < End && Begin < BlockEnd)
            {
                DataToRemove.push_back(&Block);
                Coverage.emplace_back(std::max(BlockBegin, Begin), std::min(BlockEnd, End));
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

        std::map<uint64_t, gtirb::Symbol *> CallSymbols;
        for(const Decoded &Instruction : DecodedInstructions)
        {
            if(!Instruction.Call)
                continue;
            gtirb::Symbol *Symbol =
                findSymbol(Module, gtirb::Addr(*Instruction.Target),
                           HexName("FUN_", *Instruction.Target));
            if(!Symbol)
            {
                Valid = false;
                break;
            }
            CallSymbols.emplace(*Instruction.Target, Symbol);
        }

        std::set<gtirb::UUID> RemovedBlockUuids;
        for(gtirb::DataBlock *Block : DataToRemove)
            RemovedBlockUuids.insert(Block->getUUID());
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            auto *Referent = Symbol.getReferent<gtirb::DataBlock>();
            if(!Referent || RemovedBlockUuids.count(Referent->getUUID()) == 0)
                continue;
            const std::string &Name = Symbol.getName();
            bool Allowed = Name == EntryLocalName || Name == FunctionName;
            for(uint64_t Target : BranchTargets)
                Allowed = Allowed || Name == HexName(".L_", Target);
            if(!Allowed)
            {
                Valid = false;
                break;
            }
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
            AddFragment(std::max(End, BlockBegin), BlockEnd);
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
                Symbol = Module.addSymbol(Context, gtirb::Addr(Target), Name);
            Symbol->setReferent(Blocks.at(Target));
            BranchSymbols.emplace(Target, Symbol);
        }

        auto *ExpressionSizes =
            Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
        std::set<uint64_t> ExistingExpressionOffsets;
        for(auto Expression : ByteInterval.symbolic_expressions())
            ExistingExpressionOffsets.insert(Expression.getOffset());
        for(const Decoded &Instruction : DecodedInstructions)
        {
            if(!Instruction.Call && !Instruction.ConditionalBranch)
                continue;
            const uint64_t Offset = Instruction.OperandAddress
                                    - static_cast<uint64_t>(*ByteInterval.getAddress());
            if(ExistingExpressionOffsets.count(Offset) != 0)
                continue;
            gtirb::Symbol *Symbol = Instruction.Call
                                        ? CallSymbols.at(*Instruction.Target)
                                        : BranchSymbols.at(*Instruction.Target);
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
        }

        ++Recovered;
        cs_free(Instructions, InstructionCount);
    }
    cs_close(&Handle);
    if(Recovered != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " structurally validated IDA-collapsed functions\n";
}

// Restore analyzer-confirmed PE32+ PC-relative operands without changing the
// final code/data partition.  The Hints loader publishes a candidate only
// when one unique DWORD in the exact instruction bytes equals
// target-next_instruction.  Recheck that arithmetic against the original PE,
// require the complete instruction span to survive in one final code or data
// block, and reuse an existing target/containing-block symbol as anchor.
void recoverAnalyzerX64PcRelativeOperands(gtirb::Context &Context,
                                          gtirb::Module &Module,
                                          souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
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
    std::set<uint64_t> ValidatedConditionalTargets;
    for(auto &Tuple : *Program.getRelation(
            "analyzer_conditional_branch_target_block_evidence"))
    {
        gtirb::Addr Jump, Target, Function;
        uint64_t Size;
        Tuple >> Jump >> Target >> Size >> Function;
        ValidatedConditionalTargets.insert(static_cast<uint64_t>(Target));
    }
    const std::regex LocalPattern(R"(^\.L_([0-9a-fA-F]+)$)");
    const std::regex FunctionPattern(R"(^FUN_([0-9a-fA-F]+)$)");
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        if(Symbol.getAddress())
            ExactSymbols[static_cast<uint64_t>(*Symbol.getAddress())].push_back(&Symbol);

        std::smatch Match;
        const std::string Name = Symbol.getName();
        uint64_t NamedAddress = 0;
        bool IsLocal = false;
        bool IsFunction = false;
        if(std::regex_match(Name, Match, LocalPattern))
        {
            NamedAddress = std::stoull(Match[1].str(), nullptr, 16);
            IsLocal = true;
        }
        else if(std::regex_match(Name, Match, FunctionPattern))
        {
            NamedAddress = std::stoull(Match[1].str(), nullptr, 16);
            IsFunction = true;
        }
        else
            continue;

        if(IsLocal)
            LocalTargets.emplace(NamedAddress, &Symbol);
        if(IsFunction)
            FunctionTargets.emplace(NamedAddress, &Symbol);
        if(const auto *Block = Symbol.getReferent<gtirb::CodeBlock>())
            AnchorsByReferent[Block->getUUID()].push_back({NamedAddress, &Symbol});
        else if(const auto *Block = Symbol.getReferent<gtirb::DataBlock>())
            AnchorsByReferent[Block->getUUID()].push_back({NamedAddress, &Symbol});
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
        std::sort(Symbols.begin(), Symbols.end(), [](const auto *Left, const auto *Right) {
            return Left->getName() < Right->getName();
        });
    }

    auto CreateExactJumpTarget = [&](uint64_t Target,
                                     bool RequireBlock) -> gtirb::Symbol * {
        gtirb::CodeBlock *TargetBlock = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Target)))
        {
            if(TargetBlock && TargetBlock != &Block)
                return nullptr;
            TargetBlock = &Block;
        }
        if(!TargetBlock && RequireBlock)
        {
            if(Module.findDataBlocksOn(gtirb::Addr(Target)).empty())
                return nullptr;
            gtirb::ByteInterval *Interval = nullptr;
            for(gtirb::ByteInterval &Candidate :
                Module.findByteIntervalsOn(gtirb::Addr(Target)))
            {
                if(!Candidate.getAddress() || !Candidate.getSection()
                   || !Candidate.getSection()->isFlagSet(
                       gtirb::SectionFlag::Executable))
                    continue;
                if(Interval && Interval != &Candidate)
                    return nullptr;
                Interval = &Candidate;
            }
            if(!Interval)
                return nullptr;
            TargetBlock = Interval->addBlock<gtirb::CodeBlock>(
                Context,
                Target - static_cast<uint64_t>(*Interval->getAddress()), 0,
                gtirb::DecodeMode::Default);
        }
        if(!TargetBlock)
        {
            gtirb::ByteInterval *TargetInterval = nullptr;
            for(gtirb::ByteInterval &Interval :
                Module.findByteIntervalsOn(gtirb::Addr(Target)))
            {
                if(!Interval.getAddress() || !Interval.getSection()
                   || !Interval.getSection()->isFlagSet(
                       gtirb::SectionFlag::Executable))
                    continue;
                if(TargetInterval && TargetInterval != &Interval)
                    return nullptr;
                TargetInterval = &Interval;
            }
            if(!TargetInterval)
                return nullptr;
        }

        std::ostringstream Name;
        Name << ".L_" << std::hex << Target;
        gtirb::Symbol *Symbol =
            findSymbol(Module, gtirb::Addr(Target), Name.str());
        if(!Symbol)
            Symbol = Module.addSymbol(Context, gtirb::Addr(Target), Name.str());
        Symbol->setAtEnd(false);
        if(TargetBlock)
            Symbol->setReferent(TargetBlock);
        else if(!Symbol->getAddress()
                || static_cast<uint64_t>(*Symbol->getAddress()) != Target)
            Symbol->setAddress(gtirb::Addr(Target));
        ExactSymbols[Target].push_back(Symbol);
        LocalTargets[Target] = Symbol;
        if(TargetBlock)
            AnchorsByReferent[TargetBlock->getUUID()].push_back({Target, Symbol});
        return Symbol;
    };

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

    auto ResolveTarget = [&](uint64_t Target, const std::string &Kind)
        -> std::optional<Anchor> {
        if(Kind == "call")
        {
            if(auto It = FunctionTargets.find(Target); It != FunctionTargets.end())
                return Anchor{Target, It->second};
        }
        else
        {
            if(Kind == "jcc8")
            {
                if(auto It = LocalTargets.find(Target);
                   It != LocalTargets.end())
                {
                    if(const auto *Code =
                           It->second->getReferent<gtirb::CodeBlock>();
                       Code && Code->getAddress()
                       && static_cast<uint64_t>(*Code->getAddress()) == Target)
                        return Anchor{Target, It->second};
                }
                if(gtirb::Symbol *Symbol =
                       CreateExactJumpTarget(Target, true))
                    return Anchor{Target, Symbol};
                return std::nullopt;
            }
            if(auto It = LocalTargets.find(Target); It != LocalTargets.end())
                return Anchor{Target, It->second};
        }
        if(auto It = ExactSymbols.find(Target); It != ExactSymbols.end()
           && !It->second.empty())
            return Anchor{Target, It->second.front()};
        if(Kind == "jne32" || Kind == "jne8" || Kind == "jcc8")
        {
            if(gtirb::Symbol *Symbol =
                   CreateExactJumpTarget(Target, Kind == "jcc8"))
                return Anchor{Target, Symbol};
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
                    if(Candidate.NamedAddress <= Target
                       && (!Best || Candidate.NamedAddress > Best->NamedAddress))
                        Best = Candidate;
                }
            }
        };
        InspectBlocks(Module.findCodeBlocksOn(gtirb::Addr(Target)));
        InspectBlocks(Module.findDataBlocksOn(gtirb::Addr(Target)));
        return Best;
    };

    ModuleByteReader Reader(Module);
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
    auto MarkMasmBranch = [&](gtirb::ByteInterval &ByteInterval,
                              uint64_t Instruction, uint64_t InstructionSize,
                              uint64_t OperandSize, const std::string &Kind) {
        if((Kind != "jne8" && Kind != "jne32") || !MasmBranches
           || !ByteInterval.getAddress()
           || Instruction < static_cast<uint64_t>(*ByteInterval.getAddress())
           || Instruction + InstructionSize
                  > static_cast<uint64_t>(*ByteInterval.getAddress())
                        + ByteInterval.getSize())
            return;
        const uint64_t InstructionOffset =
            Instruction - static_cast<uint64_t>(*ByteInterval.getAddress());
        (*MasmBranches)[gtirb::Offset(ByteInterval.getUUID(),
                                      InstructionOffset)] = OperandSize;
        ++MarkedBranches;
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
        const uint64_t OperandSize =
            Kind == "jne8" || Kind == "jcc8" ? 1 : 4;
        bool CompleteCodeSpan = false;
        if(Kind == "jne8" || Kind == "jcc8" || Kind == "jne32")
        {
            for(const gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(InstructionAddress))
            {
                if(Block.getAddress() && Block.getSize() != 0
                   && Instruction + InstructionSize
                          <= static_cast<uint64_t>(*Block.getAddress())
                                 + Block.getSize())
                {
                    CompleteCodeSpan = true;
                    break;
                }
            }
            if(!CompleteCodeSpan)
                continue;
        }
        const bool HasExisting = Existing.count(Operand) != 0;
        if(InstructionSize < OperandSize || Operand < Instruction
           || Operand + OperandSize > Instruction + InstructionSize
           || !CompleteSpan(InstructionAddress, InstructionSize))
            continue;

        const int64_t Displacement = static_cast<int64_t>(Target)
                                   - static_cast<int64_t>(Instruction + InstructionSize);
        if((OperandSize == 1 && (Displacement < INT8_MIN || Displacement > INT8_MAX))
           || (OperandSize == 4
               && (Displacement < INT32_MIN || Displacement > INT32_MAX)))
            continue;
        const auto Encoded = Reader.read(Operand, OperandSize);
        if(!Encoded
           || (OperandSize == 1
               && static_cast<uint8_t>(*Encoded)
                      != static_cast<uint8_t>(static_cast<int8_t>(Displacement)))
           || (OperandSize == 4
               && static_cast<uint32_t>(*Encoded)
                      != static_cast<uint32_t>(static_cast<int32_t>(Displacement))))
            continue;

        auto Intervals = Module.findByteIntervalsOn(OperandAddress);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || OperandAddress + OperandSize
                  > *ByteInterval.getAddress() + ByteInterval.getSize())
            continue;
        const uint64_t Offset =
            Operand - static_cast<uint64_t>(*ByteInterval.getAddress());
        if(HasExisting)
        {
            if(Kind == "jne8" || Kind == "jne32")
            {
                MarkMasmBranch(ByteInterval, Instruction, InstructionSize,
                               OperandSize, Kind);
                continue;
            }
            bool NeedsJccDataAnchor = false;
            if(Kind == "jcc8" && OperandSize == 1)
            {
                bool HasExactCode = false;
                for(const gtirb::CodeBlock &Block :
                    Module.findCodeBlocksAt(gtirb::Addr(Target)))
                {
                    if(Block.getSize() != 0)
                    {
                        HasExactCode = true;
                        break;
                    }
                }
                NeedsJccDataAnchor =
                    !HasExactCode
                    && !Module.findDataBlocksOn(gtirb::Addr(Target)).empty();
            }
            if(!NeedsJccDataAnchor)
                continue;
            ByteInterval.removeSymbolicExpression(Offset);
            if(auto *Sizes = Module.getAuxData<
                   gtirb::schema::SymbolicExpressionSizes>())
                Sizes->erase(gtirb::Offset(ByteInterval.getUUID(), Offset));
            Existing.erase(Operand);
        }

        auto TargetAnchor = ResolveTarget(Target, Kind);
        if(!TargetAnchor)
            continue;
        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
            Offset, static_cast<int64_t>(Target - TargetAnchor->NamedAddress),
            TargetAnchor->Symbol,
            gtirb::SymAttributeSet{gtirb::SymAttribute::PCREL});
        if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] = OperandSize;
        MarkMasmBranch(ByteInterval, Instruction, InstructionSize,
                       OperandSize, Kind);
        Existing.insert(Operand);
        ++Recovered;
    }
    if(Recovered != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " analyzer-confirmed PE32+ PC-relative operands; marked "
                  << MarkedBranches << " exact-width MASM branches\n";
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

    std::map<std::pair<std::string, uint64_t>, gtirb::Symbol *> Targets;
    std::map<uint64_t, gtirb::Symbol *> AddressTargets;
    std::set<uint64_t> AnalyzerFunctionEntries;
    std::set<uint64_t> IdaProcedureEntries;
    std::set<uint64_t> IdaNoReturnProcedureEntries;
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
            Targets.emplace(std::make_pair("jump", std::stoull(Match[1].str(), nullptr, 16)),
                            &Symbol);
            AddressTargets.emplace(std::stoull(Match[1].str(), nullptr, 16), &Symbol);
        }
        else if(std::regex_match(Name, Match, FunctionPattern))
        {
            Targets.emplace(std::make_pair("call", std::stoull(Match[1].str(), nullptr, 16)),
                            &Symbol);
            AddressTargets.emplace(std::stoull(Match[1].str(), nullptr, 16), &Symbol);
        }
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

    std::map<std::pair<uint64_t, std::string>, uint64_t> Candidates;
    for(auto &Tuple : *Program.getRelation("analyzer_rel32_operand_final"))
    {
        gtirb::Addr Address, Target;
        std::string Kind;
        Tuple >> Address >> Target >> Kind;
        Candidates.emplace(
            std::make_pair(static_cast<uint64_t>(Address), std::move(Kind)),
            static_cast<uint64_t>(Target));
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
        Candidates.emplace(
            std::make_pair(InstructionAddress + 1,
                           Opcode == 0xe8 ? std::string("call") : std::string("jump")),
            static_cast<uint64_t>(DecodedTarget));
    }

    std::map<uint64_t, size_t> MissingCallTargets;
    for(const auto &[Key, TargetAddress] : Candidates)
    {
        if(Key.second == "call" && Existing.count(Key.first) == 0)
            ++MissingCallTargets[TargetAddress];
    }

    size_t Recovered = 0;
    size_t SynthesizedFunctions = 0;
    size_t SynthesizedIdaProcedures = 0;
    size_t SynthesizedJumpTargets = 0;
    for(const auto &[Key, TargetAddress] : Candidates)
    {
        const gtirb::Addr Address(Key.first);
        const gtirb::Addr Target(TargetAddress);
        const std::string &Kind = Key.second;
        if(Existing.count(static_cast<uint64_t>(Address)) != 0
           || static_cast<uint64_t>(Address) == 0)
            continue;

        const gtirb::Addr Instruction = Address - 1;
        bool CompleteMappedInstruction = false;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksOn(Instruction))
        {
            if(Block.getAddress()
               && *Block.getAddress() <= Instruction
               && Instruction + 5 <= *Block.getAddress() + Block.getSize())
            {
                CompleteMappedInstruction = true;
                break;
            }
        }
        if(!CompleteMappedInstruction)
        {
            for(gtirb::DataBlock &Block : Module.findDataBlocksOn(Instruction))
            {
                if(Block.getAddress()
                   && *Block.getAddress() <= Instruction
                   && Instruction + 5 <= *Block.getAddress() + Block.getSize())
                {
                    CompleteMappedInstruction = true;
                    break;
                }
            }
        }
        if(!CompleteMappedInstruction)
            continue;

        auto Intervals = Module.findByteIntervalsOn(Address);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress()
           || Address + 4 > *ByteInterval.getAddress() + ByteInterval.getSize())
            continue;

        auto TargetIt = Targets.find({Kind, TargetAddress});
        gtirb::Symbol *TargetSymbol = nullptr;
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
        if(!TargetSymbol)
            continue;
        const uint64_t Offset = static_cast<uint64_t>(Address - *ByteInterval.getAddress());
        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
            Offset, 0, TargetSymbol, gtirb::SymAttributeSet{});
        if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
            (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] = 4;
        Existing.insert(static_cast<uint64_t>(Address));
        ++Recovered;
    }
    if(Recovered != 0)
        std::cerr << "INFO: Recovered " << Recovered
                  << " analyzer-confirmed rel32 operands and synthesized "
                  << SynthesizedFunctions << " analyzer-confirmed function symbols from "
                  << AnalyzerFunctionEntries.size() << " entries and "
                  << SynthesizedIdaProcedures << " IDA procedure labels and "
                  << SynthesizedJumpTargets << " direct-jump labels\n";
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
    const std::regex LocalLabelPattern(R"(^\.L_([0-9a-fA-F]+)$)");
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
        if(ExistingExpressionAddresses.count(RawAddress) != 0)
        {
            continue;
        }
        const auto Target = Reader.read(RawAddress, 4);
        if(!Target)
        {
            continue;
        }
        PendingExpressions.push_back(PendingExpression{RawAddress, *Target});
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
                  [](const ResolvedLabel &Left, const ResolvedLabel &Right) {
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
    for(const PendingExpression &Pending : PendingExpressions)
    {
        if(ExistingExpressionAddresses.count(Pending.Address) != 0)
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
        ByteInterval.addSymbolicExpression<gtirb::SymAddrConst>(
            Offset, static_cast<int64_t>(TargetOffset), Label.Label,
            gtirb::SymAttributeSet{});
        if(auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
        {
            (*Sizes)[gtirb::Offset(ByteInterval.getUUID(), Offset)] = 4;
        }
        ExistingExpressionAddresses.insert(Pending.Address);
        ++Recovered;
    }
    if(Recovered != 0)
    {
        std::cerr << "INFO: Recovered " << Recovered
                  << " PE HIGHLOW symbolic expressions from local label ranges\n";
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
    auto AnalyzerIdaInlineRvaPredecessorExpressions =
        convertSortedRelation<VectorByEA<SymExprSymbolMinusSymbol>>(
            "analyzer_ida_inline_rva_predecessor_symbolic_expr", Program);
    AnalyzerImageBaseOffsets.insert(AnalyzerIdaInlineRvaPredecessorExpressions.begin(),
                                    AnalyzerIdaInlineRvaPredecessorExpressions.end());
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
    auto AnalyzerIdaInlineRvaExpressions =
        convertSortedRelation<VectorByEA<ImageBaseOffsetFallback>>(
            "analyzer_ida_inline_rva_symbolic_expression", Program);
    auto AnalyzerRttiImageBaseOffsetFallbacks =
        convertSortedRelation<VectorByEA<ImageBaseOffsetFallback>>(
            "analyzer_rtti_image_base_offset_fallback", Program);
    auto PeRuntimeFunctionExpressions =
        convertSortedRelation<VectorByEA<SymExprSymbolMinusSymbol>>(
            "pe_runtime_function_symbolic_expr", Program);
    auto AnalyzerDelayImportAbsolute = convertSortedRelation<VectorByEA<SymbolicExpr>>(
        "analyzer_delay_import_absolute_symbolic_expr", Program);
    auto AnalyzerDir64DefinedData = convertSortedRelation<VectorByEA<SymbolicExpr>>(
        "analyzer_dir64_defined_data_symbolic_expr", Program);
    AnalyzerDelayImportAbsolute.insert(AnalyzerDir64DefinedData.begin(),
                                       AnalyzerDir64DefinedData.end());
    auto PeIa32TlsExpressions = convertSortedRelation<VectorByEA<SymbolicExpr>>(
        "pe_ia32_tls_symbolic_expr", Program);

    std::vector<ddisasm::PeThrowCallSite> PeThrowCallSites;
    for(auto &Tuple : *Program.getRelation("pe_throw_call_root"))
    {
        gtirb::Addr Call, Callee, RdxDefinition, ThrowInfo;
        Tuple >> Call >> Callee >> RdxDefinition >> ThrowInfo;
        PeThrowCallSites.push_back(ddisasm::PeThrowCallSite{
            static_cast<uint64_t>(Call), static_cast<uint64_t>(Callee),
            static_cast<uint64_t>(RdxDefinition), static_cast<uint64_t>(ThrowInfo),
            ddisasm::PeThrowRdxDefinitionKind::ImageAddressLea, true, false, false});
    }

    auto DataStrings = convertSortedRelation<VectorByEA<StringDataObject>>("string", Program);
    auto SymbolSpecialTypes =
        convertSortedRelation<VectorByEA<SymbolSpecialType>>("symbol_special_encoding", Program);
    auto DataBoundary =
        convertSortedRelation<std::set<gtirb::Addr>>("data_object_boundary", Program);
    auto SymbolicExprAttributes = convertSortedRelation<VectorByEA<SymbolicExprAttribute>>(
        "symbolic_expr_attribute", Program);

    std::map<gtirb::UUID, std::string> TypesTable;

    std::map<gtirb::Offset, uint64_t> SymbolicSizes;

    const auto HasPendingSymbolicExpression = [&](gtirb::Addr Source) {
        return SymbolicExprs.find(Source) != SymbolicExprs.end()
               || SymbolMinusSymbol.find(Source) != SymbolMinusSymbol.end()
               || AnalyzerImageBaseOffsets.find(Source) != AnalyzerImageBaseOffsets.end()
               || PeRuntimeFunctionExpressions.find(Source)
                      != PeRuntimeFunctionExpressions.end()
               || AnalyzerDelayImportAbsolute.find(Source)
                      != AnalyzerDelayImportAbsolute.end()
               || PeIa32TlsExpressions.find(Source) != PeIa32TlsExpressions.end();
    };
    const ddisasm::PeEhMetadata EhMetadata = ddisasm::recoverPeEhMetadata(Module);
    bool PeEhExpressionConflict = false;
    if(EhMetadata.Accepted)
    {
        for(const ddisasm::PeEhRvaField &Field : EhMetadata.Fields)
        {
            if(Field.Kind != ddisasm::PeEhFieldKind::UnwindFuncInfo
               && HasPendingSymbolicExpression(gtirb::Addr(Field.Source)))
            {
                PeEhExpressionConflict = true;
                break;
            }
        }
    }
    ddisasm::PeEhIntegrationStats PeEhStats;
    if(PeEhExpressionConflict)
    {
        PeEhStats.Diagnostic =
            "FH4 source conflicts with a pending Datalog symbolic expression";
    }
    else
    {
        PeEhStats = ddisasm::addPeEhMetadata(
            Context, Module, EhMetadata, DataBoundary, SymbolicSizes);
    }
    if(Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::X64)
    {
        std::cerr << "PE EH4 metadata: " << EhMetadata.Diagnostic;
        if(EhMetadata.Accepted)
        {
            std::cerr << ", boundaries=" << PeEhStats.BoundariesAdded
                      << ", source symbols=" << PeEhStats.SourceSymbols
                      << ", target symbols=" << PeEhStats.TargetSymbols
                      << ", expressions=" << PeEhStats.SymbolicExpressions
                      << ", existing expressions="
                      << PeEhStats.ExistingSymbolicExpressions;
            if(!PeEhStats.Applied)
            {
                std::cerr << ", integration declined=" << PeEhStats.Diagnostic;
            }
        }
        std::cerr << std::endl;
    }

    const ddisasm::PeThrowMetadata ThrowMetadata =
        ddisasm::recoverPeThrowMetadata(Module, PeThrowCallSites);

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
    // Fully validated IDA inline RVA tables can survive interval scheduling
    // with the correct blocks but lose expressions after an earlier indirect
    // jump breaks the recursive ImageBase-register proof.  Materialize only
    // final holes here, after block selection, so this recovery cannot create
    // data boundaries or influence code/data geometry.
    std::map<uint64_t, std::vector<gtirb::Symbol *>> ExactSymbols;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        if(auto Address = Symbol.getAddress(); Address && !Symbol.getAtEnd())
            ExactSymbols[static_cast<uint64_t>(*Address)].push_back(&Symbol);
    }
    for(auto &[Address, Symbols] : ExactSymbols)
    {
        std::sort(Symbols.begin(), Symbols.end(),
                  [](const gtirb::Symbol *Left, const gtirb::Symbol *Right) {
            return Left->getName() < Right->getName();
        });
    }
    const auto ExactPositiveBlock = [&](gtirb::Addr Address) -> gtirb::Node * {
        gtirb::Node *Found = nullptr;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(Address))
        {
            if(!Block.getAddress() || *Block.getAddress() != Address || Block.getSize() == 0)
                continue;
            if(Found && Found != &Block)
                return nullptr;
            Found = &Block;
        }
        for(gtirb::DataBlock &Block : Module.findDataBlocksAt(Address))
        {
            if(!Block.getAddress() || *Block.getAddress() != Address || Block.getSize() == 0)
                continue;
            if(Found && Found != &Block)
                return nullptr;
            Found = &Block;
        }
        return Found;
    };
    const auto CoversExpression = [&](gtirb::Addr Address) {
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksOn(Address))
        {
            if(Block.getAddress() && *Block.getAddress() <= Address
               && Address + 4 <= *Block.getAddress() + Block.getSize())
                return true;
        }
        for(gtirb::DataBlock &Block : Module.findDataBlocksOn(Address))
        {
            if(Block.getAddress() && *Block.getAddress() <= Address
               && Address + 4 <= *Block.getAddress() + Block.getSize())
                return true;
        }
        return false;
    };
    const auto CoveredByCode = [&](gtirb::Addr Address) {
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksOn(Address))
        {
            if(Block.getAddress() && *Block.getAddress() <= Address
               && Address + 4 <= *Block.getAddress() + Block.getSize())
                return true;
        }
        return false;
    };
    const auto LocalName = [](const char *Prefix, uint64_t Address) {
        std::ostringstream Name;
        Name << Prefix << std::hex << Address;
        return Name.str();
    };
    gtirb::Symbol *InlineRvaImageBase = nullptr;
    if(!AnalyzerIdaInlineRvaExpressions.empty())
        InlineRvaImageBase = findFirstSymbol(Module, "__ImageBase");
    size_t RecoveredInlineRvaExpressions = 0;
    size_t RecoveredInlineRvaSymbols = 0;
    for(const ImageBaseOffsetFallback &Expression : AnalyzerIdaInlineRvaExpressions)
    {
        if(!InlineRvaImageBase || !CoversExpression(Expression.EA)
           || (CoveredByCode(Expression.EA)
               && HasPendingSymbolicExpression(Expression.EA)))
            continue;
        auto Intervals = Module.findByteIntervalsOn(Expression.EA);
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress())
            continue;
        const uint64_t Source = static_cast<uint64_t>(Expression.EA);
        const uint64_t Target = static_cast<uint64_t>(Expression.Target);
        const uint64_t BlockOffset = Source - static_cast<uint64_t>(*ByteInterval.getAddress());
        if(BlockOffset + 4 > ByteInterval.getSize()
           || !ByteInterval.findSymbolicExpressionsAtOffset(BlockOffset).empty())
            continue;
        gtirb::Node *TargetBlock = ExactPositiveBlock(Expression.Target);
        if(!TargetBlock)
            continue;

        gtirb::Symbol *TargetSymbol = nullptr;
        if(auto It = ExactSymbols.find(Target); It != ExactSymbols.end())
        {
            const std::array<std::string, 3> Preferred = {
                LocalName("$L_", Target), LocalName(".L_", Target),
                LocalName("FUN_", Target)};
            for(const std::string &Name : Preferred)
            {
                auto Symbol = std::find_if(
                    It->second.begin(), It->second.end(),
                    [&](const gtirb::Symbol *Candidate) {
                        return Candidate->getName() == Name;
                    });
                if(Symbol != It->second.end())
                {
                    TargetSymbol = *Symbol;
                    break;
                }
            }
            if(!TargetSymbol && !It->second.empty())
                TargetSymbol = It->second.front();
        }
        if(!TargetSymbol)
        {
            const std::string Name = LocalName("$L_", Target);
            TargetSymbol = Module.addSymbol(Context, Expression.Target, Name);
            ExactSymbols[Target].push_back(TargetSymbol);
            ++RecoveredInlineRvaSymbols;
        }
        gtirb::SymAttributeSet Attributes =
            buildSymbolicExpressionAttributes(Expression.EA, SymbolicExprAttributes);
        ByteInterval.addSymbolicExpression<gtirb::SymAddrAddr>(
            BlockOffset, 1, 0, TargetSymbol, InlineRvaImageBase, Attributes);
        SymbolicSizes[gtirb::Offset(ByteInterval.getUUID(), BlockOffset)] = 4;
        ++RecoveredInlineRvaExpressions;
    }
    if(RecoveredInlineRvaExpressions != 0)
    {
        std::cerr << "INFO: Recovered " << RecoveredInlineRvaExpressions
                  << " validated IDA inline RVA expressions and "
                  << RecoveredInlineRvaSymbols << " target symbols\n";
    }

    // A pTypeDescriptor RVA can name the interior of an existing writable
    // data object. Resolve these analyzer-typed, raw-validated holes through
    // the nearest preceding final symbol in the same target section.
    struct AddressedSymbol
    {
        uint64_t Address{0};
        gtirb::Symbol *Symbol{nullptr};
    };
    std::set<gtirb::UUID> TargetSections;
    for(const ImageBaseOffsetFallback &Fallback : AnalyzerRttiImageBaseOffsetFallbacks)
    {
        gtirb::Section *Owner = nullptr;
        bool Ambiguous = false;
        for(gtirb::Section &Section : Module.findSectionsOn(Fallback.Target))
        {
            if(Owner && Owner != &Section)
                Ambiguous = true;
            else
                Owner = &Section;
        }
        if(Owner && !Ambiguous)
            TargetSections.insert(Owner->getUUID());
    }
    std::map<gtirb::UUID, std::vector<AddressedSymbol>> SymbolsBySection;
    if(!TargetSections.empty())
    {
        for(gtirb::Symbol &Symbol : Module.symbols())
        {
            if(Symbol.getAtEnd() || !Symbol.getAddress())
                continue;
            for(gtirb::Section &Section : Module.findSectionsOn(*Symbol.getAddress()))
            {
                if(TargetSections.count(Section.getUUID()) != 0)
                {
                    SymbolsBySection[Section.getUUID()].push_back(
                        {static_cast<uint64_t>(*Symbol.getAddress()), &Symbol});
                }
            }
        }
        for(auto &[Section, Symbols] : SymbolsBySection)
        {
            std::sort(Symbols.begin(), Symbols.end(),
                      [](const AddressedSymbol &Left, const AddressedSymbol &Right) {
                if(Left.Address != Right.Address)
                    return Left.Address < Right.Address;
                return Left.Symbol->getName() < Right.Symbol->getName();
            });
        }
    }
    gtirb::Symbol *ImageBaseSymbol = nullptr;
    if(!AnalyzerRttiImageBaseOffsetFallbacks.empty())
        ImageBaseSymbol = findFirstSymbol(Module, "__ImageBase");
    size_t RecoveredRttiImageBaseOffsets = 0;
    for(const ImageBaseOffsetFallback &Fallback : AnalyzerRttiImageBaseOffsetFallbacks)
    {
        auto Intervals = Module.findByteIntervalsOn(Fallback.EA);
        if(Intervals.empty() || !ImageBaseSymbol)
            continue;
        gtirb::ByteInterval &ByteInterval = *Intervals.begin();
        if(!ByteInterval.getAddress())
            continue;
        const uint64_t BlockOffset =
            static_cast<uint64_t>(Fallback.EA - *ByteInterval.getAddress());
        if(!ByteInterval.findSymbolicExpressionsAtOffset(BlockOffset).empty())
            continue;

        gtirb::Section *TargetSection = nullptr;
        bool AmbiguousSection = false;
        for(gtirb::Section &Section : Module.findSectionsOn(Fallback.Target))
        {
            if(TargetSection && TargetSection != &Section)
                AmbiguousSection = true;
            else
                TargetSection = &Section;
        }
        if(!TargetSection || AmbiguousSection)
            continue;
        auto SectionSymbols = SymbolsBySection.find(TargetSection->getUUID());
        if(SectionSymbols == SymbolsBySection.end())
            continue;
        const uint64_t Target = static_cast<uint64_t>(Fallback.Target);
        auto Base = std::lower_bound(
            SectionSymbols->second.begin(), SectionSymbols->second.end(), Target,
            [](const AddressedSymbol &Candidate, uint64_t Address) {
                return Candidate.Address < Address;
            });
        if(Base == SectionSymbols->second.begin())
            continue;
        --Base;
        if(Base->Address >= Target)
            continue;

        gtirb::SymAttributeSet Attributes =
            buildSymbolicExpressionAttributes(Fallback.EA, SymbolicExprAttributes);
        ByteInterval.addSymbolicExpression<gtirb::SymAddrAddr>(
            BlockOffset, 1, static_cast<int64_t>(Target - Base->Address), Base->Symbol,
            ImageBaseSymbol, Attributes);
        SymbolicSizes[gtirb::Offset(ByteInterval.getUUID(), BlockOffset)] = 4;
        ++RecoveredRttiImageBaseOffsets;
    }
    if(RecoveredRttiImageBaseOffsets != 0)
    {
        std::cerr << "INFO: Recovered " << RecoveredRttiImageBaseOffsets
                  << " RTTI ImageBaseOffset32 expressions from preceding symbols\n";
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

    const ddisasm::PeVolatileMetadata VolatileMetadata =
        ddisasm::recoverPeVolatileMetadata(Module);
    const ddisasm::PeVolatileIntegrationStats VolatileStats =
        ddisasm::addPeVolatileMetadata(
            Context, Module, VolatileMetadata, SymbolicSizes);
    if(Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::X64)
    {
        std::cerr << "PE volatile metadata: " << VolatileMetadata.Diagnostic;
        if(VolatileMetadata.Accepted)
        {
            std::cerr << ", expressions=" << VolatileStats.SymbolicExpressions
                      << ", existing expressions="
                      << VolatileStats.ExistingSymbolicExpressions
                      << ", target symbols=" << VolatileStats.TargetSymbols;
            if(!VolatileStats.Applied)
                std::cerr << ", integration declined=" << VolatileStats.Diagnostic;
        }
        std::cerr << std::endl;
    }

    // Apply ThrowInfo only after every ordinary and analyzer expression has
    // been materialized. The integration can then validate actual existing
    // expressions semantically and fill only final holes, without publishing
    // object/field geometry.
    const ddisasm::PeThrowIntegrationStats PeThrowStats =
        ddisasm::addPeThrowMetadata(
            Context, Module, ThrowMetadata, DataBoundary, SymbolicSizes);
    if(Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::X64)
    {
        std::cerr << "PE ThrowInfo metadata: " << ThrowMetadata.Diagnostic;
        if(ThrowMetadata.Accepted)
        {
            std::cerr << ", qualified calls=" << ThrowMetadata.QualifiedCallSites
                      << ", candidate callees=" << ThrowMetadata.CandidateCallees
                      << ", candidate roots=" << ThrowMetadata.CandidateRoots
                      << ", rejected graphs=" << ThrowMetadata.RejectedGraphs
                      << ", runner-up graphs=" << ThrowMetadata.RunnerUpGraphs
                      << ", boundaries=" << PeThrowStats.BoundariesAdded
                      << ", source symbols=" << PeThrowStats.SourceSymbols
                      << ", target symbols=" << PeThrowStats.TargetSymbols
                      << ", expressions=" << PeThrowStats.SymbolicExpressions
                      << ", existing expressions="
                      << PeThrowStats.ExistingSymbolicExpressions;
            if(!PeThrowStats.Applied)
                std::cerr << ", integration declined=" << PeThrowStats.Diagnostic;
        }
        std::cerr << std::endl;
    }

    struct HardcodedRvaField
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        uint64_t Target;
        gtirb::Node *TargetBlock;
    };
    std::vector<HardcodedRvaField> HardcodedRvaFields;
    const auto IsCanonicalNopPrefix = [](const uint8_t *Bytes, uint64_t Size) {
        return (Size == 1 && Bytes[0] == 0x90)
            || (Size == 2 && Bytes[0] == 0x66 && Bytes[1] == 0x90)
            || (Size == 3 && Bytes[0] == 0x0f && Bytes[1] == 0x1f
                && Bytes[2] == 0x00)
            || (Size == 4 && Bytes[0] == 0x0f && Bytes[1] == 0x1f
                && Bytes[2] == 0x40 && Bytes[3] == 0x00);
    };
    if(Module.getFileFormat() == gtirb::FileFormat::PE
       && Module.getISA() == gtirb::ISA::X64 && InlineRvaImageBase)
    {
        const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
        for(gtirb::Section &Section : Module.sections())
        {
            if(!Section.isFlagSet(gtirb::SectionFlag::Executable))
                continue;
            for(gtirb::ByteInterval &Interval : Section.byte_intervals())
            {
                if(!Interval.getAddress())
                    continue;
                const uint8_t *Bytes = Interval.rawBytes<const uint8_t>();
                for(gtirb::DataBlock &Block : Interval.data_blocks())
                {
                    if(Block.getSize() < 5 || Block.getSize() > 64
                       || TypesTable.count(Block.getUUID()) != 0
                       || Block.getOffset() + Block.getSize()
                              > Interval.getInitializedSize())
                        continue;
                    const uint64_t PrefixSize =
                        Block.getSize() % 4 == 0 ? 4 : Block.getSize() % 4;
                    if(!IsCanonicalNopPrefix(Bytes + Block.getOffset(), PrefixSize))
                        continue;
                    std::vector<HardcodedRvaField> BlockFields;
                    bool Valid = true;
                    for(uint64_t Offset = PrefixSize; Offset < Block.getSize(); Offset += 4)
                    {
                        const uint64_t FieldOffset = Block.getOffset() + Offset;
                        if(!Interval.findSymbolicExpressionsAtOffset(FieldOffset).empty())
                        {
                            Valid = false;
                            break;
                        }
                        const uint8_t *Field = Bytes + FieldOffset;
                        const uint64_t Rva = uint64_t{Field[0]}
                                           | uint64_t{Field[1]} << 8
                                           | uint64_t{Field[2]} << 16
                                           | uint64_t{Field[3]} << 24;
                        if(Rva == 0 || ImageBase > std::numeric_limits<uint64_t>::max() - Rva)
                        {
                            Valid = false;
                            break;
                        }
                        const uint64_t Target = ImageBase + Rva;
                        gtirb::Node *TargetBlock = ExactPositiveBlock(gtirb::Addr(Target));
                        if(!TargetBlock)
                        {
                            Valid = false;
                            break;
                        }
                        BlockFields.push_back(
                            {&Interval, FieldOffset, Target, TargetBlock});
                    }
                    if(Valid && !BlockFields.empty())
                    {
                        HardcodedRvaFields.insert(
                            HardcodedRvaFields.end(), BlockFields.begin(), BlockFields.end());
                    }
                }
            }
        }
    }
    size_t HardcodedRvaTargetSymbols = 0;
    for(const HardcodedRvaField &Field : HardcodedRvaFields)
    {
        gtirb::Symbol *TargetSymbol = nullptr;
        if(auto It = ExactSymbols.find(Field.Target); It != ExactSymbols.end())
        {
            const std::array<std::string, 3> Preferred = {
                LocalName("$L_", Field.Target), LocalName(".L_", Field.Target),
                LocalName("FUN_", Field.Target)};
            for(const std::string &Name : Preferred)
            {
                auto Symbol = std::find_if(
                    It->second.begin(), It->second.end(),
                    [&](const gtirb::Symbol *Candidate) {
                        return Candidate->getName() == Name;
                    });
                if(Symbol != It->second.end())
                {
                    TargetSymbol = *Symbol;
                    break;
                }
            }
            if(!TargetSymbol && !It->second.empty())
                TargetSymbol = It->second.front();
        }
        if(!TargetSymbol)
        {
            const std::string Name = LocalName("$L_", Field.Target);
            TargetSymbol = Module.addSymbol(Context, gtirb::Addr(Field.Target), Name);
            ExactSymbols[Field.Target].push_back(TargetSymbol);
            ++HardcodedRvaTargetSymbols;
        }
        Field.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
            Field.Offset, 1, 0, TargetSymbol, InlineRvaImageBase,
            gtirb::SymAttributeSet{});
        SymbolicSizes[gtirb::Offset(Field.Interval->getUUID(), Field.Offset)] = 4;
    }
    if(!HardcodedRvaFields.empty())
    {
        std::cerr << "INFO: Recovered " << HardcodedRvaFields.size()
                  << " hardcoded RVA fields after canonical NOP prefixes and "
                  << HardcodedRvaTargetSymbols << " target symbols\n";
    }

    buildBSS(Context, Module, Program);

    struct TrailingRvaSplit
    {
        gtirb::ByteInterval *Interval;
        gtirb::DataBlock *Block;
        uint64_t PrefixSize;
        uint64_t FieldCount;
    };
    std::vector<TrailingRvaSplit> TrailingRvaSplits;
    size_t TrailingRvaSourceSymbols = 0;
    for(gtirb::Section &Section : Module.sections())
    {
        if(!Section.isFlagSet(gtirb::SectionFlag::Executable))
            continue;
        for(gtirb::ByteInterval &Interval : Section.byte_intervals())
        {
            for(gtirb::DataBlock &Block : Interval.data_blocks())
            {
                if(Block.getSize() < 5 || Block.getSize() > 64
                   || TypesTable.count(Block.getUUID()) != 0)
                    continue;
                const uint64_t PrefixSize =
                    Block.getSize() % 4 == 0 ? 4 : Block.getSize() % 4;
                const uint64_t FieldCount = (Block.getSize() - PrefixSize) / 4;
                bool HasOtherExpression = false;
                for(uint64_t Offset = 0; Offset < Block.getSize(); ++Offset)
                {
                    const uint64_t BlockOffset = Block.getOffset() + Offset;
                    const bool IsField = Offset >= PrefixSize
                                      && (Offset - PrefixSize) % 4 == 0;
                    auto Expressions =
                        Interval.findSymbolicExpressionsAtOffset(BlockOffset);
                    if(!IsField)
                    {
                        if(!Expressions.empty())
                        {
                            HasOtherExpression = true;
                            break;
                        }
                        continue;
                    }
                    const gtirb::Offset Key(Interval.getUUID(), BlockOffset);
                    auto SizeIt = SymbolicSizes.find(Key);
                    if(SizeIt == SymbolicSizes.end() || SizeIt->second != 4
                       || std::distance(Expressions.begin(), Expressions.end()) != 1
                       || !std::get_if<gtirb::SymAddrAddr>(
                           &Expressions.begin()->getSymbolicExpression()))
                    {
                        HasOtherExpression = true;
                        break;
                    }
                }
                if(!HasOtherExpression)
                    TrailingRvaSplits.push_back(
                        {&Interval, &Block, PrefixSize, FieldCount});
            }
        }
    }
    for(const TrailingRvaSplit &Split : TrailingRvaSplits)
    {
        const uint64_t Offset = Split.Block->getOffset();
        Split.Interval->removeBlock(Split.Block);
        Split.Interval->addBlock<gtirb::DataBlock>(Context, Offset, Split.PrefixSize);
        for(uint64_t Index = 0; Index < Split.FieldCount; ++Index)
        {
            const uint64_t FieldOffset =
                Offset + Split.PrefixSize + Index * 4;
            Split.Interval->addBlock<gtirb::DataBlock>(
                Context, FieldOffset, 4);
            if(Split.Interval->getAddress())
            {
                const uint64_t Address =
                    static_cast<uint64_t>(*Split.Interval->getAddress()) + FieldOffset;
                const std::string Name = LocalName("$L_", Address);
                bool Exists = false;
                if(auto It = ExactSymbols.find(Address); It != ExactSymbols.end())
                {
                    Exists = std::any_of(
                        It->second.begin(), It->second.end(),
                        [&](const gtirb::Symbol *Symbol) {
                            return Symbol->getName() == Name;
                        });
                }
                if(!Exists)
                {
                    gtirb::Symbol *Symbol =
                        Module.addSymbol(Context, gtirb::Addr(Address), Name);
                    ExactSymbols[Address].push_back(Symbol);
                    ++TrailingRvaSourceSymbols;
                }
            }
        }
    }
    if(!TrailingRvaSplits.empty())
    {
        std::cerr << "INFO: Split " << TrailingRvaSplits.size()
                  << " executable data blocks at trailing RVA fields ("
                  << std::accumulate(
                         TrailingRvaSplits.begin(), TrailingRvaSplits.end(), uint64_t{0},
                         [](uint64_t Sum, const TrailingRvaSplit &Split) {
                             return Sum + Split.FieldCount;
                         })
                  << " fields, " << TrailingRvaSourceSymbols << " source symbols)\n";
    }

    Module.addAuxData<gtirb::schema::Encodings>(std::move(TypesTable));
    Module.addAuxData<gtirb::schema::SymbolicExpressionSizes>(std::move(SymbolicSizes));
}

// Final block recovery can expose a real code boundary after an executable
// inline RVA table even when an earlier false-positive CodeBlock starts inside
// the table.  Recover the table only after all analyzer-guided CodeBlocks have
// been materialized.  A candidate must contain a consecutive run of existing,
// byte-exact ImageBaseOffset32 expressions and end on a final CodeBlock start.
// The expressions prove the table contents; this pass changes only block
// geometry and source labels needed by the MASM printer.
void recoverPartiallyCoveredRvaTables(gtirb::Context &Context,
                                      gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;

    auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    gtirb::Symbol *ImageBaseSymbol = findFirstSymbol(Module, "__ImageBase");
    if(!Sizes || !ImageBaseSymbol)
        return;

    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
    const auto IsCanonicalNopPrefix = [](const uint8_t *Bytes, uint64_t Size) {
        return (Size == 1 && Bytes[0] == 0x90)
            || (Size == 2 && Bytes[0] == 0x66 && Bytes[1] == 0x90)
            || (Size == 3 && Bytes[0] == 0x0f && Bytes[1] == 0x1f
                && Bytes[2] == 0x00)
            || (Size == 4 && Bytes[0] == 0x0f && Bytes[1] == 0x1f
                && Bytes[2] == 0x40 && Bytes[3] == 0x00);
    };
    std::map<uint64_t, gtirb::Node *> ExactPositiveBlocks;
    const auto IndexBlock = [&](auto &Block) {
        if(!Block.getAddress() || Block.getSize() == 0)
            return;
        const uint64_t Address = static_cast<uint64_t>(*Block.getAddress());
        auto [It, Inserted] = ExactPositiveBlocks.emplace(Address, &Block);
        if(!Inserted && It->second != &Block)
            It->second = nullptr;
    };
    for(gtirb::CodeBlock &Block : Module.code_blocks())
        IndexBlock(Block);
    for(gtirb::DataBlock &Block : Module.data_blocks())
        IndexBlock(Block);
    const auto ExactPositiveBlock = [&](gtirb::Addr Address) -> gtirb::Node * {
        auto It = ExactPositiveBlocks.find(static_cast<uint64_t>(Address));
        return It == ExactPositiveBlocks.end() ? nullptr : It->second;
    };

    struct Plan
    {
        struct Field
        {
            uint64_t Offset;
            uint64_t Target;
            bool ExistingCorrect;
        };
        gtirb::ByteInterval *Interval;
        uint64_t PrefixBegin;
        uint64_t PrefixSize;
        uint64_t TableEnd;
        std::vector<Field> Fields;
        std::vector<gtirb::DataBlock *> OldDataBlocks;
        std::vector<gtirb::CodeBlock *> OldCodeBlocks;
        gtirb::CodeBlock *TailCodeBlock;
        uint64_t TailCodeEnd;
        gtirb::DecodeMode TailDecodeMode;
    };
    std::vector<Plan> Plans;

    for(gtirb::Section &Section : Module.sections())
    {
        if(!Section.isFlagSet(gtirb::SectionFlag::Executable))
            continue;
        for(gtirb::ByteInterval &Interval : Section.byte_intervals())
        {
            if(!Interval.getAddress())
                continue;
            const uint8_t *Bytes = Interval.rawBytes<const uint8_t>();
            std::vector<uint64_t> CodeStarts;
            for(const gtirb::CodeBlock &Code : Interval.code_blocks())
            {
                if(Code.getSize() != 0)
                    CodeStarts.push_back(Code.getOffset());
            }
            std::sort(CodeStarts.begin(), CodeStarts.end());

            for(gtirb::DataBlock &Block : Interval.data_blocks())
            {
                if(Block.getSize() < 1 || Block.getSize() > 7
                   || Block.getOffset() + Block.getSize()
                          > Interval.getInitializedSize())
                    continue;
                for(uint64_t PrefixSize = 1; PrefixSize <= 4; ++PrefixSize)
                {
                    if(Block.getSize() < PrefixSize
                       || Block.getSize() >= PrefixSize + 4
                       || !IsCanonicalNopPrefix(Bytes + Block.getOffset(), PrefixSize))
                        continue;

                    const uint64_t TableBegin = Block.getOffset() + PrefixSize;
                    const uint64_t ScanEnd = std::min<uint64_t>(
                        Interval.getInitializedSize(), TableBegin + 64);
                    std::vector<Plan::Field> Fields;
                    uint64_t TableEnd = 0;
                    bool Valid = true;
                    for(uint64_t Offset = TableBegin;
                        Offset + 4 <= ScanEnd; Offset += 4)
                    {
                        const uint8_t *Field = Bytes + Offset;
                        const uint64_t Rva = uint64_t{Field[0]}
                                           | uint64_t{Field[1]} << 8
                                           | uint64_t{Field[2]} << 16
                                           | uint64_t{Field[3]} << 24;
                        if(Rva == 0
                           || ImageBase > std::numeric_limits<uint64_t>::max() - Rva)
                            break;
                        const uint64_t Target = ImageBase + Rva;
                        if(!ExactPositiveBlock(gtirb::Addr(Target)))
                            break;

                        bool ExistingCorrect = false;
                        auto Expressions =
                            Interval.findSymbolicExpressionsAtOffset(Offset);
                        if(std::distance(Expressions.begin(), Expressions.end()) == 1)
                        {
                            const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                                &Expressions.begin()->getSymbolicExpression());
                            const auto TargetAddress =
                                Value && Value->Sym1
                                    ? Value->Sym1->getAddress()
                                    : std::optional<gtirb::Addr>{};
                            const auto SizeIt = Sizes->find(
                                gtirb::Offset(Interval.getUUID(), Offset));
                            ExistingCorrect =
                                Value && Value->Scale == 1
                                && Value->Attributes.empty()
                                && Value->Sym2 == ImageBaseSymbol && TargetAddress
                                && SizeIt != Sizes->end() && SizeIt->second == 4
                                && static_cast<int64_t>(
                                       static_cast<uint64_t>(*TargetAddress))
                                       + Value->Offset
                                       == static_cast<int64_t>(Target);
                        }
                        Fields.push_back({Offset, Target, ExistingCorrect});
                        const uint64_t CandidateEnd = Offset + 4;
                        if(Fields.size() >= 2
                           && std::binary_search(CodeStarts.begin(),
                                                 CodeStarts.end(), CandidateEnd))
                            TableEnd = CandidateEnd;
                    }
                    if(!Valid || TableEnd == 0)
                    {
                        const uint64_t CandidateEnd =
                            TableBegin + Fields.size() * 4;
                        gtirb::CodeBlock *Tail = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                            ExactPositiveBlock(
                                *Interval.getAddress() + CandidateEnd - 1));
                        if(Tail && (Tail->getByteInterval() != &Interval
                                    || Tail->getOffset() + Tail->getSize()
                                           <= CandidateEnd))
                            Tail = nullptr;
                        if(!Valid || Fields.size() < 2 || !Tail)
                            continue;
                        TableEnd = CandidateEnd;
                    }
                    Fields.resize((TableEnd - TableBegin) / 4);
                    const size_t ExistingCorrect = std::count_if(
                        Fields.begin(), Fields.end(), [](const Plan::Field &Field) {
                            return Field.ExistingCorrect;
                        });
                    if(ExistingCorrect < 2)
                        continue;

                    std::set<gtirb::DataBlock *> OldDataBlockSet;
                    const uint64_t IntervalAddress =
                        static_cast<uint64_t>(*Interval.getAddress());
                    for(uint64_t Offset = Block.getOffset(); Offset < TableEnd; ++Offset)
                    {
                        for(gtirb::DataBlock &Old :
                            Module.findDataBlocksOn(
                                gtirb::Addr(IntervalAddress + Offset)))
                        {
                            if(Old.getByteInterval() == &Interval && Old.getSize() != 0)
                                OldDataBlockSet.insert(&Old);
                        }
                    }
                    std::vector<gtirb::DataBlock *> OldDataBlocks(
                        OldDataBlockSet.begin(), OldDataBlockSet.end());
                    bool ContainsCandidate = false;
                    for(gtirb::DataBlock *Old : OldDataBlocks)
                    {
                        const uint64_t Begin = Old->getOffset();
                        const uint64_t End = Begin + Old->getSize();
                        if(Begin >= TableEnd || End <= Block.getOffset())
                            continue;
                        if(Begin < Block.getOffset() || End > TableEnd)
                        {
                            Valid = false;
                            break;
                        }
                        ContainsCandidate |= Old == &Block;
                    }
                    if(!Valid || !ContainsCandidate || OldDataBlocks.empty())
                        continue;

                    std::set<gtirb::CodeBlock *> OldCodeBlockSet;
                    for(uint64_t Offset = TableBegin; Offset < TableEnd; ++Offset)
                    {
                        for(gtirb::CodeBlock &Old :
                            Module.findCodeBlocksOn(
                                gtirb::Addr(IntervalAddress + Offset)))
                        {
                            if(Old.getByteInterval() == &Interval && Old.getSize() != 0)
                                OldCodeBlockSet.insert(&Old);
                        }
                    }
                    std::vector<gtirb::CodeBlock *> OldCodeBlocks(
                        OldCodeBlockSet.begin(), OldCodeBlockSet.end());
                    gtirb::CodeBlock *TailCodeBlock = nullptr;
                    uint64_t TailCodeEnd = 0;
                    gtirb::DecodeMode TailDecodeMode = gtirb::DecodeMode::Default;
                    for(gtirb::CodeBlock *Old : OldCodeBlocks)
                    {
                        const uint64_t Begin = Old->getOffset();
                        const uint64_t End = Begin + Old->getSize();
                        if(Begin >= TableEnd || End <= TableBegin)
                            continue;
                        if(Begin < TableBegin || End > TableEnd)
                        {
                            if(Begin == TableEnd - 1 && End > TableEnd
                               && !TailCodeBlock)
                            {
                                TailCodeBlock = Old;
                                TailCodeEnd = End;
                                TailDecodeMode = Old->getDecodeMode();
                            }
                            else
                            {
                                Valid = false;
                                break;
                            }
                        }
                    }
                    if(!Valid || OldCodeBlocks.empty())
                        continue;

                    for(const Plan &Existing : Plans)
                    {
                        if(Existing.Interval == &Interval
                           && Block.getOffset() < Existing.TableEnd
                           && Existing.PrefixBegin < TableEnd)
                        {
                            Valid = false;
                            break;
                        }
                    }
                    if(!Valid)
                        continue;
                    Plans.push_back({&Interval, Block.getOffset(), PrefixSize,
                                     TableEnd, std::move(Fields),
                                     std::move(OldDataBlocks),
                                     std::move(OldCodeBlocks), TailCodeBlock,
                                     TailCodeEnd, TailDecodeMode});
                    break;
                }
            }
        }
    }

    size_t FieldCount = 0;
    size_t RemovedDataBlocks = 0;
    size_t RemovedCodeBlocks = 0;
    size_t AddedSymbols = 0;
    size_t ReplacedExpressions = 0;
    std::map<uint64_t, std::vector<gtirb::Symbol *>> ExactSymbols;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        if(auto Address = Symbol.getAddress(); Address && !Symbol.getAtEnd())
            ExactSymbols[static_cast<uint64_t>(*Address)].push_back(&Symbol);
    }
    for(const Plan &Item : Plans)
    {
        for(gtirb::CodeBlock *Block : Item.OldCodeBlocks)
        {
            Item.Interval->removeBlock(Block);
            ++RemovedCodeBlocks;
        }
        for(gtirb::DataBlock *Block : Item.OldDataBlocks)
        {
            Item.Interval->removeBlock(Block);
            ++RemovedDataBlocks;
        }
        Item.Interval->addBlock<gtirb::DataBlock>(
            Context, Item.PrefixBegin, Item.PrefixSize);
        if(Item.TailCodeBlock)
        {
            Item.Interval->addBlock<gtirb::CodeBlock>(
                Context, Item.TableEnd, Item.TailCodeEnd - Item.TableEnd,
                Item.TailDecodeMode);
        }

        auto AddSourceSymbol = [&](uint64_t Offset) {
            const uint64_t Address =
                static_cast<uint64_t>(*Item.Interval->getAddress()) + Offset;
            std::ostringstream NameStream;
            NameStream << "$L_" << std::hex << Address;
            const std::string Name = NameStream.str();
            if(!findSymbol(Module, gtirb::Addr(Address), Name))
            {
                Module.addSymbol(Context, gtirb::Addr(Address), Name);
                ++AddedSymbols;
            }
        };
        for(const Plan::Field &Field : Item.Fields)
        {
            std::set<uint64_t> RemoveExpressionOffsets;
            for(auto Expression : Item.Interval->findSymbolicExpressionsAtOffset(
                    Field.Offset, Field.Offset + 4))
                RemoveExpressionOffsets.insert(Expression.getOffset());
            for(uint64_t Offset : RemoveExpressionOffsets)
            {
                Item.Interval->removeSymbolicExpression(Offset);
                Sizes->erase(gtirb::Offset(Item.Interval->getUUID(), Offset));
            }

            gtirb::Symbol *TargetSymbol = nullptr;
            if(auto It = ExactSymbols.find(Field.Target); It != ExactSymbols.end())
            {
                const std::array<std::string, 3> Preferred = {
                    [&] {
                        std::ostringstream Name;
                        Name << "$L_" << std::hex << Field.Target;
                        return Name.str();
                    }(),
                    [&] {
                        std::ostringstream Name;
                        Name << ".L_" << std::hex << Field.Target;
                        return Name.str();
                    }(),
                    [&] {
                        std::ostringstream Name;
                        Name << "FUN_" << std::hex << Field.Target;
                        return Name.str();
                    }()};
                for(const std::string &Name : Preferred)
                {
                    auto Found = std::find_if(
                        It->second.begin(), It->second.end(),
                        [&](const gtirb::Symbol *Symbol) {
                            return Symbol->getName() == Name;
                        });
                    if(Found != It->second.end())
                    {
                        TargetSymbol = *Found;
                        break;
                    }
                }
                if(!TargetSymbol && !It->second.empty())
                    TargetSymbol = It->second.front();
            }
            if(!TargetSymbol)
            {
                std::ostringstream Name;
                Name << "$L_" << std::hex << Field.Target;
                TargetSymbol = Module.addSymbol(
                    Context, gtirb::Addr(Field.Target), Name.str());
                ExactSymbols[Field.Target].push_back(TargetSymbol);
                ++AddedSymbols;
            }
            Item.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
                Field.Offset, 1, 0, TargetSymbol, ImageBaseSymbol,
                gtirb::SymAttributeSet{});
            (*Sizes)[gtirb::Offset(Item.Interval->getUUID(), Field.Offset)] = 4;
            Item.Interval->addBlock<gtirb::DataBlock>(Context, Field.Offset, 4);
            AddSourceSymbol(Field.Offset);
            ++FieldCount;
            ++ReplacedExpressions;
        }
        const uint64_t EndAddress =
            static_cast<uint64_t>(*Item.Interval->getAddress()) + Item.TableEnd;
        bool HasExactEndSymbol = false;
        for(const gtirb::Symbol &Symbol : Module.findSymbols(gtirb::Addr(EndAddress)))
        {
            if(Symbol.getAddress() && !Symbol.getAtEnd()
               && static_cast<uint64_t>(*Symbol.getAddress()) == EndAddress)
            {
                HasExactEndSymbol = true;
                break;
            }
        }
        if(!HasExactEndSymbol)
            AddSourceSymbol(Item.TableEnd);
    }
    if(!Plans.empty())
    {
        std::cerr << "INFO: Recovered " << Plans.size()
                  << " partially covered NOP-prefixed RVA tables ("
                  << FieldCount << " fields, " << RemovedDataBlocks
                  << " old data blocks, " << RemovedCodeBlocks
                  << " old code blocks, " << AddedSymbols
                  << " symbols, " << ReplacedExpressions
                  << " expressions)\n";
    }
}

// The IDA/Ghidra inline-switch grammar proves both the RVA address table and
// its optional byte index table from native loads and raw table contents.
// Interval selection can still leave those exact spans as executable code,
// making MASM reject IMAGEREL memory expressions whose base is code-typed.
// Retype only validated spans which actually overlap final CodeBlocks.  Merge
// the natural 0-3 byte alignment gap between paired tables, then apply each
// plan atomically while preserving every outside block fragment.
void recoverValidatedInlineRvaTableData(gtirb::Context &Context,
                                        gtirb::Module &Module,
                                        souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;

    struct RawSpan
    {
        uint64_t Begin;
        uint64_t End;
    };
    std::vector<RawSpan> RawSpans;
    std::set<uint64_t> AddressTableStarts;
    std::map<uint64_t, uint64_t> ReferenceCounts;
    std::set<uint64_t> AmbiguousReferences;
    for(auto &Tuple : *Program.getRelation("analyzer_ida_inline_rva_jump_table"))
    {
        gtirb::Addr Jump, TableStart, Reference;
        uint64_t Count;
        Tuple >> Jump >> TableStart >> Count >> Reference;
        const uint64_t Begin = static_cast<uint64_t>(TableStart);
        const uint64_t Ref = static_cast<uint64_t>(Reference);
        if(Count == 0 || Count > 4096
           || Begin > std::numeric_limits<uint64_t>::max() - Count * 4)
            continue;
        RawSpans.push_back({Begin, Begin + Count * 4});
        AddressTableStarts.insert(Begin);
        auto [It, Inserted] = ReferenceCounts.emplace(Ref, Count);
        if(!Inserted && It->second != Count)
            AmbiguousReferences.insert(Ref);
    }
    for(uint64_t Reference : AmbiguousReferences)
        ReferenceCounts.erase(Reference);

    for(auto &Tuple : *Program.getRelation("analyzer_ida_inline_rva_jump_table_operand"))
    {
        gtirb::Addr Operand, Reference, Destination;
        Tuple >> Operand >> Reference >> Destination;
        const uint64_t Begin = static_cast<uint64_t>(Destination);
        if(AddressTableStarts.count(Begin) != 0)
            continue;
        auto CountIt = ReferenceCounts.find(static_cast<uint64_t>(Reference));
        if(CountIt == ReferenceCounts.end() || CountIt->second == 0
           || Begin > std::numeric_limits<uint64_t>::max() - CountIt->second)
            continue;
        RawSpans.push_back({Begin, Begin + CountIt->second});
    }
    for(auto &Tuple : *Program.getRelation("analyzer_ida_inline_rva_jump_table_predecessor"))
    {
        gtirb::Addr Jump, TableStart, Reference, Entry, Destination;
        Tuple >> Jump >> TableStart >> Reference >> Entry >> Destination;
        const uint64_t Begin = static_cast<uint64_t>(Entry);
        if(Begin <= std::numeric_limits<uint64_t>::max() - 4)
            RawSpans.push_back({Begin, Begin + 4});
    }
    if(RawSpans.empty())
        return;

    struct Candidate
    {
        gtirb::ByteInterval *Interval;
        uint64_t Begin;
        uint64_t End;
    };
    std::vector<Candidate> Candidates;
    for(const RawSpan &Span : RawSpans)
    {
        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(Span.Begin));
        gtirb::ByteInterval *Interval = nullptr;
        for(gtirb::ByteInterval &Item : Intervals)
        {
            if(!Item.getAddress()
               || Span.End > static_cast<uint64_t>(*Item.getAddress()) + Item.getSize())
                continue;
            if(Interval && Interval != &Item)
            {
                Interval = nullptr;
                break;
            }
            Interval = &Item;
        }
        if(Interval)
            Candidates.push_back({Interval, Span.Begin, Span.End});
    }
    std::sort(Candidates.begin(), Candidates.end(), [](const Candidate &Left,
                                                       const Candidate &Right) {
        return std::tie(Left.Interval, Left.Begin, Left.End)
             < std::tie(Right.Interval, Right.Begin, Right.End);
    });
    std::vector<Candidate> Merged;
    for(const Candidate &Item : Candidates)
    {
        if(!Merged.empty() && Merged.back().Interval == Item.Interval
           && Item.Begin <= Merged.back().End + 3)
            Merged.back().End = std::max(Merged.back().End, Item.End);
        else
            Merged.push_back(Item);
    }

    struct BlockSpan
    {
        uint64_t Begin;
        uint64_t End;
        gtirb::Node *Node;
    };
    std::map<gtirb::ByteInterval *, std::vector<BlockSpan>> CodeIndex;
    std::map<gtirb::ByteInterval *, std::vector<BlockSpan>> DataIndex;
    for(gtirb::CodeBlock &Block : Module.code_blocks())
        if(Block.getAddress() && Block.getByteInterval() && Block.getSize() != 0)
            CodeIndex[Block.getByteInterval()].push_back(
                {static_cast<uint64_t>(*Block.getAddress()),
                 static_cast<uint64_t>(*Block.getAddress()) + Block.getSize(), &Block});
    for(gtirb::DataBlock &Block : Module.data_blocks())
        if(Block.getAddress() && Block.getByteInterval() && Block.getSize() != 0)
            DataIndex[Block.getByteInterval()].push_back(
                {static_cast<uint64_t>(*Block.getAddress()),
                 static_cast<uint64_t>(*Block.getAddress()) + Block.getSize(), &Block});
    const auto SortIndex = [](auto &Index) {
        for(auto &[Interval, Blocks] : Index)
            std::sort(Blocks.begin(), Blocks.end(), [](const BlockSpan &Left,
                                                       const BlockSpan &Right) {
                return std::tie(Left.Begin, Left.End)
                     < std::tie(Right.Begin, Right.End);
            });
    };
    SortIndex(CodeIndex);
    SortIndex(DataIndex);

    struct Plan
    {
        Candidate Span;
        std::vector<gtirb::CodeBlock *> Code;
        std::vector<gtirb::DataBlock *> Data;
    };
    std::vector<Plan> Plans;
    std::set<gtirb::Node *> ClaimedBlocks;
    const auto FindOverlaps = [](const std::vector<BlockSpan> &Index,
                                 uint64_t Begin, uint64_t End) {
        std::vector<gtirb::Node *> Result;
        auto It = std::lower_bound(Index.begin(), Index.end(), Begin,
                                   [](const BlockSpan &Block, uint64_t Address) {
                                       return Block.Begin < Address;
                                   });
        if(It != Index.begin())
        {
            auto Previous = std::prev(It);
            if(Previous->End > Begin)
                Result.push_back(Previous->Node);
        }
        for(; It != Index.end() && It->Begin < End; ++It)
            if(It->End > Begin)
                Result.push_back(It->Node);
        std::sort(Result.begin(), Result.end());
        Result.erase(std::unique(Result.begin(), Result.end()), Result.end());
        return Result;
    };
    for(const Candidate &Span : Merged)
    {
        auto CodeNodes = FindOverlaps(CodeIndex[Span.Interval], Span.Begin, Span.End);
        if(CodeNodes.empty())
            continue;
        auto DataNodes = FindOverlaps(DataIndex[Span.Interval], Span.Begin, Span.End);
        bool Conflict = false;
        for(gtirb::Node *Node : CodeNodes)
            Conflict |= ClaimedBlocks.count(Node) != 0;
        for(gtirb::Node *Node : DataNodes)
            Conflict |= ClaimedBlocks.count(Node) != 0;
        if(Conflict)
            continue;

        Plan Item{Span, {}, {}};
        for(gtirb::Node *Node : CodeNodes)
        {
            auto *Block = gtirb::dyn_cast<gtirb::CodeBlock>(Node);
            if(Block)
            {
                Item.Code.push_back(Block);
                ClaimedBlocks.insert(Block);
            }
        }
        for(gtirb::Node *Node : DataNodes)
        {
            auto *Block = gtirb::dyn_cast<gtirb::DataBlock>(Node);
            if(Block)
            {
                Item.Data.push_back(Block);
                ClaimedBlocks.insert(Block);
            }
        }
        Plans.push_back(std::move(Item));
    }

    auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
    auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
    size_t RemovedCode = 0;
    size_t RemovedData = 0;
    for(const Plan &Item : Plans)
    {
        struct Fragment
        {
            uint64_t Begin;
            uint64_t End;
            bool Code;
            gtirb::DecodeMode DecodeMode;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<Fragment> Fragments;
        std::optional<uint64_t> TableAlignment;
        const auto SaveFragments = [&](auto *Block, bool IsCode) {
            const uint64_t Begin = static_cast<uint64_t>(*Block->getAddress());
            const uint64_t End = Begin + Block->getSize();
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
            gtirb::DecodeMode DecodeMode = gtirb::DecodeMode::Default;
            if constexpr(std::is_same_v<std::decay_t<decltype(*Block)>, gtirb::DataBlock>)
                if(Encodings)
                    if(auto It = Encodings->find(Block->getUUID()); It != Encodings->end())
                        Encoding = It->second;
            if constexpr(std::is_same_v<std::decay_t<decltype(*Block)>, gtirb::CodeBlock>)
                DecodeMode = Block->getDecodeMode();
            if(Alignments)
                if(auto It = Alignments->find(Block->getUUID()); It != Alignments->end())
                    Alignment = It->second;
            if(Begin < Item.Span.Begin)
                Fragments.push_back({Begin, Item.Span.Begin, IsCode,
                                     DecodeMode,
                                     Encoding, Alignment});
            else if(Begin == Item.Span.Begin && Alignment)
                TableAlignment = Alignment;
            if(Item.Span.End < End)
                Fragments.push_back({Item.Span.End, End, IsCode,
                                     DecodeMode,
                                     Encoding, std::nullopt});
            if(Encodings)
                Encodings->erase(Block->getUUID());
            if(Alignments)
                Alignments->erase(Block->getUUID());
        };

        for(gtirb::CodeBlock *Block : Item.Code)
        {
            SaveFragments(Block, true);
            Item.Span.Interval->removeBlock(Block);
            ++RemovedCode;
        }
        for(gtirb::DataBlock *Block : Item.Data)
        {
            SaveFragments(Block, false);
            Item.Span.Interval->removeBlock(Block);
            ++RemovedData;
        }

        const uint64_t IntervalBase =
            static_cast<uint64_t>(*Item.Span.Interval->getAddress());
        auto *Table = Item.Span.Interval->addBlock<gtirb::DataBlock>(
            Context, Item.Span.Begin - IntervalBase,
            Item.Span.End - Item.Span.Begin);
        if(TableAlignment && Alignments)
            (*Alignments)[Table->getUUID()] = *TableAlignment;
        for(const Fragment &Fragment : Fragments)
        {
            if(Fragment.Begin == Fragment.End)
                continue;
            if(Fragment.Code)
                Item.Span.Interval->addBlock<gtirb::CodeBlock>(
                    Context, Fragment.Begin - IntervalBase,
                    Fragment.End - Fragment.Begin, Fragment.DecodeMode);
            else
            {
                auto *Data = Item.Span.Interval->addBlock<gtirb::DataBlock>(
                    Context, Fragment.Begin - IntervalBase,
                    Fragment.End - Fragment.Begin);
                if(Fragment.Encoding && Encodings)
                    (*Encodings)[Data->getUUID()] = *Fragment.Encoding;
                if(Fragment.Alignment && Alignments)
                    (*Alignments)[Data->getUUID()] = *Fragment.Alignment;
            }
        }
    }
    if(!Plans.empty())
        std::cerr << "INFO: Retyped " << Plans.size()
                  << " validated inline RVA/index table spans as data; removed "
                  << RemovedCode << " code blocks and " << RemovedData
                  << " data blocks\n";
}

void materializeExactPeUnwindBoundaryAnchors(
    gtirb::Context &Context, gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;

    std::set<uint64_t> ExpressionAddresses;
    for(gtirb::Section &Section : Module.sections())
    {
        if(Section.getName() != ".rdata" && Section.getName() != "CONST")
            continue;
        for(gtirb::ByteInterval &Interval : Section.byte_intervals())
        {
            if(!Interval.getAddress())
                continue;
            const uint64_t Base = static_cast<uint64_t>(*Interval.getAddress());
            for(auto Expression : Interval.symbolic_expressions())
                ExpressionAddresses.insert(Base + Expression.getOffset());
        }
    }
    const uint64_t ImageBase = static_cast<uint64_t>(Module.getPreferredAddr());
    const ModuleByteReader Reader(Module);
    const auto InExecutableSection = [&](uint64_t Address) {
        for(gtirb::Section &Section : Module.findSectionsOn(gtirb::Addr(Address)))
            if(Section.isFlagSet(gtirb::SectionFlag::Executable))
                return true;
        return false;
    };
    const auto InInitializedNonExecutableSection = [&](uint64_t Address) {
        for(gtirb::Section &Section : Module.findSectionsOn(gtirb::Addr(Address)))
            if(!Section.isFlagSet(gtirb::SectionFlag::Executable)
               && !Module.findByteIntervalsOn(gtirb::Addr(Address)).empty())
                return true;
        return false;
    };
    std::set<uint64_t> Sources;
    for(uint64_t Source : ExpressionAddresses)
    {
        if(ExpressionAddresses.count(Source + 4) == 0
           || ExpressionAddresses.count(Source + 8) == 0)
            continue;
        const auto StartRva = Reader.read(Source, 4);
        const auto EndRva = Reader.read(Source + 4, 4);
        const auto UnwindRva = Reader.read(Source + 8, 4);
        if(!StartRva || !EndRva || !UnwindRva || *StartRva >= *EndRva
           || *UnwindRva == 0
           || ImageBase > std::numeric_limits<uint64_t>::max() - *StartRva
           || ImageBase > std::numeric_limits<uint64_t>::max() - *EndRva
           || ImageBase > std::numeric_limits<uint64_t>::max() - *UnwindRva)
            continue;
        const uint64_t Start = ImageBase + *StartRva;
        const uint64_t End = ImageBase + *EndRva;
        const uint64_t Unwind = ImageBase + (*UnwindRva & ~uint64_t{3});
        if(!InExecutableSection(Start) || End == 0
           || !InExecutableSection(End - 1)
           || !InInitializedNonExecutableSection(Unwind))
            continue;
        Sources.insert(Source);
        Sources.insert(Source + 4);
    }

    struct Rewrite
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        uint64_t Target;
        int64_t Scale;
        gtirb::Symbol *Base;
        gtirb::SymAttributeSet Attributes;
    };
    std::vector<Rewrite> Rewrites;
    std::map<uint64_t, gtirb::ByteInterval *> AnchorIntervals;
    size_t Rejected = 0;
    for(uint64_t Source : Sources)
    {
        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(Source));
        if(Intervals.empty())
            continue;
        gtirb::ByteInterval &Interval = Intervals.front();
        if(!Interval.getAddress())
            continue;
        const uint64_t Offset = Source - static_cast<uint64_t>(*Interval.getAddress());
        auto Expressions = Interval.findSymbolicExpressionsAtOffset(Offset);
        if(std::distance(Expressions.begin(), Expressions.end()) != 1)
        {
            ++Rejected;
            continue;
        }
        const auto *Value = std::get_if<gtirb::SymAddrAddr>(
            &Expressions.begin()->getSymbolicExpression());
        if(!Value || Value->Scale != 1 || Value->Offset == 0
           || !Value->Attributes.empty() || !Value->Sym1 || !Value->Sym2
           || Value->Sym2->getName() != "__ImageBase"
           || !Value->Sym1->getAddress())
            continue;
        const int64_t Resolved = static_cast<int64_t>(
                                     static_cast<uint64_t>(*Value->Sym1->getAddress()))
                               + Value->Offset;
        if(Resolved < 0)
        {
            ++Rejected;
            continue;
        }
        const uint64_t Target = static_cast<uint64_t>(Resolved);
        gtirb::ByteInterval *TargetInterval = nullptr;
        for(gtirb::ByteInterval &Candidate :
            Module.findByteIntervalsOn(gtirb::Addr(Target)))
        {
            if(!Candidate.getAddress() || !Candidate.getSection()
               || !Candidate.getSection()->isFlagSet(gtirb::SectionFlag::Executable))
                continue;
            if(TargetInterval && TargetInterval != &Candidate)
            {
                TargetInterval = nullptr;
                break;
            }
            TargetInterval = &Candidate;
        }
        if(!TargetInterval)
        {
            ++Rejected;
            continue;
        }
        AnchorIntervals.emplace(Target, TargetInterval);
        Rewrites.push_back({&Interval, Offset, Target, Value->Scale,
                            Value->Sym2, Value->Attributes});
    }

    std::map<uint64_t, gtirb::Symbol *> Anchors;
    size_t AddedBlocks = 0;
    size_t AddedSymbols = 0;
    for(const auto &[Target, Interval] : AnchorIntervals)
    {
        auto ExactBlocks = Module.findBlocksAt(gtirb::Addr(Target));
        if(ExactBlocks.empty())
        {
            const uint64_t Offset =
                Target - static_cast<uint64_t>(*Interval->getAddress());
            Interval->addBlock<gtirb::CodeBlock>(
                Context, Offset, 0, gtirb::DecodeMode::Default);
            ++AddedBlocks;
        }

        gtirb::Symbol *Anchor = nullptr;
        std::ostringstream Name;
        Name << "$L_" << std::hex << Target;
        if(gtirb::Symbol *Existing = findSymbol(Module, gtirb::Addr(Target), Name.str()))
            Anchor = Existing;
        else
        {
            Anchor = Module.addSymbol(Context, gtirb::Addr(Target), Name.str());
            ++AddedSymbols;
        }
        Anchors.emplace(Target, Anchor);
    }

    for(const Rewrite &Item : Rewrites)
    {
        Item.Interval->removeSymbolicExpression(Item.Offset);
        Item.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
            Item.Offset, Item.Scale, 0, Anchors.at(Item.Target), Item.Base,
            Item.Attributes);
    }
    std::cerr << "INFO: Materialized " << Rewrites.size()
              << " exact PE unwind function-boundary anchors ("
              << Sources.size() << " source fields, "
              << AddedBlocks << " zero code blocks, " << AddedSymbols
              << " symbols, rejected=" << Rejected << ")\n";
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
            // Integral symbols ignore AtEnd when computing their address.
            // Set the flag before attaching the block so setReferent() makes
            // the observer index the final effective address.  Reversing this
            // order leaves Module's by-address symbol index stale because
            // setAtEnd() itself does not notify the observer.
            Symbol->setAtEnd(AtEnd);
            Symbol->setReferent(CodeBlock);
        }
        else if(gtirb::DataBlock *DataBlock = gtirb::dyn_cast_or_null<gtirb::DataBlock>(Node))
        {
            Symbol->setAtEnd(AtEnd);
            Symbol->setReferent(DataBlock);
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

// PE64 unwind metadata lives in data bytes but uses PD_ symbols whose MASM
// form is a standalone code label.  Preserve that identity with a zero-sized
// CodeBlock without changing ownership of the real DataBlock.  Code-side
// PD/FUN/.L ordering is deliberately excluded: it depends on source label
// order and cannot be inferred from the executable layout alone.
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
    for(auto &Tuple : *Program.getRelation("pe_runtime_pd_zero_anchor"))
    {
        gtirb::Addr Target;
        std::string PdName;
        Tuple >> Target >> PdName;

        // Snapshot the address-indexed range before changing any referent.
        // setReferent()/setAtEnd() may reindex the symbol even when its
        // effective address stays unchanged.
        std::vector<gtirb::Symbol *> Symbols;
        for(gtirb::Symbol &Symbol : Module.findSymbols(Target))
        {
            Symbols.push_back(&Symbol);
        }
        std::vector<gtirb::Symbol *> PdSymbols;
        for(gtirb::Symbol *Symbol : Symbols)
        {
            if(Symbol->getName() == PdName)
            {
                PdSymbols.push_back(Symbol);
            }
        }
        if(PdSymbols.empty())
        {
            ++MissingSymbol;
            continue;
        }

        gtirb::ByteInterval *ByteInterval = nullptr;
        gtirb::CodeBlock *Anchor = nullptr;
        for(gtirb::Node &Node : Module.findBlocksAt(Target))
        {
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(&Node))
            {
                if(Code->getSize() == 0)
                {
                    Anchor = Code;
                }
                if(!ByteInterval)
                {
                    ByteInterval = Code->getByteInterval();
                }
            }
            else if(auto *Data = gtirb::dyn_cast<gtirb::DataBlock>(&Node))
            {
                if(!ByteInterval)
                {
                    ByteInterval = Data->getByteInterval();
                }
            }
        }

        if(!ByteInterval)
        {
            if(auto Intervals = Module.findByteIntervalsOn(Target); !Intervals.empty())
            {
                ByteInterval = &Intervals.front();
            }
        }
        if(!ByteInterval || !ByteInterval->getAddress()
           || Target < *ByteInterval->getAddress())
        {
            ++MissingInterval;
            continue;
        }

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
            Symbol->setReferent(Anchor);
            Symbol->setAtEnd(false);
        }
    }

    std::cerr << "PE runtime data anchors: added " << Added << ", reused " << Reused
              << ", missing interval " << MissingInterval << ", missing symbol "
              << MissingSymbol << std::endl;
}

// PDATA BeginAddress labels synthesized as .L_<VA> are aliases, not the
// primary identity of the real code block.  Give only that local alias an
// independent zero-sized referent at the exact positive CodeBlock start.  The
// operation does not split bytes, alter CFG edges, or change function
// membership.
void materializePeRuntimeBeginLocalAnchors(gtirb::Context &Context,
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
    size_t MissingSymbol = 0;
    size_t MissingPositiveCodeBlock = 0;
    size_t AmbiguousPositiveCodeBlock = 0;

    for(auto &Tuple : *Program.getRelation("pe_runtime_begin_local_zero_anchor"))
    {
        gtirb::Addr Target;
        std::string LocalName;
        Tuple >> Target >> LocalName;

        // Snapshot before changing referents because setReferent() updates the
        // module's address index.
        std::vector<gtirb::Symbol *> LocalSymbols;
        for(gtirb::Symbol &Symbol : Module.findSymbols(Target))
        {
            if(Symbol.getName() == LocalName)
            {
                LocalSymbols.push_back(&Symbol);
            }
        }
        if(LocalSymbols.empty())
        {
            ++MissingSymbol;
            continue;
        }

        gtirb::CodeBlock *Positive = nullptr;
        gtirb::CodeBlock *Anchor = nullptr;
        bool AmbiguousPositive = false;
        for(gtirb::Node &Node : Module.findBlocksAt(Target))
        {
            auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(&Node);
            if(!Code)
            {
                continue;
            }
            if(Code->getSize() == 0)
            {
                Anchor = Code;
            }
            else if(Positive)
            {
                AmbiguousPositive = true;
            }
            else
            {
                Positive = Code;
            }
        }

        if(AmbiguousPositive)
        {
            ++AmbiguousPositiveCodeBlock;
            continue;
        }
        if(!Positive || !Positive->getByteInterval()
           || !Positive->getByteInterval()->getAddress()
           || Target < *Positive->getByteInterval()->getAddress())
        {
            ++MissingPositiveCodeBlock;
            continue;
        }

        if(!Anchor)
        {
            gtirb::ByteInterval *ByteInterval = Positive->getByteInterval();
            const uint64_t Offset =
                static_cast<uint64_t>(Target - *ByteInterval->getAddress());
            Anchor = ByteInterval->addBlock<gtirb::CodeBlock>(Context, Offset, 0);
            ++Added;
        }
        else
        {
            ++Reused;
        }

        for(gtirb::Symbol *Symbol : LocalSymbols)
        {
            Symbol->setReferent(Anchor);
            Symbol->setAtEnd(false);
        }
    }

    std::cerr << "PE runtime Begin local anchors: added " << Added << ", reused "
              << Reused << ", missing symbol " << MissingSymbol
              << ", missing positive code block " << MissingPositiveCodeBlock
              << ", ambiguous positive code block " << AmbiguousPositiveCodeBlock
              << std::endl;
}

// MASM cannot emit two independent labels as one data-definition prefix.  If
// a shared PDATA Begin/End address has exact .L_ and PD_ symbols attached to
// the same executable DataBlock, keep the local alias on the real data object
// and move only PD_ to a zero-sized CodeBlock at the identical ByteInterval
// offset.  The local alias remains valid in memory operands while PD_ remains
// valid for PDATA image-relative fields.
void materializePeRuntimeBeginDataAliasAnchors(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() == gtirb::ISA::IA32)
    {
        return;
    }

    size_t Added = 0;
    size_t Reused = 0;
    size_t MissingSymbol = 0;
    size_t AmbiguousSymbol = 0;
    size_t NotSameDataBlock = 0;
    size_t PositiveCodeConflict = 0;
    size_t AmbiguousZero = 0;
    size_t MissingInterval = 0;

    for(auto &Tuple : *Program.getRelation("pe_runtime_begin_data_alias_zero_anchor"))
    {
        gtirb::Addr Target;
        std::string LocalName, PdName;
        Tuple >> Target >> LocalName >> PdName;

        std::vector<gtirb::Symbol *> LocalSymbols, PdSymbols;
        for(gtirb::Symbol &Symbol : Module.findSymbols(Target))
        {
            if(Symbol.getName() == LocalName)
            {
                LocalSymbols.push_back(&Symbol);
            }
            if(Symbol.getName() == PdName)
            {
                PdSymbols.push_back(&Symbol);
            }
        }
        if(LocalSymbols.empty() || PdSymbols.empty())
        {
            ++MissingSymbol;
            continue;
        }
        if(LocalSymbols.size() != 1 || PdSymbols.size() != 1
           || LocalSymbols.front() == PdSymbols.front())
        {
            ++AmbiguousSymbol;
            continue;
        }

        gtirb::Symbol *Local = LocalSymbols.front();
        gtirb::Symbol *Pd = PdSymbols.front();
        auto *LocalData = Local->getReferent<gtirb::DataBlock>();
        auto *PdData = Pd->getReferent<gtirb::DataBlock>();
        if(Local->getAtEnd() || Pd->getAtEnd() || !LocalData || !PdData
           || LocalData != PdData || LocalData->getSize() == 0
           || !LocalData->getAddress() || *LocalData->getAddress() != Target)
        {
            ++NotSameDataBlock;
            continue;
        }

        bool HasPositiveCode = false;
        gtirb::CodeBlock *Anchor = nullptr;
        bool MultipleZeros = false;
        for(gtirb::Node &Node : Module.findBlocksAt(Target))
        {
            auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(&Node);
            if(!Code)
            {
                continue;
            }
            if(Code->getSize() != 0)
            {
                HasPositiveCode = true;
            }
            else if(Anchor)
            {
                MultipleZeros = true;
            }
            else
            {
                Anchor = Code;
            }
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

        gtirb::ByteInterval *ByteInterval = LocalData->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress()
           || Target < *ByteInterval->getAddress()
           || static_cast<uint64_t>(Target - *ByteInterval->getAddress())
                  > ByteInterval->getSize())
        {
            ++MissingInterval;
            continue;
        }
        if(Anchor && Anchor->getByteInterval() != ByteInterval)
        {
            ++AmbiguousZero;
            continue;
        }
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
        Pd->setReferent(Anchor);
        Pd->setAtEnd(false);
    }

    std::cerr << "PE runtime Begin data-alias anchors: added " << Added
              << ", reused " << Reused << ", missing symbol " << MissingSymbol
              << ", ambiguous symbol " << AmbiguousSymbol
              << ", not same data block " << NotSameDataBlock
              << ", positive code conflict " << PositiveCodeConflict
              << ", ambiguous zero " << AmbiguousZero
              << ", missing interval " << MissingInterval << std::endl;
}

// Begin-only inferred FUN_ symbols may need a separate PD_ identity without
// changing the FUN_-based PDATA expression.  Create PD_ only after all names
// and block ownership have been preflighted: use the exclusive end of one
// predecessor when it exists, otherwise a zero-sized anchor on the function's
// own ByteInterval.
void materializePeRuntimeBeginFunPdReferents(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() == gtirb::ISA::IA32)
    {
        return;
    }

    size_t PredecessorCreated = 0;
    size_t ZeroAdded = 0;
    size_t ZeroReused = 0;
    size_t ExistingPd = 0;
    size_t NameCollision = 0;
    size_t MissingFun = 0;
    size_t AmbiguousFun = 0;
    size_t NonPositiveFun = 0;
    size_t AmbiguousPositive = 0;
    size_t AmbiguousPredecessor = 0;
    size_t AmbiguousZero = 0;
    size_t MissingInterval = 0;

    for(auto &Tuple :
        *Program.getRelation("pe_runtime_begin_fun_synthetic_pd_referent"))
    {
        gtirb::Addr Target;
        std::string PdName, FunName;
        Tuple >> Target >> PdName >> FunName;

        std::vector<gtirb::Symbol *> ExistingPdSymbols;
        for(gtirb::Symbol &Symbol : Module.findSymbols(PdName))
        {
            ExistingPdSymbols.push_back(&Symbol);
        }
        if(!ExistingPdSymbols.empty())
        {
            bool AllAtTarget = true;
            for(gtirb::Symbol *Symbol : ExistingPdSymbols)
            {
                if(!Symbol->getAddress() || *Symbol->getAddress() != Target)
                {
                    AllAtTarget = false;
                }
            }
            if(AllAtTarget)
            {
                ++ExistingPd;
            }
            else
            {
                ++NameCollision;
            }
            continue;
        }

        std::vector<gtirb::Symbol *> FunSymbols;
        for(gtirb::Symbol &Symbol : Module.findSymbols(FunName))
        {
            FunSymbols.push_back(&Symbol);
        }
        if(FunSymbols.empty())
        {
            ++MissingFun;
            continue;
        }
        if(FunSymbols.size() != 1)
        {
            ++AmbiguousFun;
            continue;
        }
        gtirb::Symbol *Fun = FunSymbols.front();
        auto *FunBlock = Fun->getReferent<gtirb::CodeBlock>();
        if(Fun->getAtEnd() || !Fun->getAddress() || *Fun->getAddress() != Target
           || !FunBlock || FunBlock->getSize() == 0 || !FunBlock->getAddress()
           || *FunBlock->getAddress() != Target)
        {
            ++NonPositiveFun;
            continue;
        }

        gtirb::CodeBlock *Positive = nullptr;
        bool MultiplePositive = false;
        gtirb::CodeBlock *Anchor = nullptr;
        bool MultipleZeros = false;
        for(gtirb::Node &Node : Module.findBlocksAt(Target))
        {
            auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(&Node);
            if(!Code)
            {
                continue;
            }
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
            else if(Positive && Positive != Code)
            {
                MultiplePositive = true;
            }
            else
            {
                Positive = Code;
            }
        }
        if(MultiplePositive || Positive != FunBlock)
        {
            ++AmbiguousPositive;
            continue;
        }
        if(MultipleZeros)
        {
            ++AmbiguousZero;
            continue;
        }

        gtirb::CodeBlock *Predecessor = nullptr;
        bool MultiplePredecessors = false;
        if(Target != gtirb::Addr(0))
        {
            for(gtirb::CodeBlock &Code : Module.findCodeBlocksOn(Target - 1))
            {
                const std::optional<gtirb::Addr> Address = Code.getAddress();
                if(Code.getSize() == 0 || !Address || *Address > Target
                   || Code.getSize() != static_cast<uint64_t>(Target - *Address))
                {
                    continue;
                }
                if(Predecessor && Predecessor != &Code)
                {
                    MultiplePredecessors = true;
                }
                else
                {
                    Predecessor = &Code;
                }
            }
        }
        if(MultiplePredecessors)
        {
            ++AmbiguousPredecessor;
            continue;
        }
        if(Predecessor && Anchor)
        {
            ++AmbiguousZero;
            continue;
        }

        gtirb::ByteInterval *FunInterval = FunBlock->getByteInterval();
        if(!FunInterval || !FunInterval->getAddress()
           || Target < *FunInterval->getAddress()
           || static_cast<uint64_t>(Target - *FunInterval->getAddress())
                  > FunInterval->getSize())
        {
            ++MissingInterval;
            continue;
        }
        if(Anchor && Anchor->getByteInterval() != FunInterval)
        {
            ++AmbiguousZero;
            continue;
        }

        if(Predecessor)
        {
            gtirb::Symbol *Pd = Module.addSymbol(Context, PdName);
            Pd->setAtEnd(true);
            Pd->setReferent(Predecessor);
            ++PredecessorCreated;
            continue;
        }
        if(!Anchor)
        {
            const uint64_t Offset =
                static_cast<uint64_t>(Target - *FunInterval->getAddress());
            Anchor = FunInterval->addBlock<gtirb::CodeBlock>(Context, Offset, 0);
            ++ZeroAdded;
        }
        else
        {
            ++ZeroReused;
        }
        gtirb::Symbol *Pd = Module.addSymbol(Context, PdName);
        Pd->setAtEnd(false);
        Pd->setReferent(Anchor);
    }

    std::cerr << "PE runtime Begin FUN synthetic PD: predecessor "
              << PredecessorCreated << ", added zero " << ZeroAdded
              << ", reused zero " << ZeroReused << ", existing PD "
              << ExistingPd << ", name collision " << NameCollision
              << ", missing FUN " << MissingFun << ", ambiguous FUN "
              << AmbiguousFun << ", non-positive FUN " << NonPositiveFun
              << ", ambiguous positive " << AmbiguousPositive
              << ", ambiguous predecessor " << AmbiguousPredecessor
              << ", ambiguous zero " << AmbiguousZero
              << ", missing interval " << MissingInterval << std::endl;
}

// Bind an EndAddress-only PD_ identity to the unique positive CodeBlock ending
// at its target.  If no such predecessor exists, retain the executable data
// bytes and give the PD_ identity a zero-sized code anchor at the same exact
// ByteInterval offset.
void materializePeRuntimeEndPdReferents(gtirb::Context &Context,
                                        gtirb::Module &Module,
                                        souffle::SouffleProgram &Program)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() == gtirb::ISA::IA32)
    {
        return;
    }

    auto CountPointerSymbols = [&Module]() {
        size_t Count = 0;
        for([[maybe_unused]] gtirb::Symbol &Symbol : Module.symbols())
        {
            ++Count;
        }
        return Count;
    };
    auto CountAddressSymbols = [&Module]() {
        size_t Count = 0;
        for([[maybe_unused]] gtirb::Symbol &Symbol : Module.symbols_by_addr())
        {
            ++Count;
        }
        return Count;
    };

    const size_t PointerBefore = CountPointerSymbols();
    const size_t AddressBefore = CountAddressSymbols();
    if(PointerBefore != AddressBefore)
    {
        throw std::runtime_error("PE runtime End PD input symbol indexes disagree");
    }

    size_t ReboundPredecessor = 0;
    size_t AddedZero = 0;
    size_t ReusedZero = 0;
    size_t MissingSymbol = 0;
    size_t AmbiguousSymbol = 0;
    size_t NonDataSymbol = 0;
    size_t AmbiguousPredecessor = 0;
    size_t AmbiguousZero = 0;
    size_t MissingInterval = 0;
    size_t ReindexFailure = 0;

    for(auto &Tuple : *Program.getRelation("pe_runtime_end_pd_referent"))
    {
        gtirb::Addr Target;
        std::string PdName;
        Tuple >> Target >> PdName;

        // Only repair the ownership class proven by the final IR: one exact
        // PD_ symbol currently attached to a positive DataBlock beginning at
        // this executable EndAddress.
        std::vector<gtirb::Symbol *> PdSymbols;
        for(gtirb::Symbol &Symbol : Module.findSymbols(Target))
        {
            if(Symbol.getName() == PdName)
            {
                PdSymbols.push_back(&Symbol);
            }
        }
        if(PdSymbols.empty())
        {
            ++MissingSymbol;
            continue;
        }
        if(PdSymbols.size() != 1)
        {
            ++AmbiguousSymbol;
            continue;
        }

        gtirb::Symbol *PdSymbol = PdSymbols.front();
        auto *Data = PdSymbol->getReferent<gtirb::DataBlock>();
        if(PdSymbol->getAtEnd() || !Data || Data->getSize() == 0 || !Data->getAddress()
           || *Data->getAddress() != Target)
        {
            ++NonDataSymbol;
            continue;
        }

        gtirb::CodeBlock *Predecessor = nullptr;
        bool MultiplePredecessors = false;
        if(Target != gtirb::Addr(0))
        {
            for(gtirb::CodeBlock &Code : Module.findCodeBlocksOn(Target - 1))
            {
                const std::optional<gtirb::Addr> Address = Code.getAddress();
                if(Code.getSize() == 0 || !Address || *Address > Target
                   || Code.getSize() != static_cast<uint64_t>(Target - *Address))
                {
                    continue;
                }
                if(Predecessor && Predecessor != &Code)
                {
                    MultiplePredecessors = true;
                }
                else
                {
                    Predecessor = &Code;
                }
            }
        }
        if(MultiplePredecessors)
        {
            ++AmbiguousPredecessor;
            continue;
        }
        if(Predecessor)
        {
            // Symbol::setAtEnd() does not notify Module's multi-index.  Detach
            // first, establish the final payload while no observer is active,
            // then reinsert the same Symbol/UUID under its final effective
            // address.
            if(!Module.removeSymbol(PdSymbol))
            {
                ++ReindexFailure;
                continue;
            }
            PdSymbol->setAtEnd(true);
            PdSymbol->setReferent(Predecessor);
            Module.addSymbol(PdSymbol);

            bool IndexedAtTarget = false;
            for(gtirb::Symbol &Symbol : Module.findSymbols(Target))
            {
                if(&Symbol == PdSymbol)
                {
                    IndexedAtTarget = true;
                    break;
                }
            }
            if(!IndexedAtTarget)
            {
                ++ReindexFailure;
            }
            ++ReboundPredecessor;
            continue;
        }

        gtirb::ByteInterval *ByteInterval = Data->getByteInterval();
        if(!ByteInterval || !ByteInterval->getAddress()
           || Target < *ByteInterval->getAddress()
           || static_cast<uint64_t>(Target - *ByteInterval->getAddress())
                  > ByteInterval->getSize())
        {
            ++MissingInterval;
            continue;
        }

        gtirb::CodeBlock *Anchor = nullptr;
        bool MultipleZeros = false;
        for(gtirb::Node &Node : Module.findBlocksAt(Target))
        {
            auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(&Node);
            if(!Code || Code->getSize() != 0)
            {
                continue;
            }
            if(Anchor || Code->getByteInterval() != ByteInterval)
            {
                MultipleZeros = true;
            }
            else
            {
                Anchor = Code;
            }
        }
        if(MultipleZeros)
        {
            ++AmbiguousZero;
            continue;
        }
        if(!Anchor)
        {
            const uint64_t Offset =
                static_cast<uint64_t>(Target - *ByteInterval->getAddress());
            Anchor = ByteInterval->addBlock<gtirb::CodeBlock>(Context, Offset, 0);
            ++AddedZero;
        }
        else
        {
            ++ReusedZero;
        }
        PdSymbol->setReferent(Anchor);
        PdSymbol->setAtEnd(false);
    }

    const size_t PointerAfter = CountPointerSymbols();
    const size_t AddressAfter = CountAddressSymbols();
    std::cerr << "PE runtime End PD referents: predecessor "
              << ReboundPredecessor << ", added zero " << AddedZero
              << ", reused zero " << ReusedZero << ", missing symbol "
              << MissingSymbol << ", ambiguous symbol " << AmbiguousSymbol
              << ", non-data symbol " << NonDataSymbol
              << ", ambiguous predecessor " << AmbiguousPredecessor
              << ", ambiguous zero " << AmbiguousZero
              << ", missing interval " << MissingInterval
              << ", reindex failure " << ReindexFailure
              << ", symbols before " << PointerBefore << "/" << AddressBefore
              << ", symbols after " << PointerAfter << "/" << AddressAfter
              << std::endl;
    if(ReindexFailure != 0 || PointerAfter != PointerBefore
       || AddressAfter != AddressBefore || PointerAfter != AddressAfter)
    {
        throw std::runtime_error("PE runtime End PD symbol reindex failed");
    }
}

void buildFunctions(
    gtirb::Module &Module, souffle::SouffleProgram &Program,
    const std::vector<std::pair<gtirb::Addr, gtirb::Addr>> &ExactTargetCodeSplits)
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
    std::map<gtirb::Addr, gtirb::UUID> BlockOwners;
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
            BlockOwners[BlockAddr] = FunctionEntryUUID;
        }
    }

    size_t AnalyzerOwnedMemberships = 0;
    for(auto &T : *Program.getRelation("analyzer_code_block_owner"))
    {
        gtirb::Addr BlockAddress, FunctionAddress;
        uint64_t Size;
        T >> BlockAddress >> Size >> FunctionAddress;
        auto Function = FunctionEntry2Function.find(FunctionAddress);
        if(Function == FunctionEntry2Function.end())
            continue;
        gtirb::CodeBlock *OwnedBlock = nullptr;
        bool Ambiguous = false;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(BlockAddress))
        {
            if(Block.getSize() != Size)
                continue;
            if(OwnedBlock && OwnedBlock != &Block)
                Ambiguous = true;
            else
                OwnedBlock = &Block;
        }
        if(!OwnedBlock || Ambiguous)
            continue;
        AnalyzerOwnedMemberships +=
            FunctionBlocks[Function->second].insert(OwnedBlock->getUUID()).second;
    }
    if(AnalyzerOwnedMemberships != 0)
        std::cerr << "INFO: Added " << AnalyzerOwnedMemberships
                  << " analyzer-owned code blocks to functions\n";

    size_t ExactTargetSplitMemberships = 0;
    for(const auto &[OriginalAddress, SplitAddress] : ExactTargetCodeSplits)
    {
        auto Owner = BlockOwners.find(OriginalAddress);
        if(Owner == BlockOwners.end())
            continue;
        gtirb::CodeBlock *SplitBlock = nullptr;
        bool Ambiguous = false;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(SplitAddress))
        {
            if(Block.getSize() == 0)
                continue;
            if(SplitBlock && SplitBlock != &Block)
                Ambiguous = true;
            else
                SplitBlock = &Block;
        }
        if(!SplitBlock || Ambiguous)
            continue;
        FunctionBlocks[Owner->second].insert(SplitBlock->getUUID());
        BlockOwners[SplitAddress] = Owner->second;
        ++ExactTargetSplitMemberships;
    }
    if(ExactTargetSplitMemberships != 0)
        std::cerr << "INFO: Added " << ExactTargetSplitMemberships
                  << " exact-target code splits to functions\n";

    Module.addAuxData<gtirb::schema::FunctionEntries>(std::move(FunctionEntries));
    Module.addAuxData<gtirb::schema::FunctionBlocks>(std::move(FunctionBlocks));
    Module.addAuxData<gtirb::schema::FunctionNames>(std::move(FunctionNames));
}

// Canonicalize every recoverable PE64 symbolic target to an exact-address
// symbol.  In particular, never turn `anchor + addend` into `anchor + 0`:
// compute the semantic target first, create/reuse a symbol at that target, and
// only then clear the addend.  ImageBaseOffset32 and PC-relative operands are
// recovered independently from the input bytes, so this also repairs an
// earlier producer which accidentally collapsed multiple targets onto one
// preceding anchor.
void materializeExactPeSymbolicTargets(gtirb::Context &Context,
                                       gtirb::Module &Module,
                                       souffle::SouffleProgram &Program,
                                       std::vector<std::pair<gtirb::Addr,
                                                             gtirb::Addr>>
                                           &CodeSplits)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;

    auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!Sizes)
        return;

    const uint64_t ImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    const ModuleByteReader Reader(Module);
    csh DecodeHandle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_64, &DecodeHandle) != CS_ERR_OK)
        throw std::runtime_error(
            "failed to initialize x64 decoder for exact target anchors");
    cs_option(DecodeHandle, CS_OPT_DETAIL, CS_OPT_OFF);
    std::map<gtirb::UUID, std::vector<uint64_t>> InstructionBoundaries;
    auto IsSequentialInstructionBoundary =
        [&](gtirb::CodeBlock &Block, uint64_t Target) {
            auto Found = InstructionBoundaries.find(Block.getUUID());
            if(Found == InstructionBoundaries.end())
            {
                std::vector<uint64_t> Boundaries;
                gtirb::ByteInterval *Interval = Block.getByteInterval();
                if(Interval && Interval->getAddress() && Block.getAddress()
                   && Block.getOffset() + Block.getSize()
                          <= Interval->getInitializedSize())
                {
                    const uint8_t *Bytes =
                        Interval->rawBytes<const uint8_t>() + Block.getOffset();
                    cs_insn *Instructions = nullptr;
                    const size_t Count = cs_disasm(
                        DecodeHandle, Bytes, Block.getSize(),
                        static_cast<uint64_t>(*Block.getAddress()), 0,
                        &Instructions);
                    uint64_t Cursor =
                        static_cast<uint64_t>(*Block.getAddress());
                    bool Complete = Count != 0;
                    for(size_t Index = 0; Index < Count && Complete; ++Index)
                    {
                        if(Instructions[Index].address != Cursor
                           || Instructions[Index].size == 0)
                        {
                            Complete = false;
                            break;
                        }
                        Boundaries.push_back(Cursor);
                        Cursor += Instructions[Index].size;
                    }
                    Complete = Complete
                               && Cursor
                                      == static_cast<uint64_t>(
                                             *Block.getAddress())
                                             + Block.getSize();
                    cs_free(Instructions, Count);
                    if(!Complete)
                        Boundaries.clear();
                }
                Found = InstructionBoundaries.emplace(
                    Block.getUUID(), std::move(Boundaries)).first;
            }
            return std::binary_search(Found->second.begin(),
                                      Found->second.end(), Target);
        };

    std::vector<std::pair<uint64_t, uint64_t>> AnalyzerInstructionsByAddress;
    auto *AnalyzerInstructions =
        Program.getRelation("analyzer_exact_instruction");
    AnalyzerInstructionsByAddress.reserve(AnalyzerInstructions->size());
    for(auto &Tuple : *AnalyzerInstructions)
    {
        gtirb::Addr Address;
        uint64_t Size;
        Tuple >> Address >> Size;
        AnalyzerInstructionsByAddress.emplace_back(
            static_cast<uint64_t>(Address), Size);
    }
    std::sort(AnalyzerInstructionsByAddress.begin(),
              AnalyzerInstructionsByAddress.end());
    size_t Write = 0;
    for(const auto &[Address, Size] : AnalyzerInstructionsByAddress)
    {
        if(Write != 0
           && AnalyzerInstructionsByAddress[Write - 1].first == Address)
        {
            if(AnalyzerInstructionsByAddress[Write - 1].second != Size)
                AnalyzerInstructionsByAddress[Write - 1].second = 0;
        }
        else
        {
            AnalyzerInstructionsByAddress[Write++] = {Address, Size};
        }
    }
    AnalyzerInstructionsByAddress.resize(Write);

    auto AnalyzerInstructionSize = [&](uint64_t Target) -> std::optional<uint64_t> {
        auto It = std::lower_bound(
            AnalyzerInstructionsByAddress.begin(),
            AnalyzerInstructionsByAddress.end(), Target,
            [](const auto &Instruction, uint64_t Address) {
                return Instruction.first < Address;
            });
        if(It == AnalyzerInstructionsByAddress.end() || It->first != Target
           || It->second == 0)
            return std::nullopt;
        return It->second;
    };

    auto CarveDataForCode = [&](uint64_t Target, uint64_t Size) {
        if(Size == 0 || Target > std::numeric_limits<uint64_t>::max() - Size)
            return false;
        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(Target));
        if(Intervals.empty())
            return false;
        gtirb::ByteInterval &Interval = *Intervals.begin();
        if(!Interval.getAddress()
           || Target + Size
                  > static_cast<uint64_t>(*Interval.getAddress())
                         + Interval.getSize())
            return false;
        struct Fragment
        {
            uint64_t Begin;
            uint64_t Size;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<gtirb::DataBlock *> Remove;
        std::vector<Fragment> Fragments;
        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        for(gtirb::DataBlock &Block : Interval.data_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(!(Begin < Target + Size && Target < End))
                continue;
            std::optional<std::string> Encoding;
            if(Encodings)
            {
                auto It = Encodings->find(Block.getUUID());
                if(It != Encodings->end())
                    Encoding = It->second;
            }
            std::optional<uint64_t> Alignment;
            if(Alignments)
            {
                auto It = Alignments->find(Block.getUUID());
                if(It != Alignments->end())
                    Alignment = It->second;
            }
            if(Begin < Target)
                Fragments.push_back(
                    {Begin, Target - Begin, Encoding, Alignment});
            if(Target + Size < End)
                Fragments.push_back(
                    {Target + Size, End - (Target + Size), Encoding,
                     std::nullopt});
            Remove.push_back(&Block);
        }
        for(gtirb::DataBlock *Block : Remove)
        {
            if(Encodings)
                Encodings->erase(Block->getUUID());
            if(Alignments)
                Alignments->erase(Block->getUUID());
            Interval.removeBlock(Block);
        }
        for(const Fragment &Item : Fragments)
        {
            gtirb::DataBlock *Block = Interval.addBlock<gtirb::DataBlock>(
                Context,
                Item.Begin - static_cast<uint64_t>(*Interval.getAddress()),
                Item.Size);
            if(Item.Encoding && Encodings)
                (*Encodings)[Block->getUUID()] = *Item.Encoding;
            if(Item.Alignment && Alignments)
                (*Alignments)[Block->getUUID()] = *Item.Alignment;
        }
        return true;
    };

    using TargetBlock =
        std::variant<std::monostate, gtirb::CodeBlock *, gtirb::DataBlock *>;
    auto EnsureTargetBlock = [&](uint64_t Target) -> TargetBlock {
        gtirb::CodeBlock *ExactCode = nullptr;
        bool AmbiguousExactCode = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Target)))
        {
            if(Block.getSize() == 0)
                continue;
            if(ExactCode && ExactCode != &Block)
                AmbiguousExactCode = true;
            else
                ExactCode = &Block;
        }
        gtirb::DataBlock *ExactData = nullptr;
        bool AmbiguousExactData = false;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksAt(gtirb::Addr(Target)))
        {
            if(Block.getSize() == 0)
                continue;
            if(ExactData && ExactData != &Block)
                AmbiguousExactData = true;
            else
                ExactData = &Block;
        }
        const auto ExactInstructionSize = AnalyzerInstructionSize(Target);
        const bool PreferCode = ExactInstructionSize.has_value();
        if(PreferCode && ExactCode && !AmbiguousExactCode
           && CarveDataForCode(Target, *ExactInstructionSize))
            return ExactCode;
        if(!PreferCode && ExactData && !AmbiguousExactData)
            return ExactData;
        if(ExactCode && !AmbiguousExactCode && !ExactData)
            return ExactCode;
        if(!PreferCode && ExactData && !AmbiguousExactData && !ExactCode)
            return ExactData;
        if(PreferCode && !ExactCode && ExactData && !AmbiguousExactData)
            return std::monostate{};

        gtirb::CodeBlock *ContainingCode = nullptr;
        bool AmbiguousCode = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || Block.getSize() == 0
               || static_cast<uint64_t>(*Block.getAddress()) >= Target
               || static_cast<uint64_t>(*Block.getAddress()) + Block.getSize()
                      <= Target)
                continue;
            if(ContainingCode && ContainingCode != &Block)
                AmbiguousCode = true;
            else
                ContainingCode = &Block;
        }
        gtirb::DataBlock *ContainingData = nullptr;
        bool AmbiguousData = false;
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || Block.getSize() == 0
               || static_cast<uint64_t>(*Block.getAddress()) >= Target
               || static_cast<uint64_t>(*Block.getAddress()) + Block.getSize()
                      <= Target)
                continue;
            if(ContainingData && ContainingData != &Block)
                AmbiguousData = true;
            else
                ContainingData = &Block;
        }

        const bool VerifiedCodeBoundary =
            PreferCode
            || (ContainingCode && !AmbiguousCode
                && IsSequentialInstructionBoundary(*ContainingCode, Target));
        if(VerifiedCodeBoundary && ContainingCode && !AmbiguousCode)
        {
            // An analyzer instruction gives us the exact byte span to carve.
            // A complete sequential decode proves the split point, but does
            // not by itself prove that an overlapping data view is spurious;
            // keep that case fail-closed.
            if(ExactInstructionSize)
            {
                if(!CarveDataForCode(Target, *ExactInstructionSize))
                    return std::monostate{};
            }
            else if(ContainingData || AmbiguousData)
            {
                return std::monostate{};
            }
            gtirb::ByteInterval *Interval =
                ContainingCode->getByteInterval();
            if(!Interval || !Interval->getAddress())
                return std::monostate{};
            const uint64_t Begin =
                static_cast<uint64_t>(*ContainingCode->getAddress());
            const uint64_t End = Begin + ContainingCode->getSize();
            const gtirb::DecodeMode DecodeMode =
                ContainingCode->getDecodeMode();
            ContainingCode->setSize(Target - Begin);
            gtirb::CodeBlock *Right = Interval->addBlock<gtirb::CodeBlock>(
                Context, Target - static_cast<uint64_t>(*Interval->getAddress()),
                End - Target, DecodeMode);
            CodeSplits.emplace_back(gtirb::Addr(Begin), gtirb::Addr(Target));
            return Right;
        }
        if(PreferCode && !ContainingCode && ContainingData && !AmbiguousData)
            return std::monostate{};
        if(!PreferCode && ContainingData && !AmbiguousData)
        {
            gtirb::ByteInterval *Interval =
                ContainingData->getByteInterval();
            if(!Interval || !Interval->getAddress())
                return std::monostate{};
            const uint64_t Begin =
                static_cast<uint64_t>(*ContainingData->getAddress());
            const uint64_t End = Begin + ContainingData->getSize();
            auto *Encodings =
                Module.getAuxData<gtirb::schema::Encodings>();
            std::optional<std::string> Encoding;
            if(Encodings)
            {
                auto It = Encodings->find(ContainingData->getUUID());
                if(It != Encodings->end())
                    Encoding = It->second;
            }
            ContainingData->setSize(Target - Begin);
            gtirb::DataBlock *Right = Interval->addBlock<gtirb::DataBlock>(
                Context, Target - static_cast<uint64_t>(*Interval->getAddress()),
                End - Target);
            if(Encoding && Encodings)
                (*Encodings)[Right->getUUID()] = *Encoding;
            return Right;
        }
        if(ContainingCode)
            return std::monostate{};
        if(PreferCode)
            return std::monostate{};

        auto Intervals = Module.findByteIntervalsOn(gtirb::Addr(Target));
        if(Intervals.empty())
            return std::monostate{};
        gtirb::ByteInterval &Interval = *Intervals.begin();
        if(!Interval.getAddress())
            return std::monostate{};
        return Interval.addBlock<gtirb::DataBlock>(
            Context, Target - static_cast<uint64_t>(*Interval.getAddress()), 0);
    };

    std::map<uint64_t, gtirb::Symbol *> ExactSymbols;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        if(!Symbol.getAddress() || Symbol.getAtEnd())
            continue;
        const uint64_t Address =
            static_cast<uint64_t>(*Symbol.getAddress());
        auto [It, Inserted] = ExactSymbols.emplace(Address, &Symbol);
        if(!Inserted && Symbol.getName().rfind("$L_", 0) == 0)
            It->second = &Symbol;
    }

    size_t CreatedSymbols = 0;
    auto ExactSymbol = [&](uint64_t Target, const gtirb::Symbol *BaseSymbol,
                           int64_t Addend) -> gtirb::Symbol * {
        if(Module.findByteIntervalsOn(gtirb::Addr(Target)).empty())
            return nullptr;
        TargetBlock Anchor = EnsureTargetBlock(Target);
        if(std::holds_alternative<std::monostate>(Anchor))
            return nullptr;

        std::string BaseName = BaseSymbol ? BaseSymbol->getName() : "$L";
        for(char &Character : BaseName)
        {
            const unsigned char Byte = static_cast<unsigned char>(Character);
            if(!std::isalnum(Byte) && Character != '_' && Character != '$'
               && Character != '?' && Character != '@')
                Character = '_';
        }
        const uint64_t Magnitude =
            Addend < 0 ? uint64_t{0} - static_cast<uint64_t>(Addend)
                       : static_cast<uint64_t>(Addend);
        std::ostringstream Name;
        Name << BaseName << "_off_" << (Addend < 0 ? 'm' : 'p')
             << std::hex << Magnitude;
        auto FindByName = [&](const std::string &CandidateName)
            -> gtirb::Symbol * {
            auto Found = Module.findSymbols(CandidateName);
            return Found.empty() ? nullptr : &*Found.begin();
        };
        gtirb::Symbol *Symbol = nullptr;
        if(Addend == 0)
        {
            auto It = ExactSymbols.find(Target);
            if(It != ExactSymbols.end())
                Symbol = It->second;
        }
        if(!Symbol)
            Symbol = FindByName(Name.str());
        if(Symbol)
        {
            if(!Symbol->getAddress()
               || static_cast<uint64_t>(*Symbol->getAddress()) != Target)
                return nullptr;
        }
        else
        {
            if(FindByName(Name.str()))
            {
                Name << "_at_" << std::hex << Target;
                if(FindByName(Name.str()))
                    return nullptr;
            }
            Symbol = Module.addSymbol(Context, gtirb::Addr(Target), Name.str());
            ++CreatedSymbols;
        }
        if(auto *Code = std::get_if<gtirb::CodeBlock *>(&Anchor))
            Symbol->setReferent(*Code);
        else if(auto *Data = std::get_if<gtirb::DataBlock *>(&Anchor))
            Symbol->setReferent(*Data);
        else
            return nullptr;
        Symbol->setAtEnd(false);
        ExactSymbols[Target] = Symbol;
        return Symbol;
    };

    // A short conditional branch needs an exact relocatable code label even
    // when its operand had no symbolic expression in the initial GTIRB.  Most
    // targets already have one; materialize only the missing targets.  For an
    // instruction inside a merged CodeBlock, use a zero-sized relocatable
    // anchor instead of splitting the positive block: the latter changes MASM
    // block views even though it does not change bytes.
    std::map<uint64_t, uint64_t> ExistingPcRelTargets;
    for(const gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        for(auto Element : Interval.symbolic_expressions())
        {
            const auto *Value = std::get_if<gtirb::SymAddrConst>(
                &Element.getSymbolicExpression());
            if(!Value || !Value->Sym || !Value->Sym->getAddress()
               || Value->Attributes.count(gtirb::SymAttribute::PCREL) == 0)
                continue;
            ExistingPcRelTargets.emplace(
                static_cast<uint64_t>(*Interval.getAddress())
                    + Element.getOffset(),
                static_cast<uint64_t>(*Value->Sym->getAddress())
                    + Value->Offset);
        }
    }
    std::set<uint64_t> ShortConditionalTargets;
    for(auto &Tuple :
        *Program.getRelation("analyzer_pcrel_operand_final"))
    {
        gtirb::Addr Operand, Target, Instruction;
        uint64_t InstructionSize;
        std::string Kind;
        Tuple >> Operand >> Target >> Instruction >> InstructionSize >> Kind;
        if(Kind == "jne8" || Kind == "jcc8")
        {
            auto Existing = ExistingPcRelTargets.find(
                static_cast<uint64_t>(Operand));
            if(Existing == ExistingPcRelTargets.end()
               || Existing->second != static_cast<uint64_t>(Target))
                ShortConditionalTargets.insert(static_cast<uint64_t>(Target));
        }
    }
    std::set<uint64_t> ValidatedShortConditionalTargets;
    for(auto &Tuple : *Program.getRelation(
            "analyzer_conditional_branch_target_block_evidence"))
    {
        gtirb::Addr Jump, Target, Function;
        uint64_t Size;
        Tuple >> Jump >> Target >> Size >> Function;
        ValidatedShortConditionalTargets.insert(
            static_cast<uint64_t>(Target));
    }
    // Target anchors are created lazily by PCREL recovery after byte/span and
    // existing-expression validation.  Keep this older prepass inert so it
    // cannot touch unrelated short-branch labels.
    ShortConditionalTargets.clear();
    size_t MaterializedShortConditionalAnchors = 0;
    for(uint64_t Target : ShortConditionalTargets)
    {
        std::ostringstream Name;
        Name << ".L_" << std::hex << Target;
        // Only an exact printable local label satisfies this branch use.
        // Other internal symbols at the same address may be suppressed by
        // later MASM normalization and must not hide a missing .L_ anchor.
        gtirb::Symbol *Symbol =
            findSymbol(Module, gtirb::Addr(Target), Name.str());

        gtirb::CodeBlock *Code = nullptr;
        gtirb::CodeBlock *ZeroAnchor = nullptr;
        bool Ambiguous = false;
        bool AmbiguousZero = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Target)))
        {
            if(Block.getSize() == 0)
            {
                if(ZeroAnchor && ZeroAnchor != &Block)
                    AmbiguousZero = true;
                else
                    ZeroAnchor = &Block;
            }
            else if(Code && Code != &Block)
                Ambiguous = true;
            else
                Code = &Block;
        }
        if(Ambiguous)
            continue;
        if(!Code)
        {
            gtirb::CodeBlock *Containing = nullptr;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Target)))
            {
                if(!Block.getAddress() || Block.getSize() == 0
                   || static_cast<uint64_t>(*Block.getAddress()) >= Target
                   || static_cast<uint64_t>(*Block.getAddress())
                              + Block.getSize()
                          <= Target)
                    continue;
                if(Containing && Containing != &Block)
                {
                    Ambiguous = true;
                    break;
                }
                Containing = &Block;
            }
            if(Ambiguous || AmbiguousZero)
                continue;
            gtirb::ByteInterval *AnchorInterval = nullptr;
            gtirb::DecodeMode DecodeMode = gtirb::DecodeMode::Default;
            if(Containing
               && IsSequentialInstructionBoundary(*Containing, Target))
            {
                AnchorInterval = Containing->getByteInterval();
                DecodeMode = Containing->getDecodeMode();
            }
            else if(!Containing
                    && ValidatedShortConditionalTargets.count(Target) != 0)
            {
                gtirb::DataBlock *Data = nullptr;
                for(gtirb::DataBlock &Block :
                    Module.findDataBlocksOn(gtirb::Addr(Target)))
                {
                    if(!Block.getAddress() || Block.getSize() == 0
                       || static_cast<uint64_t>(*Block.getAddress()) > Target
                       || static_cast<uint64_t>(*Block.getAddress())
                                  + Block.getSize()
                              <= Target)
                        continue;
                    if(Data && Data != &Block)
                    {
                        Ambiguous = true;
                        break;
                    }
                    Data = &Block;
                }
                if(!Ambiguous && Data)
                    AnchorInterval = Data->getByteInterval();
            }
            if(!AnchorInterval || !AnchorInterval->getAddress())
                continue;
            if(!ZeroAnchor)
            {
                ZeroAnchor = AnchorInterval->addBlock<gtirb::CodeBlock>(
                    Context,
                    Target
                        - static_cast<uint64_t>(*AnchorInterval->getAddress()),
                    0, DecodeMode);
            }
            Code = ZeroAnchor;
        }

        if(!Symbol)
        {
            if(!Module.findSymbols(Name.str()).empty())
                continue;
            Symbol = Module.addSymbol(Context, gtirb::Addr(Target), Name.str());
            ++CreatedSymbols;
        }
        Symbol->setAtEnd(false);
        Symbol->setReferent(Code);
        ExactSymbols[Target] = Symbol;
        ++MaterializedShortConditionalAnchors;
    }
    if(MaterializedShortConditionalAnchors != 0)
        std::cerr << "INFO: Materialized "
                  << MaterializedShortConditionalAnchors
                  << " exact short-conditional code anchors\n";

    struct PendingExpression
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        gtirb::SymbolicExpression Expression;
    };
    struct RecoveredRvaScalar
    {
        gtirb::ByteInterval *Interval;
        uint64_t ByteExpressionOffset;
        uint64_t RvaOffset;
        uint64_t Target;
    };
    struct UnresolvedTarget
    {
        uint64_t Source;
        uint64_t Target;
        uint64_t Size;
        std::string Kind;
        std::string BaseSymbol;
        int64_t Addend;
    };
    std::vector<PendingExpression> Pending;
    std::vector<std::pair<gtirb::ByteInterval *, uint64_t>> InvalidByteExpressions;
    std::vector<RecoveredRvaScalar> RecoveredRvaScalars;
    std::vector<UnresolvedTarget> UnresolvedTargets;
    size_t ImageRelative = 0;
    size_t PcRelative = 0;
    size_t ExistingAddends = 0;
    size_t HeaderRvas = 0;
    size_t Unresolved = 0;

    gtirb::Symbol *ImageBaseSymbol = nullptr;
    if(auto Found = Module.findSymbols("__ImageBase"); !Found.empty())
        ImageBaseSymbol = &*Found.begin();

    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        const uint64_t IntervalAddress =
            static_cast<uint64_t>(*Interval.getAddress());
        for(auto Element : Interval.symbolic_expressions())
        {
            const uint64_t Offset = Element.getOffset();
            const uint64_t Source = IntervalAddress + Offset;
            auto SizeIt = Sizes->find(gtirb::Offset(Interval.getUUID(), Offset));
            if(SizeIt == Sizes->end())
                continue;
            const uint64_t Size = SizeIt->second;
            gtirb::SymbolicExpression Expression =
                Element.getSymbolicExpression();
            bool IsPcRelative = false;
            if(const auto *Value =
                   std::get_if<gtirb::SymAddrConst>(&Expression))
                IsPcRelative =
                    Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0;
            else if(const auto *Value =
                        std::get_if<gtirb::SymAddrAddr>(&Expression))
                IsPcRelative =
                    Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0;

            // PE64 has no absolute one-byte relocation. Do not remove every
            // byte-sized expression: most are operands in alternate block
            // views. Repair only the two shapes which the final MASM data
            // representation actually exposes as `BYTE symbol`.
            const bool CoveredByDataBlock =
                !Module.findDataBlocksOn(gtirb::Addr(Source)).empty();
            const bool CoveredByCodeBlock =
                !Module.findCodeBlocksOn(gtirb::Addr(Source)).empty();
            bool InvalidNopByte = false;
            std::optional<std::pair<uint64_t, uint64_t>> EmbeddedRva;
            if(Size == 1 && !IsPcRelative && CoveredByDataBlock
               && !CoveredByCodeBlock)
            {
                const auto NopTail = Reader.read(Source + 1, 3);
                InvalidNopByte = NopTail && *NopTail == 0x001f0f;

                std::vector<std::pair<uint64_t, uint64_t>> Candidates;
                for(uint64_t Shift = 0; Shift != 4; ++Shift)
                {
                    if(Offset < Shift)
                        continue;
                    const uint64_t CandidateOffset = Offset - Shift;
                    const uint64_t Candidate = IntervalAddress + CandidateOffset;
                    if(CandidateOffset + 4 > Interval.getInitializedSize())
                        continue;
                    const auto RawRva = Reader.read(Candidate, 4);
                    if(!RawRva || *RawRva == 0 || *RawRva > UINT32_MAX
                       || ImageBase
                              > std::numeric_limits<uint64_t>::max() - *RawRva)
                        continue;
                    const uint64_t CandidateTarget = ImageBase + *RawRva;
                    if(Module.findByteIntervalsOn(gtirb::Addr(CandidateTarget)).empty())
                        continue;

                    bool CoveredWhole = false;
                    for(const gtirb::DataBlock &Block :
                        Module.findDataBlocksOn(gtirb::Addr(Candidate)))
                    {
                        if(Block.getAddress() && Block.getSize() >= 4
                           && Candidate + 4
                                  <= static_cast<uint64_t>(*Block.getAddress())
                                         + Block.getSize())
                        {
                            CoveredWhole = true;
                            break;
                        }
                    }
                    if(!CoveredWhole)
                        continue;

                    const auto IsNeighboringRva = [&](uint64_t NeighborOffset) {
                        if(NeighborOffset + 4 > Interval.getInitializedSize())
                            return false;
                        auto NeighborSize = Sizes->find(
                            gtirb::Offset(Interval.getUUID(), NeighborOffset));
                        if(NeighborSize == Sizes->end() || NeighborSize->second != 4)
                            return false;
                        for(auto Neighbor :
                            Interval.findSymbolicExpressionsAtOffset(NeighborOffset))
                        {
                            if(Neighbor.getOffset() != NeighborOffset)
                                continue;
                            const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                                &Neighbor.getSymbolicExpression());
                            if(Value && Value->Scale == 1 && Value->Sym2
                               && Value->Sym2->getName() == "__ImageBase")
                                return true;
                        }
                        return false;
                    };
                    bool Neighbor = false;
                    for(uint64_t Distance : {uint64_t{4}, uint64_t{8}})
                    {
                        if(CandidateOffset >= Distance)
                            Neighbor |= IsNeighboringRva(CandidateOffset - Distance);
                        Neighbor |= IsNeighboringRva(CandidateOffset + Distance);
                    }
                    if(Neighbor)
                        Candidates.emplace_back(CandidateOffset, CandidateTarget);
                }
                std::sort(Candidates.begin(), Candidates.end());
                Candidates.erase(std::unique(Candidates.begin(), Candidates.end()),
                                 Candidates.end());
                if(Candidates.size() == 1)
                    EmbeddedRva = Candidates.front();
            }
            if(InvalidNopByte)
            {
                InvalidByteExpressions.emplace_back(&Interval, Offset);
                continue;
            }
            if(EmbeddedRva)
            {
                RecoveredRvaScalars.push_back(
                    {&Interval, Offset, EmbeddedRva->first, EmbeddedRva->second});
                continue;
            }

            std::optional<uint64_t> Target;
            const gtirb::Symbol *NamingBase = nullptr;
            int64_t NamingAddend = 0;
            enum class Evidence
            {
                None,
                ImageRelative,
                PcRelative,
                ExistingAddend
            } Kind = Evidence::None;

            if(auto *Value = std::get_if<gtirb::SymAddrConst>(&Expression))
            {
                if(IsPcRelative
                   && (Size == 1 || Size == 4))
                {
                    const auto Raw = Reader.read(Source, Size);
                    if(Raw)
                    {
                        const int64_t Displacement =
                            Size == 1
                                ? static_cast<int64_t>(
                                      static_cast<int8_t>(*Raw))
                                : static_cast<int64_t>(
                                      static_cast<int32_t>(*Raw));
                        const int64_t SignedTarget =
                            static_cast<int64_t>(Source + Size)
                            + Displacement;
                        if(SignedTarget >= 0)
                        {
                            Target = static_cast<uint64_t>(SignedTarget);
                            Kind = Evidence::PcRelative;
                            NamingBase = Value->Sym;
                            const uint64_t Anchor =
                                Value->Sym && Value->Sym->getAddress()
                                    ? static_cast<uint64_t>(
                                          *Value->Sym->getAddress())
                                    : ImageBase;
                            NamingAddend = static_cast<int64_t>(*Target - Anchor);
                        }
                    }
                }
                else if(Value->Offset != 0 && Value->Sym)
                {
                    std::optional<uint64_t> Anchor;
                    if(Value->Sym->getAddress())
                        Anchor = static_cast<uint64_t>(
                            *Value->Sym->getAddress());
                    else if(Value->Sym->getName() == "__ImageBase")
                        Anchor = ImageBase;
                    if(Anchor)
                    {
                        const int64_t SignedTarget =
                            static_cast<int64_t>(*Anchor) + Value->Offset;
                        if(SignedTarget >= 0)
                        {
                            Target = static_cast<uint64_t>(SignedTarget);
                            Kind = Evidence::ExistingAddend;
                            NamingBase = Value->Sym;
                            NamingAddend = Value->Offset;
                        }
                    }
                }

                if(!Target)
                    continue;
                if(*Target >= ImageBase && *Target < ImageBase + 0x1000
                   && Module.findByteIntervalsOn(gtirb::Addr(*Target)).empty())
                {
                    ++HeaderRvas;
                    continue;
                }
                gtirb::Symbol *Symbol =
                    ExactSymbol(*Target, NamingBase, NamingAddend);
                if(!Symbol)
                {
                    ++Unresolved;
                    UnresolvedTargets.push_back(
                        {Source, *Target, Size, "SymAddrConst",
                         Value->Sym ? Value->Sym->getName() : "<null>",
                         Value->Offset});
                    continue;
                }
                if(Value->Sym == Symbol && Value->Offset == 0)
                    continue;
                Value->Sym = Symbol;
                Value->Offset = 0;
            }
            else if(auto *Value = std::get_if<gtirb::SymAddrAddr>(&Expression))
            {
                if(Size == 4 && Value->Scale == 1 && Value->Sym2
                   && Value->Sym2->getName() == "__ImageBase")
                {
                    const auto Raw = Reader.read(Source, 4);
                    if(Raw && *Raw <= UINT32_MAX
                       && ImageBase
                              <= std::numeric_limits<uint64_t>::max() - *Raw)
                    {
                        Target = ImageBase + *Raw;
                        Kind = Evidence::ImageRelative;
                        NamingBase = Value->Sym1;
                        if(Value->Sym1 && Value->Sym1->getAddress())
                            NamingAddend = static_cast<int64_t>(
                                *Target - static_cast<uint64_t>(
                                              *Value->Sym1->getAddress()));
                        else
                            NamingAddend = static_cast<int64_t>(*Raw);
                    }
                }
                else if(Value->Offset != 0 && Value->Scale != 0
                        && Value->Sym1 && Value->Sym1->getAddress())
                {
                    const int64_t SignedTarget =
                        static_cast<int64_t>(
                            static_cast<uint64_t>(*Value->Sym1->getAddress()))
                        + Value->Offset * Value->Scale;
                    if(SignedTarget >= 0)
                    {
                        Target = static_cast<uint64_t>(SignedTarget);
                        Kind = Evidence::ExistingAddend;
                        NamingBase = Value->Sym1;
                        NamingAddend = Value->Offset * Value->Scale;
                    }
                }

                if(!Target)
                    continue;
                if(*Target >= ImageBase && *Target < ImageBase + 0x1000
                   && Module.findByteIntervalsOn(gtirb::Addr(*Target)).empty())
                {
                    ++HeaderRvas;
                    continue;
                }
                gtirb::Symbol *Symbol =
                    ExactSymbol(*Target, NamingBase, NamingAddend);
                if(!Symbol)
                {
                    ++Unresolved;
                    UnresolvedTargets.push_back(
                        {Source, *Target, Size, "SymAddrAddr",
                         Value->Sym1 ? Value->Sym1->getName() : "<null>",
                         Value->Offset});
                    continue;
                }
                if(Value->Sym1 == Symbol && Value->Offset == 0)
                    continue;
                Value->Sym1 = Symbol;
                Value->Offset = 0;
            }
            else
            {
                continue;
            }

            switch(Kind)
            {
            case Evidence::ImageRelative:
                ++ImageRelative;
                break;
            case Evidence::PcRelative:
                ++PcRelative;
                break;
            case Evidence::ExistingAddend:
                ++ExistingAddends;
                break;
            case Evidence::None:
                break;
            }
            Pending.push_back(
                {&Interval, Offset, std::move(Expression)});
        }
    }

    auto *ImageRelativeAddends =
        Module.getAuxData<gtirb::schema::MasmImageRelativeAddends>();
    size_t RemovedMarkers = 0;
    for(const auto &[Interval, Offset] : InvalidByteExpressions)
    {
        Interval->removeSymbolicExpression(Offset);
        Sizes->erase(gtirb::Offset(Interval->getUUID(), Offset));
        if(ImageRelativeAddends)
            RemovedMarkers += ImageRelativeAddends->erase(
                gtirb::Offset(Interval->getUUID(), Offset));
    }
    for(const RecoveredRvaScalar &Item : RecoveredRvaScalars)
    {
        Item.Interval->removeSymbolicExpression(Item.ByteExpressionOffset);
        Sizes->erase(gtirb::Offset(Item.Interval->getUUID(),
                                   Item.ByteExpressionOffset));
        gtirb::Symbol *TargetSymbol = ExactSymbol(
            Item.Target, ImageBaseSymbol,
            static_cast<int64_t>(Item.Target - ImageBase));
        if(!TargetSymbol || !ImageBaseSymbol)
            throw std::runtime_error(
                "failed to materialize embedded PE64 RVA scalar target");
        Item.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
            Item.RvaOffset, 1, 0, TargetSymbol, ImageBaseSymbol,
            gtirb::SymAttributeSet{});
        (*Sizes)[gtirb::Offset(Item.Interval->getUUID(), Item.RvaOffset)] = 4;
    }
    for(const PendingExpression &Item : Pending)
    {
        Item.Interval->removeSymbolicExpression(Item.Offset);
        Item.Interval->addSymbolicExpression(Item.Offset, Item.Expression);
        if(ImageRelativeAddends)
            RemovedMarkers += ImageRelativeAddends->erase(
                gtirb::Offset(Item.Interval->getUUID(), Item.Offset));
    }

    std::cerr << "INFO: Materialized " << Pending.size()
              << " exact PE64 symbolic targets (image-relative "
              << ImageRelative << ", PC-relative " << PcRelative
              << ", existing addends " << ExistingAddends << "); created "
              << CreatedSymbols << " symbols, removed " << RemovedMarkers
              << " addend markers, removed "
              << InvalidByteExpressions.size()
              << " invalid NOP byte expressions, recovered "
              << RecoveredRvaScalars.size()
              << " embedded RVA scalars, retained " << HeaderRvas
              << " fixed header RVAs, unresolved " << Unresolved << "\n";

    const char *LedgerPath = std::getenv("DDISASM_EXACT_TARGET_LEDGER");
    if(LedgerPath && *LedgerPath && !UnresolvedTargets.empty())
    {
        std::set<uint64_t> Targets;
        for(const UnresolvedTarget &Item : UnresolvedTargets)
            Targets.insert(Item.Target);
        std::map<uint64_t, std::set<std::pair<uint64_t, uint64_t>>> Owners;
        if(auto *Relation = Program.getRelation("analyzer_code_block_owner"))
        {
            for(auto &Tuple : *Relation)
            {
                gtirb::Addr Address, Function;
                uint64_t Size;
                Tuple >> Address >> Size >> Function;
                const uint64_t Target = static_cast<uint64_t>(Address);
                if(Targets.count(Target) != 0)
                    Owners[Target].insert(
                        {Size, static_cast<uint64_t>(Function)});
            }
        }
        std::map<uint64_t, std::set<uint64_t>> Incoming;
        for(auto &Tuple : *Program.getRelation("analyzer_intra_code_edge"))
        {
            gtirb::Addr Source, TargetAddress;
            Tuple >> Source >> TargetAddress;
            const uint64_t Target = static_cast<uint64_t>(TargetAddress);
            if(Targets.count(Target) != 0)
                Incoming[Target].insert(static_cast<uint64_t>(Source));
        }

        std::ofstream Ledger(LedgerPath, std::ios::binary | std::ios::trunc);
        if(!Ledger)
            throw std::runtime_error("cannot open exact-target diagnostic ledger");
        Ledger << "source\ttarget\texpression_size\tkind\tbase_symbol\taddend"
                  "\tanalyzer_instruction_size\tanalyzer_owners\tincoming_sources"
                  "\tcode_at\tcode_on\tdata_at\tdata_on\treason\n";
        const auto Blocks = [](const auto &Range) {
            std::ostringstream Text;
            bool First = true;
            for(const auto &Block : Range)
            {
                if(!Block.getAddress())
                    continue;
                if(!First)
                    Text << ';';
                First = false;
                Text << std::hex << static_cast<uint64_t>(*Block.getAddress())
                     << ':' << Block.getSize();
            }
            return Text.str();
        };
        for(const UnresolvedTarget &Item : UnresolvedTargets)
        {
            const auto InstructionSize = AnalyzerInstructionSize(Item.Target);
            const std::string CodeAt =
                Blocks(Module.findCodeBlocksAt(gtirb::Addr(Item.Target)));
            const std::string CodeOn =
                Blocks(Module.findCodeBlocksOn(gtirb::Addr(Item.Target)));
            const std::string DataAt =
                Blocks(Module.findDataBlocksAt(gtirb::Addr(Item.Target)));
            const std::string DataOn =
                Blocks(Module.findDataBlocksOn(gtirb::Addr(Item.Target)));
            std::ostringstream OwnerText;
            bool First = true;
            for(const auto &[Size, Function] : Owners[Item.Target])
            {
                if(!First)
                    OwnerText << ';';
                First = false;
                OwnerText << std::hex << Size << ':' << Function;
            }
            std::ostringstream IncomingText;
            First = true;
            for(uint64_t Source : Incoming[Item.Target])
            {
                if(!First)
                    IncomingText << ';';
                First = false;
                IncomingText << std::hex << Source;
            }
            std::string Reason = "no_referent_anchor";
            if(InstructionSize && CodeAt.empty() && !DataOn.empty())
                Reason = "analyzer_instruction_data_only";
            else if(!InstructionSize && !CodeOn.empty())
                Reason = "unconfirmed_code_interior";
            else if(CodeAt.find(';') != std::string::npos
                    || DataAt.find(';') != std::string::npos)
                Reason = "ambiguous_exact_blocks";
            Ledger << std::hex << Item.Source << '\t' << Item.Target << std::dec
                   << '\t' << Item.Size << '\t' << Item.Kind << '\t'
                   << Item.BaseSymbol << '\t' << Item.Addend << '\t';
            if(InstructionSize)
                Ledger << *InstructionSize;
            Ledger << '\t' << OwnerText.str() << '\t' << IncomingText.str()
                   << '\t' << CodeAt << '\t' << CodeOn << '\t' << DataAt
                   << '\t' << DataOn << '\t' << Reason << '\n';
        }
        if(!Ledger)
            throw std::runtime_error("failed writing exact-target diagnostic ledger");
        std::cerr << "INFO: Wrote " << UnresolvedTargets.size()
                  << " exact-target unresolved records to " << LedgerPath << "\n";
    }
    cs_close(&DecodeHandle);
}

// MASM normalizes both `.L_<va>` and `$L_<va>` to `$L_<va>`.  Keeping both
// GTIRB symbols at one address therefore emits either a duplicated data label
// (`name name DWORD`) or both `name::` and `name PROC`.  Coalesce only exact,
// address-spelled local aliases.  Prefer a function-name symbol; otherwise
// prefer the native MASM `$L_` spelling, and redirect every symbolic
// expression before removing the redundant symbol.
void deduplicateMasmLocalSymbols(gtirb::Module &Module)
{
    using Key = std::pair<uint64_t, std::string>;
    std::map<Key, std::vector<gtirb::Symbol *>> Groups;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        const std::string Name = Symbol.getName();
        if(Name.size() <= 3
           || (Name.rfind(".L_", 0) != 0 && Name.rfind("$L_", 0) != 0)
           || !Symbol.getAddress() || Symbol.getAtEnd())
            continue;
        try
        {
            const std::string Spelling = Name.substr(3);
            size_t Consumed = 0;
            const uint64_t Spelled =
                std::stoull(Spelling, &Consumed, 16);
            if(Consumed != Spelling.size())
                continue;
            const uint64_t Address = static_cast<uint64_t>(*Symbol.getAddress());
            if(Spelled == Address)
                Groups[{Address, Name.substr(3)}].push_back(&Symbol);
        }
        catch(const std::exception &)
        {
        }
    }

    std::set<gtirb::UUID> FunctionNameSymbols;
    auto *FunctionNames = Module.getAuxData<gtirb::schema::FunctionNames>();
    if(FunctionNames)
        for(const auto &[Function, Symbol] : *FunctionNames)
            FunctionNameSymbols.insert(Symbol);

    std::map<gtirb::Symbol *, gtirb::Symbol *> Replacements;
    size_t CoalescedGroups = 0;
    for(auto &[GroupKey, Symbols] : Groups)
    {
        if(Symbols.size() < 2)
            continue;
        gtirb::Symbol *Canonical = nullptr;
        for(gtirb::Symbol *Symbol : Symbols)
        {
            if(FunctionNameSymbols.count(Symbol->getUUID()) != 0)
            {
                if(Canonical
                   && FunctionNameSymbols.count(Canonical->getUUID()) != 0)
                {
                    Canonical = nullptr;
                    break;
                }
                Canonical = Symbol;
            }
        }
        if(!Canonical)
        {
            auto It = std::find_if(Symbols.begin(), Symbols.end(), [](const auto *Symbol) {
                return Symbol->getName().rfind("$L_", 0) == 0;
            });
            if(It != Symbols.end())
                Canonical = *It;
        }
        if(!Canonical)
            Canonical = Symbols.front();

        const auto ReferentId = [](const gtirb::Symbol *Symbol)
            -> std::optional<gtirb::UUID> {
            if(const auto *Code = Symbol->getReferent<gtirb::CodeBlock>())
                return Code->getUUID();
            if(const auto *Data = Symbol->getReferent<gtirb::DataBlock>())
                return Data->getUUID();
            return std::nullopt;
        };
        const auto CanonicalReferent = ReferentId(Canonical);
        bool Compatible = true;
        for(gtirb::Symbol *Symbol : Symbols)
        {
            const auto Referent = ReferentId(Symbol);
            if(Referent && CanonicalReferent && Referent != CanonicalReferent)
            {
                Compatible = false;
                break;
            }
        }
        if(!Compatible)
            continue;

        for(gtirb::Symbol *Symbol : Symbols)
            if(Symbol != Canonical)
                Replacements.emplace(Symbol, Canonical);
        ++CoalescedGroups;
    }

    std::map<gtirb::DataBlock *, std::vector<gtirb::Symbol *>> DataAliases;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        auto *Data = Symbol.getReferent<gtirb::DataBlock>();
        if(!Data || !Data->getAddress() || Data->getSize() == 0
           || Symbol.getAtEnd() || !Symbol.getAddress()
           || *Symbol.getAddress() != *Data->getAddress())
            continue;
        DataAliases[Data].push_back(&Symbol);
    }
    for(auto &[Data, Symbols] : DataAliases)
    {
        gtirb::Symbol *Pd = nullptr;
        bool AmbiguousPd = false;
        for(gtirb::Symbol *Symbol : Symbols)
        {
            if(Symbol->getName().rfind("PD_", 0) != 0)
                continue;
            if(Pd && Pd != Symbol)
                AmbiguousPd = true;
            Pd = Symbol;
        }
        if(!Pd || AmbiguousPd)
            continue;

        size_t Added = 0;
        for(gtirb::Symbol *Symbol : Symbols)
        {
            const std::string Name = Symbol->getName();
            if(Symbol == Pd || FunctionNameSymbols.count(Symbol->getUUID()) != 0
               || (Name.rfind(".L_", 0) != 0 && Name.rfind("$L_", 0) != 0)
               || Replacements.count(Symbol) != 0)
                continue;
            Replacements.emplace(Symbol, Pd);
            ++Added;
        }
        if(Added != 0)
            ++CoalescedGroups;
    }
    if(Replacements.empty())
        return;

    struct PendingExpression
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        gtirb::SymbolicExpression Expression;
    };
    std::vector<PendingExpression> PendingExpressions;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        for(auto Element : Interval.symbolic_expressions())
        {
            gtirb::SymbolicExpression Expression =
                Element.getSymbolicExpression();
            bool Changed = false;
            if(auto *Value = std::get_if<gtirb::SymAddrConst>(&Expression))
            {
                if(auto It = Replacements.find(Value->Sym); It != Replacements.end())
                {
                    Value->Sym = It->second;
                    Changed = true;
                }
            }
            else if(auto *Value = std::get_if<gtirb::SymAddrAddr>(&Expression))
            {
                if(auto It = Replacements.find(Value->Sym1); It != Replacements.end())
                {
                    Value->Sym1 = It->second;
                    Changed = true;
                }
                if(auto It = Replacements.find(Value->Sym2); It != Replacements.end())
                {
                    Value->Sym2 = It->second;
                    Changed = true;
                }
            }
            if(Changed)
                PendingExpressions.push_back(
                    {&Interval, Element.getOffset(), std::move(Expression)});
        }
    }
    for(const PendingExpression &Pending : PendingExpressions)
    {
        Pending.Interval->removeSymbolicExpression(Pending.Offset);
        Pending.Interval->addSymbolicExpression(Pending.Offset,
                                                Pending.Expression);
    }

    std::map<gtirb::UUID, gtirb::UUID> ReplacementIds;
    for(const auto &[Duplicate, Canonical] : Replacements)
        ReplacementIds.emplace(Duplicate->getUUID(), Canonical->getUUID());
    const auto ReplacementUuid = [&](gtirb::UUID Value) {
        if(auto It = ReplacementIds.find(Value); It != ReplacementIds.end())
            return It->second;
        return Value;
    };
    if(FunctionNames)
        for(auto &[Function, Symbol] : *FunctionNames)
            Symbol = ReplacementUuid(Symbol);

    const auto ReplaceUuidSet = [&](auto *Values) {
        if(!Values)
            return;
        using Set = std::decay_t<decltype(*Values)>;
        Set Rewritten;
        for(const gtirb::UUID &Value : *Values)
            Rewritten.insert(ReplacementUuid(Value));
        *Values = std::move(Rewritten);
    };
    ReplaceUuidSet(Module.getAuxData<gtirb::schema::MasmPCEquates>());
    ReplaceUuidSet(Module.getAuxData<gtirb::schema::MasmByteLabels>());
    ReplaceUuidSet(Module.getAuxData<gtirb::schema::MasmInlineDataSymbols>());
    ReplaceUuidSet(Module.getAuxData<gtirb::schema::MasmInlineDBSymbols>());
    ReplaceUuidSet(Module.getAuxData<gtirb::schema::MasmInlineCodeSymbols>());
    ReplaceUuidSet(Module.getAuxData<gtirb::schema::PeSafeExceptionHandlers>());

    const auto ReplaceUuidMap = [&](auto *Values) {
        if(!Values)
            return;
        using Map = std::decay_t<decltype(*Values)>;
        Map Rewritten;
        for(const auto &[Key, Value] : *Values)
            Rewritten.emplace(ReplacementUuid(Key), ReplacementUuid(Value));
        *Values = std::move(Rewritten);
    };
    ReplaceUuidMap(Module.getAuxData<gtirb::schema::SymbolForwarding>());
    ReplaceUuidMap(Module.getAuxData<gtirb::schema::MasmAddressAliases>());
    ReplaceUuidMap(Module.getAuxData<gtirb::schema::MasmPCRelativeAliases>());

    if(auto *Offsets = Module.getAuxData<gtirb::schema::MasmPCRelativeOffsets>())
    {
        gtirb::schema::MasmPCRelativeOffsets::Type Rewritten;
        for(const auto &[Symbol, Offset] : *Offsets)
            Rewritten.emplace(ReplacementUuid(Symbol), Offset);
        *Offsets = std::move(Rewritten);
    }

    for(const auto &[Duplicate, Canonical] : Replacements)
        Module.removeSymbol(Duplicate);

    std::cerr << "INFO: Coalesced " << Replacements.size()
              << " MASM-conflicting local symbols in " << CoalescedGroups
              << " address groups; rewrote " << PendingExpressions.size()
              << " symbolic expressions\n";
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

void buildCFG(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program)
{
    auto &Cfg = Module.getIR()->getCFG();
    std::optional<gtirb::Addr> LastSourceAddress;
    const gtirb::CodeBlock *LastSourceBlock = nullptr;
    auto FindSourceBlock = [&](gtirb::Addr Address) -> const gtirb::CodeBlock * {
        if(!LastSourceAddress || *LastSourceAddress != Address)
        {
            LastSourceAddress = Address;
            auto Blocks = Module.findCodeBlocksOn(Address);
            LastSourceBlock = Blocks.empty() ? nullptr : &*Blocks.begin();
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
void disassembleModule(gtirb::Context &Context, gtirb::Module &Module,
                       souffle::SouffleProgram &Program, bool SelfDiagnose)
{
    TransformStageTimer TotalTimer("disassembleModule");
    runTransformStage("removeSectionSymbols", [&] { removeSectionSymbols(Context, Module); });
    runTransformStage("removeEntryPoint", [&] { removeEntryPoint(Module); });
    runTransformStage("removePreviousModuleContent", [&] { removePreviousModuleContent(Module); });
    runTransformStage("buildInferredSymbols",
                      [&] { buildInferredSymbols(Context, Module, Program); });
    purgeRelations(Program, {"inferred_symbol", "abi_intrinsic"});
    runTransformStage("buildSymbolForwarding",
                      [&] { buildSymbolForwarding(Context, Module, Program); });
    purgeRelations(Program, {"copy_relocated_symbol"});
    purgeRelations(Program, {"refined_block"});
    runTransformStage("buildCodeBlocks", [&] { buildCodeBlocks(Context, Module, Program); });
    purgeRelations(Program, {"block_information"});
    runTransformStage("buildDataBlocks", [&] { buildDataBlocks(Context, Module, Program); });
    runTransformStage("repairPeX64CanonicalUnwindMetadata", [&] {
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
                      << ", skipped encoding=" << Stats.SkippedEncoding << '\n';
        }
    });
    purgeRelations(Program,
                    {"analyzer_image_base_offset_symbolic_expr",
                     "analyzer_ida_inline_rva_predecessor_symbolic_expr",
                     "analyzer_pe_metadata_image_base_offset_symbolic_expr",
                     "analyzer_optional_pe_image_base_offset_symbolic_expr",
                     "analyzer_ida_inline_rva_symbolic_expression",
                     "analyzer_rtti_image_base_offset_fallback",
                     "analyzer_dir64_defined_data_symbolic_expr",
                     "pe_runtime_function_symbolic_expr",
                     "analyzer_delay_import_absolute_symbolic_expr", "pe_ia32_tls_symbolic_expr",
                     "pe_throw_call_root", "string", "symbol_special_encoding", "data_object_boundary",
                     "initialized_data_segment", "bss_data", "bss_section"});
    runTransformStage("buildAlignments", [&] { buildAlignments(Module, Program); });
    purgeRelations(Program, {"alignment"});
    runTransformStage("buildCodeSymbolicInformation",
                      [&] { buildCodeSymbolicInformation(Module, Program); });
    purgeRelations(Program,
                   {"code_in_refined_block", "symbolic_expr",
                    "symbolic_expr_symbol_minus_symbol", "symbolic_expr_attribute", "op_immediate",
                    "op_indirect", "instruction"});
    runTransformStage("retypeDelphiMetadataBlocks",
                      [&] { retypeDelphiMetadataBlocks(Context, Module, Program); });
    runTransformStage("recoverAnalyzerStrongFlowBlocks",
                      [&] { recoverAnalyzerStrongFlowBlocks(Context, Module, Program); });
    runTransformStage("recoverAnalyzerMissingFunctions",
                      [&] { recoverAnalyzerMissingFunctions(Context, Module, Program); });
    runTransformStage("recoverAnalyzerCodeDataIslands",
                      [&] { recoverAnalyzerCodeDataIslands(Context, Module, Program); });
    runTransformStage("recoverAnalyzerConsensusDataRuns",
                      [&] { recoverAnalyzerConsensusDataRuns(Context, Module, Program); });
    runTransformStage("recoverAnalyzerFunctionFallthroughBlocks",
                      [&] { recoverAnalyzerFunctionFallthroughBlocks(Context, Module, Program); });
    runTransformStage("recoverAnalyzerUd2Blocks",
                      [&] { recoverAnalyzerUd2Blocks(Context, Module, Program); });
    runTransformStage("recoverIdaCallFallthroughResynchronizations",
                      [&] { recoverIdaCallFallthroughResynchronizations(Context, Module, Program); });
    runTransformStage("recoverIdaRel32TerminatedCodeBlocks",
                      [&] { recoverIdaRel32TerminatedCodeBlocks(Context, Module, Program); });
    runTransformStage("materializeExactPeUnwindBoundaryAnchors",
                      [&] {
                          materializeExactPeUnwindBoundaryAnchors(
                              Context, Module);
                      });
    runTransformStage("recoverPartiallyCoveredRvaTables",
                      [&] { recoverPartiallyCoveredRvaTables(Context, Module); });
    runTransformStage("recoverValidatedInlineRvaTableData",
                      [&] {
                          recoverValidatedInlineRvaTableData(
                              Context, Module, Program);
                      });
    runTransformStage("recoverAnalyzerConditionalBranchTargetBlocks",
                      [&] {
                          recoverAnalyzerMissingFunctions(
                              Context, Module, Program, true);
                      });
    std::vector<std::pair<gtirb::Addr, gtirb::Addr>> ExactTargetCodeSplits;
    runTransformStage("materializeExactPeSymbolicTargets",
                      [&] {
                          materializeExactPeSymbolicTargets(
                              Context, Module, Program,
                              ExactTargetCodeSplits);
                      });
    runTransformStage("buildCfiDirectives", [&] { buildCfiDirectives(Module, Program); });
    // Do not preserve PE SafeSEH as linker-generated symbols.  The MASM
    // printer represents a non-empty table with .SAFESEH directives plus
    // ___safe_se_handler_{table,count} externals, which only exist when the
    // caller enables /SAFESEH.  Keeping this AuxData therefore makes otherwise
    // layout-free assembly depend on an out-of-band linker switch.  Omitting
    // it produces the same empty SafeSEH policy as the reassemblable PE
    // references and keeps the generated assembly self-contained.
    runTransformStage("expandSymbolForwarding", [&] { expandSymbolForwarding(Module, Program); });
    purgeRelations(Program, {"got_reference"});
    runTransformStage("buildFunctions",
                      [&] {
                          buildFunctions(
                              Module, Program, ExactTargetCodeSplits);
                      });
    // This should be done after creating all the symbols.
    runTransformStage("connectSymbolsToBlocks",
                      [&] { connectSymbolsToBlocks(Context, Module, Program); });
    runTransformStage("recoverAnalyzerX64PcRelativeOperands",
                      [&] {
                          recoverAnalyzerX64PcRelativeOperands(
                              Context, Module, Program);
                      });
    runTransformStage("recoverAnalyzerTrailingBssOperands",
                      [&] { recoverAnalyzerTrailingBssOperands(Module, Program); });
    runTransformStage("repairMismatchedPeHighlowExpressions",
                      [&] { repairMismatchedPeHighlowExpressions(Module); });
    runTransformStage("narrowPeX64ZeroExtendedImageRelativeExpressions",
                      [&] {
                          narrowPeX64ZeroExtendedImageRelativeExpressions(
                              Module);
                      });
    runTransformStage("removeUnrelocatedWritableDataExpressions",
                      [&] { removeUnrelocatedWritableDataExpressions(Module); });
    // Analyzer-confirmed E8/E9 operands are PC-relative and therefore do not
    // carry PE HIGHLOW relocations.  Restore them only after pruning plain
    // absolute expressions from data blocks, otherwise the pruning pass can
    // erase a valid rel32 expression it has no relocation-based way to
    // distinguish from an absolute pointer.
    runTransformStage("recoverAnalyzerRel32Operands",
                      [&] { recoverAnalyzerRel32Operands(Context, Module, Program); });
    // These functions should not create additional symbols.
    runTransformStage("buildCFG",
                      [&] {
                          buildCFG(Context, Module, Program);
                      });
    runTransformStage("recoverValidatedIdaCollapsedFunctions",
                      [&] { recoverValidatedIdaCollapsedFunctions(Context, Module, Program); });
    runTransformStage("buildPadding", [&] { buildPadding(Module, Program); });
    runTransformStage("buildComments", [&] { buildComments(Module, Program, SelfDiagnose); });
    runTransformStage("buildDynamicAuxdata", [&] { buildDynamicAuxdata(Module); });
    runTransformStage("updateEntryPoint", [&] { updateEntryPoint(Module, Program); });
    runTransformStage("removeSymbolVersionsFromNames",
                      [&] { removeSymbolVersionsFromNames(Module); });
    runTransformStage("deduplicateMasmLocalSymbols",
                      [&] { deduplicateMasmLocalSymbols(Module); });
    runTransformStage("buildArchInfo", [&] { buildArchInfo(Module, Program); });
    if(Module.getISA() == gtirb::ISA::ARM)
    {
        runTransformStage("shiftThumbBlocks", [&] { shiftThumbBlocks(Module); });
    }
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
