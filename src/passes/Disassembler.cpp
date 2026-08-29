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
#include <boost/uuid/uuid_io.hpp>
#include <capstone/capstone.h>
#include <cctype>
#include <chrono>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <initializer_list>
#include <iostream>
#include <iterator>
#include <list>
#include <numeric>
#include <optional>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <type_traits>
#include <utility>
#if defined(_WIN32)
#include <windows.h>
#endif

#include "../AuxDataSchema.h"
#include "../gtirb-decoder/Relations.h"
#include "ExactTargetAtomicPlan.h"
#include "ExactTargetPlanner.h"
#include "PcRelativeAtomicPlan.h"
#include "PcRelativePreflight.h"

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
    try
    {
        std::forward<Function>(Fn)();
    }
    catch(const std::exception &Error)
    {
        std::cerr << "TRANSFORM_STAGE_ERROR " << Name << ": "
                  << Error.what() << "\n";
#if defined(_WIN32)
        void *Frames[32]{};
        const USHORT Count = CaptureStackBackTrace(0, 32, Frames, nullptr);
        std::cerr << "TRANSFORM_STAGE_STACK " << Name;
        for(USHORT Index = 0; Index < Count; ++Index)
            std::cerr << " " << Frames[Index];
        std::cerr << "\n";
#endif
        std::cerr.flush();
        throw;
    }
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
// Returns null when no such symbol exists; callers that require the symbol
// must report the missing evidence in their aggregate preflight.
gtirb::Symbol *findFirstSymbol(gtirb::Module &Module, std::string Name, bool findGlobal = false)
{
    auto Found = Module.findSymbols(Name);
    if(Found.begin() == Found.end())
    {
        std::cerr << "Missing symbol: " << Name << std::endl;
        return nullptr;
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

std::optional<uint64_t> effectiveSymbolAddress(
    const gtirb::Module &Module, const gtirb::Symbol &Symbol)
{
    if(Symbol.getAddress())
        return static_cast<uint64_t>(*Symbol.getAddress());
    if(Module.getFileFormat() == gtirb::FileFormat::PE
       && Symbol.getReferent<gtirb::ProxyBlock>()
       && (Symbol.getName() == "__ImageBase"
           || Symbol.getName() == "___ImageBase"))
        return static_cast<uint64_t>(Module.getPreferredAddr());
    return std::nullopt;
}

void rebindSymbolAliases(
    gtirb::Module &Module,
    const std::map<gtirb::Symbol *, gtirb::Symbol *> &Aliases)
{
    struct PendingExpression
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        gtirb::SymbolicExpression Expression;
    };
    std::vector<PendingExpression> Pending;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
        for(auto Element : Interval.symbolic_expressions())
        {
            gtirb::SymbolicExpression Expression =
                Element.getSymbolicExpression();
            bool Changed = false;
            if(auto *Value = std::get_if<gtirb::SymAddrConst>(&Expression))
            {
                if(auto Alias = Aliases.find(Value->Sym);
                   Alias != Aliases.end())
                {
                    Value->Sym = Alias->second;
                    Changed = true;
                }
            }
            else if(auto *Value =
                        std::get_if<gtirb::SymAddrAddr>(&Expression))
            {
                if(auto Alias = Aliases.find(Value->Sym1);
                   Alias != Aliases.end())
                {
                    Value->Sym1 = Alias->second;
                    Changed = true;
                }
                if(auto Alias = Aliases.find(Value->Sym2);
                   Alias != Aliases.end())
                {
                    Value->Sym2 = Alias->second;
                    Changed = true;
                }
            }
            if(Changed)
                Pending.push_back(
                    {&Interval, Element.getOffset(), std::move(Expression)});
        }
    for(const PendingExpression &Item : Pending)
    {
        Item.Interval->removeSymbolicExpression(Item.Offset);
        Item.Interval->addSymbolicExpression(Item.Offset, Item.Expression);
    }
    if(auto *Forwarding =
           Module.getAuxData<gtirb::schema::SymbolForwarding>())
    {
        gtirb::schema::SymbolForwarding::Type Rewritten;
        for(const auto &[Source, Destination] : *Forwarding)
        {
            gtirb::UUID NewSource = Source;
            gtirb::UUID NewDestination = Destination;
            for(const auto &[Alias, Replacement] : Aliases)
            {
                if(NewSource == Alias->getUUID())
                    NewSource = Replacement->getUUID();
                if(NewDestination == Alias->getUUID())
                    NewDestination = Replacement->getUUID();
            }
            if(NewSource == NewDestination)
                continue;
            auto [It, Inserted] = Rewritten.emplace(
                NewSource, NewDestination);
            if(!Inserted && It->second != NewDestination)
                throw std::runtime_error(
                    "symbol alias SymbolForwarding conflict");
        }
        *Forwarding = std::move(Rewritten);
    }
}

void canonicalizePeImageBaseSymbol(
    gtirb::Context &Context, gtirb::Module &Module)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE)
        return;
    const std::string Name = Module.getISA() == gtirb::ISA::IA32
        ? "___ImageBase" : "__ImageBase";
    const uint64_t ImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    std::vector<gtirb::Symbol *> Symbols;
    for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
    {
        const std::optional<uint64_t> Address =
            effectiveSymbolAddress(Module, Symbol);
        if(!Address || *Address != ImageBase)
            throw std::runtime_error(
                "PE ImageBase symbol has conflicting semantic address");
        Symbols.push_back(&Symbol);
    }
    std::sort(
        Symbols.begin(), Symbols.end(),
        [](const gtirb::Symbol *Left, const gtirb::Symbol *Right) {
            return Left->getUUID() < Right->getUUID();
        });
    gtirb::Symbol *Canonical = nullptr;
    if(Symbols.empty())
        Canonical = Module.addSymbol(Context, Name);
    else
        Canonical = Symbols.front();
    if(!Canonical->getReferent<gtirb::ProxyBlock>())
    {
        if(!Module.removeSymbol(Canonical))
            throw std::runtime_error(
                "failed to detach canonical PE ImageBase symbol");
        Canonical->setReferent(Module.addProxyBlock(Context));
        Canonical->setAtEnd(false);
        Module.addSymbol(Canonical);
    }
    std::map<gtirb::Symbol *, gtirb::Symbol *> Aliases;
    for(size_t Index = 1; Index < Symbols.size(); ++Index)
        Aliases.emplace(Symbols[Index], Canonical);
    rebindSymbolAliases(Module, Aliases);
    for(const auto &[Alias, Replacement] : Aliases)
    {
        (void)Replacement;
        if(!Module.removeSymbol(Alias))
            throw std::runtime_error(
                "failed to remove duplicate PE ImageBase symbol");
    }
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
    for(auto &Tuple : *Program.getRelation("analyzer_pcrel_intra_code_edge"))
    {
        gtirb::Addr Source, Target;
        uint64_t Size;
        Tuple >> Source >> Size >> Target;
        (void)Size;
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
                                          souffle::SouffleProgram &Program,
                                           std::vector<std::pair<gtirb::Addr,
                                                                 gtirb::Addr>>
                                               &AnalyzerOwnedBlocks,
                                           std::vector<gtirb::Addr>
                                               &AnalyzerOwnerlessBlocks,
                                          std::vector<
                                              ddisasm::exact_target::PlannedFunctionEntry>
                                              &PlannedAnalyzerFunctions,
                                          std::map<
                                              ddisasm::exact_target::StableId,
                                              gtirb::Symbol *>
                                              &PlannedAnalyzerFunctionSymbols)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;

    souffle::Relation *Relation = Program.getRelation("analyzer_pcrel_operand_final");
    if(!Relation)
        return;
    souffle::Relation *ConditionalRelation =
        Program.getRelation("analyzer_conditional_branch");
    souffle::Relation *SummaryRelation =
        Program.getRelation("analyzer_pcrel_input_summary");
    if(ddisasm::pcrel::shouldSkipEmptyInput(
           Relation->size(), ConditionalRelation ? ConditionalRelation->size() : 0,
           SummaryRelation ? SummaryRelation->size() : 0))
        return;
    if(!ConditionalRelation)
        throw std::runtime_error("missing analyzer_conditional_branch relation");

    ModuleByteReader Reader(Module);
    struct ConditionalFact
    {
        uint64_t Instruction;
        uint64_t InstructionSize;
        uint64_t Width;
        uint64_t Target;
        uint64_t Opcode;
        uint64_t Owner;
    };
    struct FactFailure
    {
        uint64_t Instruction;
        uint64_t InstructionSize;
        uint64_t Operand;
        uint64_t Width;
        uint64_t Target;
        std::optional<uint64_t> Owner;
        std::string FailureClass;
    };
    std::vector<FactFailure> FactFailures;
    std::optional<std::tuple<uint64_t, uint64_t, uint64_t>> InputSummary;
    if(SummaryRelation)
    {
        for(auto &Tuple : *SummaryRelation)
        {
            uint64_t PcRelCount, ConditionalCount, JneCount;
            Tuple >> PcRelCount >> ConditionalCount >> JneCount;
            if(InputSummary)
                FactFailures.push_back(
                    {0, 0, 0, 0, 0, std::nullopt,
                     "ambiguous_pcrel_input_summary"});
            else
                InputSummary =
                    std::make_tuple(PcRelCount, ConditionalCount, JneCount);
        }
    }
    if(!InputSummary)
        FactFailures.push_back(
            {0, 0, 0, 0, 0, std::nullopt,
             "missing_pcrel_input_summary"});
    std::map<uint64_t, ConditionalFact> ConditionalFacts;
    for(auto &Tuple : *ConditionalRelation)
    {
        gtirb::Addr InstructionAddress, OperandAddress, TargetAddress, OwnerAddress;
        uint64_t InstructionSize, Width, Opcode;
        Tuple >> InstructionAddress >> InstructionSize >> OperandAddress >> Width
              >> TargetAddress >> Opcode >> OwnerAddress;
        ConditionalFact Fact{
            static_cast<uint64_t>(InstructionAddress), InstructionSize, Width,
            static_cast<uint64_t>(TargetAddress), Opcode,
            static_cast<uint64_t>(OwnerAddress)};
        const uint64_t Operand = static_cast<uint64_t>(OperandAddress);
        auto [It, Inserted] = ConditionalFacts.emplace(Operand, Fact);
        if(!Inserted
           && std::tie(It->second.Instruction, It->second.InstructionSize,
                       It->second.Width, It->second.Target, It->second.Opcode,
                       It->second.Owner)
                  != std::tie(Fact.Instruction, Fact.InstructionSize, Fact.Width,
                              Fact.Target, Fact.Opcode, Fact.Owner))
            FactFailures.push_back(
                {Fact.Instruction, Fact.InstructionSize, Operand, Fact.Width,
                 Fact.Target,
                 Fact.Owner == 0 ? std::nullopt
                                 : std::optional<uint64_t>(Fact.Owner),
                 "ambiguous_analyzer_conditional_fact"});
    }
    std::set<uint64_t> CandidateInstructions;
    std::set<uint64_t> CandidateTargets;
    std::set<uint64_t> RelevantBoundaryAddresses;
    std::map<uint64_t, uint64_t> ConditionalOperandTargets;
    std::set<uint64_t> JneOperands;
    struct PcRelativeFact
    {
        uint64_t Target;
        uint64_t Instruction;
        uint64_t InstructionSize;
    };
    std::map<std::pair<uint64_t, std::string>, PcRelativeFact>
        UniquePcRelativeFacts;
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
        const std::pair<uint64_t, std::string> FactKey{Operand, Kind};
        PcRelativeFact PcRelFact{Target, Instruction, InstructionSize};
        auto [PcRelIt, PcRelInserted] =
            UniquePcRelativeFacts.emplace(FactKey, PcRelFact);
        if(!PcRelInserted
           && ddisasm::pcrel::pcRelativeFactsConflict(
               PcRelIt->second.Target, PcRelIt->second.Instruction,
               PcRelIt->second.InstructionSize, Target, Instruction,
               InstructionSize))
            FactFailures.push_back(
                {Instruction, InstructionSize, Operand,
                 Kind == "jcc8" ? 1u : 4u, Target, std::nullopt,
                 "ambiguous_pcrel_operand"});
        CandidateInstructions.insert(Instruction);
        CandidateTargets.insert(Target);
        RelevantBoundaryAddresses.insert(Instruction);
        RelevantBoundaryAddresses.insert(Instruction + InstructionSize);
        RelevantBoundaryAddresses.insert(Target);
        if(Kind == "jcc8" || Kind == "jcc32")
        {
            auto Fact = ConditionalFacts.find(Operand);
            const uint64_t ExpectedWidth = Kind == "jcc8" ? 1 : 4;
            if(Fact == ConditionalFacts.end()
               || Fact->second.Instruction != Instruction
               || Fact->second.InstructionSize != InstructionSize
               || Fact->second.Width != ExpectedWidth
               || Fact->second.Target != Target)
            {
                FactFailures.push_back(
                    {Instruction, InstructionSize, Operand, ExpectedWidth,
                     Target, std::nullopt,
                     "conditional_fact_pcrel_mismatch"});
            }
            auto [It, Inserted] = ConditionalOperandTargets.emplace(Operand, Target);
            if(!Inserted && It->second != Target)
                FactFailures.push_back(
                    {Instruction, InstructionSize, Operand, ExpectedWidth,
                     Target, std::nullopt,
                     "ambiguous_conditional_operand_target"});
            if(Fact != ConditionalFacts.end()
               && ((ExpectedWidth == 1 && Fact->second.Opcode == 0x75)
                   || (ExpectedWidth == 4 && Fact->second.Opcode == 0x85)))
                JneOperands.insert(Operand);
        }
    }
    // Exact symbols can become right-start (non-AtEnd) or left-end (AtEnd)
    // partition boundaries in an analyzer repair union. Seed both forms before
    // scanning the retained exact-instruction relation so a symbol inside an
    // instruction is detected fail-closed.
    for(const gtirb::Symbol &Symbol : Module.symbols())
    {
        if(Symbol.getAddress())
            RelevantBoundaryAddresses.insert(
                static_cast<uint64_t>(*Symbol.getAddress()));
    }
    const std::vector<uint64_t> BoundarySeeds(
        RelevantBoundaryAddresses.begin(), RelevantBoundaryAddresses.end());
    for(uint64_t Address : BoundarySeeds)
    {
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            RelevantBoundaryAddresses.insert(Begin);
            RelevantBoundaryAddresses.insert(Begin + Block.getSize());
        }
    }
    auto ContainsRelevantBoundary = [&](uint64_t Address, uint64_t Size) {
        if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
            return false;
        auto It = RelevantBoundaryAddresses.lower_bound(Address);
        return It != RelevantBoundaryAddresses.end() && *It < Address + Size;
    };
    if(InputSummary)
    {
        const auto [ExpectedPcRel, ExpectedConditional, ExpectedJne] =
            *InputSummary;
        if(ExpectedPcRel != Relation->size())
            FactFailures.push_back(
                {0, 0, 0, 0, 0, std::nullopt,
                 "pcrel_input_relation_count_mismatch:" +
                     std::to_string(ExpectedPcRel) + ":" +
                     std::to_string(Relation->size())});
        if(ExpectedConditional != ConditionalFacts.size())
            FactFailures.push_back(
                {0, 0, 0, 0, 0, std::nullopt,
                 "conditional_input_relation_count_mismatch:" +
                     std::to_string(ExpectedConditional) + ":" +
                     std::to_string(ConditionalFacts.size())});
        if(ExpectedJne != JneOperands.size())
            FactFailures.push_back(
                {0, 0, 0, 0, 0, std::nullopt,
                 "jne_input_relation_count_mismatch:" +
                     std::to_string(ExpectedJne) + ":" +
                     std::to_string(JneOperands.size())});
    }
    for(const auto &[Operand, Fact] : ConditionalFacts)
    {
        if(ConditionalOperandTargets.count(Operand) == 0)
            FactFailures.push_back(
                {Fact.Instruction, Fact.InstructionSize, Operand, Fact.Width,
                 Fact.Target,
                 Fact.Owner == 0 ? std::nullopt
                                 : std::optional<uint64_t>(Fact.Owner),
                 "conditional_fact_missing_from_pcrel"});
    }
    std::map<uint64_t, uint64_t> AnalyzerInstructionExtentSizes;
    std::set<uint64_t> ConflictingAnalyzerInstructionExtents;
    if(souffle::Relation *InstructionExtents =
           Program.getRelation("analyzer_instruction_extent"))
        for(auto &Tuple : *InstructionExtents)
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Value = static_cast<uint64_t>(Address);
            if(Size == 0 || CandidateTargets.count(Value) == 0)
                continue;
            auto [It, Inserted] =
                AnalyzerInstructionExtentSizes.emplace(Value, Size);
            if(!Inserted && It->second != Size)
                ConflictingAnalyzerInstructionExtents.insert(Value);
        }
    for(uint64_t Address : ConflictingAnalyzerInstructionExtents)
        AnalyzerInstructionExtentSizes.erase(Address);
    std::map<uint64_t, uint64_t> PcRelTargetInstructionSizes;
    std::set<uint64_t> ConflictingPcRelTargetInstructionSizes;
    if(souffle::Relation *TargetInstructions =
           Program.getRelation("analyzer_pcrel_target_instruction"))
        for(auto &Tuple : *TargetInstructions)
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Value = static_cast<uint64_t>(Address);
            if(Size == 0)
                continue;
            auto [It, Inserted] =
                PcRelTargetInstructionSizes.emplace(Value, Size);
            if(!Inserted && It->second != Size)
                ConflictingPcRelTargetInstructionSizes.insert(Value);
        }

    std::map<uint64_t, uint64_t> ExactInstructionSizes;
    std::set<uint64_t> AmbiguousExactInstructions;
    if(souffle::Relation *ExactInstructions =
           Program.getRelation("analyzer_pcrel_exact_instruction"))
    {
        for(auto &Tuple : *ExactInstructions)
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Value = static_cast<uint64_t>(Address);
            if(Size == 0
               || (RelevantBoundaryAddresses.count(Value) == 0
                   && !ContainsRelevantBoundary(Value, Size)))
                continue;
            RelevantBoundaryAddresses.insert(Value);
            RelevantBoundaryAddresses.insert(Value + Size);
            auto [It, Inserted] = ExactInstructionSizes.emplace(Value, Size);
            if(!Inserted && It->second != Size)
                AmbiguousExactInstructions.insert(Value);
        }
    }
    if(souffle::Relation *AllExactInstructions =
           Program.getRelation("analyzer_exact_instruction"))
    {
        for(auto &Tuple : *AllExactInstructions)
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Value = static_cast<uint64_t>(Address);
            if(Size == 0
               || (RelevantBoundaryAddresses.count(Value) == 0
                   && !ContainsRelevantBoundary(Value, Size)))
                continue;
            RelevantBoundaryAddresses.insert(Value);
            RelevantBoundaryAddresses.insert(Value + Size);
            auto [It, Inserted] = ExactInstructionSizes.emplace(Value, Size);
            if(!Inserted && It->second != Size)
                AmbiguousExactInstructions.insert(Value);
        }
    }
    for(uint64_t Address : AmbiguousExactInstructions)
        ExactInstructionSizes.erase(Address);

    std::map<uint64_t, uint64_t> InstructionOwners;
    std::set<uint64_t> AmbiguousInstructionOwners;
    std::map<uint64_t, uint64_t> TargetInstructionOwnerSizes;
    std::set<uint64_t> ConflictingTargetInstructionOwnerSizes;
    std::map<uint64_t, uint64_t> AnalyzerSelfInstructionSizes;
    std::set<uint64_t> AmbiguousSelfInstructionSizes;
    if(souffle::Relation *Owners =
           Program.getRelation("analyzer_instruction_owner"))
    {
        for(auto &Tuple : *Owners)
        {
            gtirb::Addr Address, Function;
            uint64_t Size;
            Tuple >> Address >> Size >> Function;
            const uint64_t Value = static_cast<uint64_t>(Address);
            const uint64_t Owner = static_cast<uint64_t>(Function);
            if(CandidateTargets.count(Value) != 0 && Size != 0)
            {
                auto [TargetSize, Inserted] =
                    TargetInstructionOwnerSizes.emplace(Value, Size);
                if(!Inserted && TargetSize->second != Size)
                    ConflictingTargetInstructionOwnerSizes.insert(Value);
            }
            if(Size != 0 && Value == Owner)
            {
                auto [Self, Inserted] =
                    AnalyzerSelfInstructionSizes.emplace(Value, Size);
                if(!Inserted && Self->second != Size)
                    AmbiguousSelfInstructionSizes.insert(Value);
            }
            if(RelevantBoundaryAddresses.count(Value) == 0
               && !ContainsRelevantBoundary(Value, Size))
                continue;
            RelevantBoundaryAddresses.insert(Value);
            RelevantBoundaryAddresses.insert(Value + Size);
            auto [It, Inserted] = InstructionOwners.emplace(
                Value, static_cast<uint64_t>(Function));
            if(!Inserted && It->second != static_cast<uint64_t>(Function))
                AmbiguousInstructionOwners.insert(Value);
            auto Exact = ExactInstructionSizes.find(Value);
            if(Exact == ExactInstructionSizes.end())
                ExactInstructionSizes.emplace(Value, Size);
            else if(Exact->second != Size)
                AmbiguousExactInstructions.insert(Value);
        }
    }
    auto DecodeOriginalInstructionSize = [&](uint64_t Address)
        -> std::optional<uint64_t> {
        std::array<uint8_t, 15> Bytes{};
        size_t Available = 0;
        for(; Available < Bytes.size(); ++Available)
        {
            const auto Byte = Reader.read(Address + Available, 1);
            if(!Byte)
                break;
            Bytes[Available] = static_cast<uint8_t>(*Byte);
        }
        if(Available == 0)
            return std::nullopt;
        csh Handle = 0;
        if(cs_open(CS_ARCH_X86, CS_MODE_64, &Handle) != CS_ERR_OK)
            return std::nullopt;
        cs_insn *Instruction = nullptr;
        const size_t Count = cs_disasm(
            Handle, Bytes.data(), Available, Address, 1, &Instruction);
        std::optional<uint64_t> Result;
        if(Count == 1 && Instruction && Instruction->address == Address
           && Instruction->size != 0)
            Result = Instruction->size;
        if(Instruction)
            cs_free(Instruction, Count);
        cs_close(&Handle);
        return Result;
    };
    for(const auto &[Address, Size] : PcRelTargetInstructionSizes)
    {
        const auto OwnerSize = TargetInstructionOwnerSizes.find(Address);
        const bool Conflicting =
            ConflictingPcRelTargetInstructionSizes.count(Address) != 0
            || ConflictingTargetInstructionOwnerSizes.count(Address) != 0
            || (OwnerSize != TargetInstructionOwnerSizes.end()
                && OwnerSize->second != Size);
        if(Conflicting)
        {
            AmbiguousExactInstructions.insert(Address);
            FactFailures.push_back(
                {Address, Size, 0, 0, Address, std::nullopt,
                 "target_instruction_provenance_size_conflict"});
        }
    }
    for(uint64_t Address : AmbiguousInstructionOwners)
        InstructionOwners.erase(Address);
    for(uint64_t Address : AmbiguousSelfInstructionSizes)
        AnalyzerSelfInstructionSizes.erase(Address);
    for(uint64_t Address : AmbiguousExactInstructions)
        ExactInstructionSizes.erase(Address);
    std::set<uint64_t> AnalyzerInstructionBoundaries;
    for(const auto &[Address, Size] : ExactInstructionSizes)
    {
        AnalyzerInstructionBoundaries.insert(Address);
        if(Address <= std::numeric_limits<uint64_t>::max() - Size)
            AnalyzerInstructionBoundaries.insert(Address + Size);
    }
    for(const auto &[Operand, Fact] : ConditionalFacts)
    {
        (void)Operand;
        if(Fact.Owner == 0)
            continue;
        auto Owner = InstructionOwners.find(Fact.Instruction);
        if(Owner == InstructionOwners.end() || Owner->second != Fact.Owner)
            FactFailures.push_back(
                {Fact.Instruction, Fact.InstructionSize, Operand, Fact.Width,
                 Fact.Target, Fact.Owner,
                 "conditional_fact_instruction_owner_mismatch"});
    }

    struct AnalyzerOwnedSpan
    {
        uint64_t Begin;
        uint64_t End;
        uint64_t Owner;
    };
    std::vector<AnalyzerOwnedSpan> AnalyzerOwnedSpans;
    if(souffle::Relation *Owners =
           Program.getRelation("analyzer_code_block_owner"))
    {
        for(auto &Tuple : *Owners)
        {
            gtirb::Addr Address, Function;
            uint64_t Size;
            Tuple >> Address >> Size >> Function;
            const uint64_t Begin = static_cast<uint64_t>(Address);
            if(Size == 0
               || Begin > std::numeric_limits<uint64_t>::max() - Size)
                continue;
            AnalyzerOwnedSpans.push_back(
                {Begin, Begin + Size, static_cast<uint64_t>(Function)});
        }
    }
    std::sort(AnalyzerOwnedSpans.begin(), AnalyzerOwnedSpans.end(),
              [](const AnalyzerOwnedSpan &Left,
                 const AnalyzerOwnedSpan &Right) {
                  return std::tie(Left.Begin, Left.End, Left.Owner)
                       < std::tie(Right.Begin, Right.End, Right.Owner);
              });
    using AnalyzerCodeSpan = ddisasm::pcrel::CodeSpan;
    std::vector<AnalyzerCodeSpan> AnalyzerCodeSpans;
    std::map<uint64_t, uint64_t> AnalyzerCodeBlockStartSizes;
    std::set<uint64_t> ConflictingAnalyzerCodeBlockStarts;
    if(souffle::Relation *Blocks = Program.getRelation("analyzer_code_block"))
    {
        for(auto &Tuple : *Blocks)
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Begin = static_cast<uint64_t>(Address);
            if(Size != 0
               && Begin <= std::numeric_limits<uint64_t>::max() - Size)
            {
                AnalyzerCodeSpans.push_back({Begin, Begin + Size});
                auto [It, Inserted] =
                    AnalyzerCodeBlockStartSizes.emplace(Begin, Size);
                if(!Inserted && It->second != Size)
                    ConflictingAnalyzerCodeBlockStarts.insert(Begin);
            }
        }
    }
    for(uint64_t Address : ConflictingAnalyzerCodeBlockStarts)
        AnalyzerCodeBlockStartSizes.erase(Address);
    std::sort(AnalyzerCodeSpans.begin(), AnalyzerCodeSpans.end(),
              [](const AnalyzerCodeSpan &Left,
                 const AnalyzerCodeSpan &Right) {
                  return std::tie(Left.Begin, Left.End)
                       < std::tie(Right.Begin, Right.End);
              });
    AnalyzerCodeSpans.erase(
        std::unique(AnalyzerCodeSpans.begin(), AnalyzerCodeSpans.end(),
                    [](const AnalyzerCodeSpan &Left,
                       const AnalyzerCodeSpan &Right) {
                        return Left.Begin == Right.Begin
                            && Left.End == Right.End;
                    }),
        AnalyzerCodeSpans.end());
    std::vector<uint64_t> AnalyzerCodeSpanPrefixEnd;
    AnalyzerCodeSpanPrefixEnd.reserve(AnalyzerCodeSpans.size());
    uint64_t MaximumAnalyzerCodeEnd = 0;
    for(const AnalyzerCodeSpan &Span : AnalyzerCodeSpans)
    {
        MaximumAnalyzerCodeEnd = std::max(
            MaximumAnalyzerCodeEnd, Span.End);
        AnalyzerCodeSpanPrefixEnd.push_back(MaximumAnalyzerCodeEnd);
    }
    auto AnalyzerExactCodeTargetSize = [&](uint64_t Target)
        -> std::optional<uint64_t> {
        const auto Instruction = AnalyzerInstructionExtentSizes.find(Target);
        const auto Block = AnalyzerCodeBlockStartSizes.find(Target);
        if(Instruction == AnalyzerInstructionExtentSizes.end()
           || Block == AnalyzerCodeBlockStartSizes.end()
           || Instruction->second == 0
           || Instruction->second > Block->second)
            return std::nullopt;
        return Instruction->second;
    };
    auto ResolveCodeTargetInstructionSize = [&](uint64_t Target)
        -> std::optional<uint64_t> {
        if(auto Exact = ExactInstructionSizes.find(Target);
           Exact != ExactInstructionSizes.end()
           && AmbiguousExactInstructions.count(Target) == 0)
            return Exact->second;
        if(ConflictingPcRelTargetInstructionSizes.count(Target) != 0
           || ConflictingTargetInstructionOwnerSizes.count(Target) != 0)
            return std::nullopt;
        if(CandidateTargets.count(Target) == 0)
            return std::nullopt;
        std::optional<uint64_t> SizeEvidence;
        if(auto TargetFact = PcRelTargetInstructionSizes.find(Target);
           TargetFact != PcRelTargetInstructionSizes.end())
            SizeEvidence = TargetFact->second;
        if(auto OwnerSize = TargetInstructionOwnerSizes.find(Target);
           OwnerSize != TargetInstructionOwnerSizes.end())
        {
            if(SizeEvidence && *SizeEvidence != OwnerSize->second)
                return std::nullopt;
            SizeEvidence = OwnerSize->second;
        }
        const std::optional<uint64_t> Decoded =
            DecodeOriginalInstructionSize(Target);
        if(!Decoded || *Decoded == 0)
            return std::nullopt;
        if(const std::optional<uint64_t> AnalyzerExtent =
               AnalyzerExactCodeTargetSize(Target);
           AnalyzerExtent && *AnalyzerExtent != *Decoded)
            return std::nullopt;
        if(SizeEvidence && *SizeEvidence != *Decoded)
            return std::nullopt;
        const uint64_t Size = *Decoded;
        if(Size == 0 || Target > std::numeric_limits<uint64_t>::max() - Size)
            return std::nullopt;
        size_t CoveringSpans = 0;
        size_t High = static_cast<size_t>(std::upper_bound(
            AnalyzerCodeSpans.begin(), AnalyzerCodeSpans.end(), Target,
            [](uint64_t Address, const AnalyzerCodeSpan &Span) {
                return Address < Span.Begin;
            }) - AnalyzerCodeSpans.begin());
        while(High != 0
              && AnalyzerCodeSpanPrefixEnd[High - 1] >= Target + Size)
        {
            const AnalyzerCodeSpan &Span = AnalyzerCodeSpans[--High];
            CoveringSpans += Span.Begin <= Target
                && Target + Size <= Span.End;
        }
        if(CoveringSpans != 1)
            return std::nullopt;
        ExactInstructionSizes[Target] = Size;
        AmbiguousExactInstructions.erase(Target);
        AnalyzerInstructionBoundaries.insert(Target);
        AnalyzerInstructionBoundaries.insert(Target + Size);
        return Size;
    };
    struct AnalyzerAlignmentSpan
    {
        uint64_t Begin;
        uint64_t End;
        std::string Section;
        uint64_t FillByte;
    };
    std::vector<AnalyzerAlignmentSpan> AnalyzerAlignmentSpans;
    if(souffle::Relation *Alignments =
           Program.getRelation("analyzer_alignment_data"))
    {
        for(auto &Tuple : *Alignments)
        {
            gtirb::Addr Address;
            uint64_t Size, FillByte;
            std::string Section;
            Tuple >> Address >> Size >> Section >> FillByte;
            const uint64_t Begin = static_cast<uint64_t>(Address);
            if(Size != 0 && FillByte <= UINT8_MAX
               && Begin <= std::numeric_limits<uint64_t>::max() - Size)
                AnalyzerAlignmentSpans.push_back(
                    {Begin, Begin + Size, std::move(Section), FillByte});
        }
    }
    std::sort(AnalyzerAlignmentSpans.begin(), AnalyzerAlignmentSpans.end(),
              [](const AnalyzerAlignmentSpan &Left,
                 const AnalyzerAlignmentSpan &Right) {
                  return std::tie(Left.Begin, Left.End, Left.Section,
                                  Left.FillByte)
                       < std::tie(Right.Begin, Right.End, Right.Section,
                                  Right.FillByte);
              });
    AnalyzerAlignmentSpans.erase(
        std::unique(AnalyzerAlignmentSpans.begin(),
                    AnalyzerAlignmentSpans.end(),
                    [](const AnalyzerAlignmentSpan &Left,
                       const AnalyzerAlignmentSpan &Right) {
                        return Left.Begin == Right.Begin
                            && Left.End == Right.End
                            && Left.Section == Right.Section
                            && Left.FillByte == Right.FillByte;
                    }),
        AnalyzerAlignmentSpans.end());
    std::vector<uint64_t> AnalyzerOwnedPrefixEnd;
    AnalyzerOwnedPrefixEnd.reserve(AnalyzerOwnedSpans.size());
    uint64_t MaximumAnalyzerEnd = 0;
    for(const AnalyzerOwnedSpan &Span : AnalyzerOwnedSpans)
    {
        MaximumAnalyzerEnd = std::max(MaximumAnalyzerEnd, Span.End);
        AnalyzerOwnedPrefixEnd.push_back(MaximumAnalyzerEnd);
    }
    auto ResolveAnalyzerBlockOwner = [&](uint64_t Address)
        -> std::optional<uint64_t> {
        size_t High = static_cast<size_t>(std::upper_bound(
            AnalyzerOwnedSpans.begin(), AnalyzerOwnedSpans.end(), Address,
            [](uint64_t Value, const AnalyzerOwnedSpan &Span) {
                return Value < Span.Begin;
            }) - AnalyzerOwnedSpans.begin());
        std::optional<uint64_t> Result;
        while(High != 0 && AnalyzerOwnedPrefixEnd[High - 1] > Address)
        {
            const AnalyzerOwnedSpan &Span = AnalyzerOwnedSpans[--High];
            if(!(Span.Begin <= Address && Address < Span.End))
                continue;
            if(Result && *Result != Span.Owner)
                return std::nullopt;
            Result = Span.Owner;
        }
        return Result;
    };
    auto HasAnalyzerBlockOwner = [&](uint64_t Address) {
        size_t High = static_cast<size_t>(std::upper_bound(
            AnalyzerOwnedSpans.begin(), AnalyzerOwnedSpans.end(), Address,
            [](uint64_t Value, const AnalyzerOwnedSpan &Span) {
                return Value < Span.Begin;
            }) - AnalyzerOwnedSpans.begin());
        while(High != 0 && AnalyzerOwnedPrefixEnd[High - 1] > Address)
        {
            const AnalyzerOwnedSpan &Span = AnalyzerOwnedSpans[--High];
            if(Span.Begin <= Address && Address < Span.End)
                return true;
        }
        return false;
    };

    struct RuntimeFunctionSpan
    {
        uint64_t Begin;
        uint64_t End;
    };
    std::vector<RuntimeFunctionSpan> RuntimeFunctions;
    if(souffle::Relation *RuntimeRelation =
           Program.getRelation("analyzer_pcrel_runtime_function"))
    {
        for(auto &Tuple : *RuntimeRelation)
        {
            gtirb::Addr BeginAddress, EndAddress;
            Tuple >> BeginAddress >> EndAddress;
            const uint64_t Begin = static_cast<uint64_t>(BeginAddress);
            const uint64_t End = static_cast<uint64_t>(EndAddress);
            if(Begin < End)
                RuntimeFunctions.push_back({Begin, End});
        }
    }
    std::sort(RuntimeFunctions.begin(), RuntimeFunctions.end(),
              [](const RuntimeFunctionSpan &Left,
                 const RuntimeFunctionSpan &Right) {
                  return std::tie(Left.Begin, Left.End)
                       < std::tie(Right.Begin, Right.End);
              });
    std::set<uint64_t> RuntimeFunctionBoundaries;
    for(const RuntimeFunctionSpan &Span : RuntimeFunctions)
    {
        RuntimeFunctionBoundaries.insert(Span.Begin);
        RuntimeFunctionBoundaries.insert(Span.End);
    }
    struct ConditionalEdgeBlock
    {
        uint64_t Begin;
        uint64_t End;
        std::optional<uint64_t> Owner;
    };
    std::map<uint64_t, std::vector<ConditionalEdgeBlock>> ConditionalEdgeBlocks;
    if(souffle::Relation *Edges =
           Program.getRelation("analyzer_pcrel_intra_code_edge"))
    {
        for(auto &Tuple : *Edges)
        {
            gtirb::Addr Source, Target;
            uint64_t Size;
            Tuple >> Source >> Size >> Target;
            const uint64_t TargetValue = static_cast<uint64_t>(Target);
            if(CandidateTargets.count(TargetValue) == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(Source);
            if(Size == 0 || Begin > std::numeric_limits<uint64_t>::max() - Size)
                continue;
            ConditionalEdgeBlocks[TargetValue].push_back(
                {Begin, Begin + Size, ResolveAnalyzerBlockOwner(Begin)});
        }
    }

    auto ResolveConditionalOwner = [&](uint64_t Target, uint64_t Source)
        -> std::optional<uint64_t> {
        if(auto It = InstructionOwners.find(Target);
           It != InstructionOwners.end())
            return It->second;
        if(auto TargetOwner = ResolveAnalyzerBlockOwner(Target))
            return TargetOwner;
        auto SourceOwner = InstructionOwners.find(Source);
        auto EdgeBlocks = ConditionalEdgeBlocks.find(Target);
        if(EdgeBlocks != ConditionalEdgeBlocks.end())
        {
            std::optional<uint64_t> EdgeOwner;
            bool ExactSourceEdge = false;
            for(const ConditionalEdgeBlock &Block : EdgeBlocks->second)
            {
                if(!(Block.Begin <= Source && Source < Block.End))
                    continue;
                ExactSourceEdge = true;
                if(Block.Owner)
                {
                    if(EdgeOwner && EdgeOwner != Block.Owner)
                        return std::nullopt;
                    EdgeOwner = Block.Owner;
                }
            }
            if(SourceOwner != InstructionOwners.end() && ExactSourceEdge)
                return SourceOwner->second;
            if(EdgeOwner)
                return EdgeOwner;
        }
        return std::nullopt;
    };
    auto HasExactSourceEdge = [&](uint64_t Target, uint64_t Source) {
        auto EdgeBlocks = ConditionalEdgeBlocks.find(Target);
        if(EdgeBlocks == ConditionalEdgeBlocks.end())
            return false;
        return std::any_of(
            EdgeBlocks->second.begin(), EdgeBlocks->second.end(),
            [&](const ConditionalEdgeBlock &Block) {
                return Block.Begin <= Source && Source < Block.End;
            });
    };
    auto CanUseOwnerlessComponent = [&](uint64_t Target, uint64_t Source,
                                        uint64_t SourceSize) {
        auto ExactSource = ExactInstructionSizes.find(Source);
        auto ExactTarget = ExactInstructionSizes.find(Target);
        const bool ExactSourceInstruction =
            ExactSource != ExactInstructionSizes.end()
            && ExactSource->second == SourceSize
            && AmbiguousExactInstructions.count(Source) == 0;
        const bool ExactTargetInstruction =
            ExactTarget != ExactInstructionSizes.end()
            && AmbiguousExactInstructions.count(Target) == 0;
        const bool ForeignSourceOwner =
            InstructionOwners.count(Source) != 0
            || ResolveAnalyzerBlockOwner(Source).has_value();
        const bool ForeignTargetOwner =
            InstructionOwners.count(Target) != 0
            || AmbiguousInstructionOwners.count(Target) != 0
            || HasAnalyzerBlockOwner(Target);
        (void)ForeignSourceOwner;
        return ddisasm::pcrel::allowExplicitOwnerlessComponent(
            HasExactSourceEdge(Target, Source), ExactSourceInstruction,
            ExactTargetInstruction, false, ForeignTargetOwner,
            false, false);
    };

    struct Anchor
    {
        uint64_t NamedAddress;
        gtirb::Symbol *Symbol;
    };
    std::map<gtirb::UUID, std::vector<Anchor>> AnchorsByReferent;
    std::map<uint64_t, std::vector<gtirb::Symbol *>> ExactSymbols;
    std::map<uint64_t, std::vector<gtirb::Symbol *>>
        PendingDataAtEndAnchors;
    std::map<uint64_t, gtirb::Symbol *> LocalTargets;
    std::map<uint64_t, gtirb::Symbol *> FunctionTargets;
    // Expected owners are populated by the immutable preflight plan.  The
    // second map records only blocks actually materialized/reused in commit.
    std::map<uint64_t, uint64_t> ExpectedBlockOwners;
    std::map<uint64_t, uint64_t> PlannedBlockOwners;
    const uint64_t PreferredImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    gtirb::Symbol *PreferredImageBaseSymbol = nullptr;
    const char *ImageBaseName = ddisasm::pcrel::imageBaseSymbolName(
        Module.getISA() == gtirb::ISA::IA32);
    size_t NamedImageBaseSymbols = 0;
    size_t MatchingImageBaseSymbols = 0;
    bool MismatchedImageBaseSymbol = false;
    std::vector<gtirb::Symbol *> AddressImageBaseSymbols;
    std::vector<gtirb::Symbol *> ProxyImageBaseSymbols;
    for(gtirb::Symbol &Symbol : Module.findSymbols(ImageBaseName))
    {
        ++NamedImageBaseSymbols;
        if(Symbol.getAddress())
        {
            if(static_cast<uint64_t>(*Symbol.getAddress())
               == PreferredImageBase)
                AddressImageBaseSymbols.push_back(&Symbol);
            else
                MismatchedImageBaseSymbol = true;
        }
        else if(Symbol.getReferent<gtirb::ProxyBlock>())
            ProxyImageBaseSymbols.push_back(&Symbol);
        else
            MismatchedImageBaseSymbol = true;
    }
    const auto ByUuid = [](const gtirb::Symbol *Left,
                           const gtirb::Symbol *Right) {
        return Left->getUUID() < Right->getUUID();
    };
    std::sort(AddressImageBaseSymbols.begin(),
              AddressImageBaseSymbols.end(), ByUuid);
    std::sort(ProxyImageBaseSymbols.begin(),
              ProxyImageBaseSymbols.end(), ByUuid);
    MatchingImageBaseSymbols = AddressImageBaseSymbols.size()
        + ProxyImageBaseSymbols.size();
    if(!MismatchedImageBaseSymbol)
    {
        if(!AddressImageBaseSymbols.empty())
            PreferredImageBaseSymbol = AddressImageBaseSymbols.front();
        else if(!ProxyImageBaseSymbols.empty())
            PreferredImageBaseSymbol = ProxyImageBaseSymbols.front();
    }
    const ddisasm::pcrel::ImageBaseSymbolStatus ImageBaseStatus =
        MismatchedImageBaseSymbol
        ? ddisasm::pcrel::ImageBaseSymbolStatus::AddressMismatch
        : PreferredImageBaseSymbol
            ? ddisasm::pcrel::ImageBaseSymbolStatus::Valid
            : ddisasm::pcrel::ImageBaseSymbolStatus::Missing;
    if(ImageBaseStatus != ddisasm::pcrel::ImageBaseSymbolStatus::Valid)
    {
        PreferredImageBaseSymbol = nullptr;
        std::string FailureClass;
        switch(ImageBaseStatus)
        {
        case ddisasm::pcrel::ImageBaseSymbolStatus::Missing:
            FailureClass = "missing_image_base_symbol";
            break;
        case ddisasm::pcrel::ImageBaseSymbolStatus::Ambiguous:
            FailureClass = "ambiguous_image_base_symbol";
            break;
        case ddisasm::pcrel::ImageBaseSymbolStatus::AddressMismatch:
            FailureClass = "image_base_symbol_address_mismatch";
            break;
        case ddisasm::pcrel::ImageBaseSymbolStatus::Valid:
            break;
        }
        FactFailures.push_back(
            {0, 0, 0, 0, PreferredImageBase, std::nullopt,
             std::move(FailureClass)});
    }
    uint64_t FirstMappedAddress = std::numeric_limits<uint64_t>::max();
    for(const gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(Interval.getAddress())
            FirstMappedAddress = std::min(
                FirstMappedAddress,
                static_cast<uint64_t>(*Interval.getAddress()));
    }
    size_t SplitConditionalTargetBlocks = 0;
    size_t CarvedPcRelativeInstructions = 0;
    const std::regex LocalPattern(R"(^\.L_([0-9a-fA-F]+)$)");
    const std::regex FunctionPattern(R"(^FUN_([0-9a-fA-F]+)$)");
    std::map<std::string, std::vector<gtirb::Symbol *>> ValidNamedSymbols;
    bool InvalidNamedSymbol = false;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        std::smatch Match;
        const std::string Name = Symbol.getName();
        if(!std::regex_match(Name, Match, LocalPattern)
           && !std::regex_match(Name, Match, FunctionPattern))
            continue;
        const uint64_t ParsedAddress =
            std::stoull(Match[1].str(), nullptr, 16);
        const std::optional<uint64_t> EffectiveAddress =
            effectiveSymbolAddress(Module, Symbol);
        if(!EffectiveAddress || *EffectiveAddress != ParsedAddress)
        {
            InvalidNamedSymbol = true;
            FactFailures.push_back(
                {0, 0, 0, 0, ParsedAddress, std::nullopt,
                 "named_symbol_effective_address_mismatch:" + Name});
            continue;
        }
        ValidNamedSymbols[Name].push_back(&Symbol);
    }
    if(!InvalidNamedSymbol)
    {
        std::map<gtirb::Symbol *, gtirb::Symbol *> Aliases;
        for(auto &[Name, Symbols] : ValidNamedSymbols)
        {
            (void)Name;
            std::sort(
                Symbols.begin(), Symbols.end(),
                [](const gtirb::Symbol *Left,
                   const gtirb::Symbol *Right) {
                    return Left->getUUID() < Right->getUUID();
                });
            for(size_t Index = 1; Index < Symbols.size(); ++Index)
                Aliases.emplace(Symbols[Index], Symbols.front());
        }
        rebindSymbolAliases(Module, Aliases);
        for(const auto &[Alias, Canonical] : Aliases)
        {
            (void)Canonical;
            if(!Module.removeSymbol(Alias))
                throw std::runtime_error(
                    "failed to canonicalize duplicate PC-relative symbol");
        }
    }
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        const std::optional<uint64_t> EffectiveAddress =
            effectiveSymbolAddress(Module, Symbol);
        if(EffectiveAddress)
        {
            ExactSymbols[*EffectiveAddress].push_back(&Symbol);
            if(const auto *Block = Symbol.getReferent<gtirb::CodeBlock>())
                AnchorsByReferent[Block->getUUID()].push_back(
                    {*EffectiveAddress, &Symbol});
            else if(const auto *Block = Symbol.getReferent<gtirb::DataBlock>())
                AnchorsByReferent[Block->getUUID()].push_back(
                    {*EffectiveAddress, &Symbol});
        }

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

        if(!EffectiveAddress || *EffectiveAddress != NamedAddress)
            continue;

        if(IsLocal)
            LocalTargets.emplace(NamedAddress, &Symbol);
        if(IsFunction)
            FunctionTargets.emplace(NamedAddress, &Symbol);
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

    auto RecordBlockOwner = [&](gtirb::CodeBlock *Block,
                                std::optional<uint64_t> Owner) {
        if(!Block || !Block->getAddress() || !Owner)
            return Block != nullptr;
        const uint64_t Address = static_cast<uint64_t>(*Block->getAddress());
        auto Expected = ExpectedBlockOwners.find(Address);
        if(Expected == ExpectedBlockOwners.end() || Expected->second != *Owner)
            return false;
        auto [It, Inserted] = PlannedBlockOwners.emplace(Address, *Owner);
        return Inserted || It->second == *Owner;
    };
    auto BindExactSymbolsToBlock = [&](gtirb::CodeBlock *Block) {
        if(!Block || !Block->getAddress())
            return;
        const uint64_t Address =
            static_cast<uint64_t>(*Block->getAddress());
        if(auto Symbols = ExactSymbols.find(Address);
           Symbols != ExactSymbols.end())
        {
            for(gtirb::Symbol *Symbol : Symbols->second)
            {
                if(Symbol && !Symbol->getAtEnd()
                   && Symbol->getAddress()
                   && static_cast<uint64_t>(*Symbol->getAddress()) == Address)
                {
                    Symbol->setReferent(Block);
                    AnchorsByReferent[Block->getUUID()].push_back(
                        {Address, Symbol});
                }
            }
        }
        const uint64_t End = Address + Block->getSize();
        if(auto Pending = PendingDataAtEndAnchors.find(End);
           Pending != PendingDataAtEndAnchors.end())
        {
            for(gtirb::Symbol *Symbol : Pending->second)
            {
                if(!Symbol)
                    continue;
                Symbol->setReferent(Block);
                Symbol->setAtEnd(true);
                AnchorsByReferent[Block->getUUID()].push_back(
                    {End, Symbol});
            }
            PendingDataAtEndAnchors.erase(Pending);
        }
    };
    auto BindExactSymbolsToDataBlock = [&](gtirb::DataBlock *Block) {
        if(!Block || !Block->getAddress())
            return;
        const uint64_t Address =
            static_cast<uint64_t>(*Block->getAddress());
        if(auto Symbols = ExactSymbols.find(Address);
           Symbols != ExactSymbols.end())
        {
            for(gtirb::Symbol *Symbol : Symbols->second)
            {
                if(Symbol && !Symbol->getAtEnd() && Symbol->getAddress()
                   && static_cast<uint64_t>(*Symbol->getAddress()) == Address)
                {
                    Symbol->setReferent(Block);
                    AnchorsByReferent[Block->getUUID()].push_back(
                        {Address, Symbol});
                }
            }
        }
        const uint64_t End = Address + Block->getSize();
        if(auto Pending = PendingDataAtEndAnchors.find(End);
           Pending != PendingDataAtEndAnchors.end())
        {
            for(gtirb::Symbol *Symbol : Pending->second)
            {
                if(!Symbol)
                    continue;
                Symbol->setReferent(Block);
                Symbol->setAtEnd(true);
                AnchorsByReferent[Block->getUUID()].push_back(
                    {End, Symbol});
            }
            PendingDataAtEndAnchors.erase(Pending);
        }
    };

    auto FindExecutableInterval = [&](uint64_t Address, uint64_t Size)
        -> gtirb::ByteInterval * {
        if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
            return nullptr;
        gtirb::ByteInterval *Result = nullptr;
        for(gtirb::ByteInterval &Interval :
            Module.findByteIntervalsOn(gtirb::Addr(Address)))
        {
            if(!Interval.getAddress() || !Interval.getSection()
               || !Interval.getSection()->isFlagSet(gtirb::SectionFlag::Executable)
               || Address + Size
                      > static_cast<uint64_t>(*Interval.getAddress())
                            + Interval.getSize())
                continue;
            if(Result && Result != &Interval)
                return nullptr;
            Result = &Interval;
        }
        return Result;
    };

    struct IndexedBlockSpan
    {
        uint64_t Begin;
        uint64_t End;
        gtirb::UUID Block;
        gtirb::CodeBlock *Code;
        gtirb::DataBlock *Data;
    };
    struct ByteIntervalBlockSpanIndex
    {
        std::vector<IndexedBlockSpan> Code;
        std::vector<uint64_t> CodePrefixEnd;
        std::vector<IndexedBlockSpan> Data;
        std::vector<uint64_t> DataPrefixEnd;
    };
    std::map<gtirb::UUID, ByteIntervalBlockSpanIndex> BlockSpanIndexes;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress() || !Interval.getSection()
           || !Interval.getSection()->isFlagSet(
               gtirb::SectionFlag::Executable))
            continue;
        ByteIntervalBlockSpanIndex &Index =
            BlockSpanIndexes[Interval.getUUID()];
        for(gtirb::CodeBlock &Block : Interval.code_blocks())
        {
            // Zero-sized CodeBlocks are address anchors, not positive code
            // evidence.  Treating them as one-byte spans makes data-only
            // instructions enter the repartition/repair path spuriously.
            // They remain available through ExactSymbols/AnchorsByReferent.
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            Index.Code.push_back(
                {Begin, Begin + Block.getSize(), Block.getUUID(), &Block,
                 nullptr});
        }
        for(gtirb::DataBlock &Block : Interval.data_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            Index.Data.push_back(
                {Begin, Begin + Block.getSize(), Block.getUUID(), nullptr,
                 &Block});
        }
        const auto SpanLess = [](const IndexedBlockSpan &Left,
                                 const IndexedBlockSpan &Right) {
            return std::tie(Left.Begin, Left.End, Left.Block)
                 < std::tie(Right.Begin, Right.End, Right.Block);
        };
        std::sort(Index.Code.begin(), Index.Code.end(), SpanLess);
        std::sort(Index.Data.begin(), Index.Data.end(), SpanLess);
        const auto BuildPrefix = [](const std::vector<IndexedBlockSpan> &Spans,
                                    std::vector<uint64_t> &Prefix) {
            Prefix.reserve(Spans.size());
            uint64_t Maximum = 0;
            for(const IndexedBlockSpan &Span : Spans)
            {
                const uint64_t EffectiveEnd = Span.Begin == Span.End
                    ? Span.Begin + 1 : Span.End;
                Maximum = std::max(Maximum, EffectiveEnd);
                Prefix.push_back(Maximum);
            }
        };
        BuildPrefix(Index.Code, Index.CodePrefixEnd);
        BuildPrefix(Index.Data, Index.DataPrefixEnd);
    }
    auto VisitIndexedSpans = [&](const gtirb::ByteInterval &Interval,
                                 uint64_t Begin, uint64_t End, bool Code,
                                 const auto &Visitor) {
        auto Found = BlockSpanIndexes.find(Interval.getUUID());
        if(Found == BlockSpanIndexes.end() || Begin >= End)
            return;
        const auto &Spans = Code ? Found->second.Code : Found->second.Data;
        const auto &Prefix = Code ? Found->second.CodePrefixEnd
                                  : Found->second.DataPrefixEnd;
        auto First = std::upper_bound(Prefix.begin(), Prefix.end(), Begin);
        for(size_t Index = static_cast<size_t>(First - Prefix.begin());
            Index < Spans.size() && Spans[Index].Begin < End; ++Index)
        {
            const IndexedBlockSpan &Span = Spans[Index];
            const bool Intersects = Span.Begin == Span.End
                ? Begin <= Span.Begin && Span.Begin < End
                : Span.Begin < End && Begin < Span.End;
            if(Intersects)
                Visitor(Span);
        }
    };

    auto CarveDataSpan = [&](gtirb::ByteInterval &Interval,
                             uint64_t Begin, uint64_t End) {
        struct OldDataBlock
        {
            gtirb::DataBlock *Block;
            uint64_t Begin;
            uint64_t End;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
            std::vector<Anchor> Anchors;
        };
        std::vector<OldDataBlock> Remove;
        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        for(gtirb::DataBlock &Block : Interval.data_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t BlockBegin =
                static_cast<uint64_t>(*Block.getAddress());
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            if(!(BlockBegin < End && Begin < BlockEnd))
                continue;
            std::optional<std::string> Encoding;
            if(Encodings)
            {
                if(auto It = Encodings->find(Block.getUUID());
                   It != Encodings->end())
                    Encoding = It->second;
            }
            std::optional<uint64_t> Alignment;
            if(Alignments)
            {
                if(auto It = Alignments->find(Block.getUUID());
                   It != Alignments->end())
                    Alignment = It->second;
            }
            std::vector<Anchor> Anchors;
            if(auto It = AnchorsByReferent.find(Block.getUUID());
               It != AnchorsByReferent.end())
                Anchors = It->second;
            Remove.push_back(
                {&Block, BlockBegin, BlockEnd, Encoding, Alignment,
                 std::move(Anchors)});
        }
        for(const OldDataBlock &Item : Remove)
        {
            if(Encodings)
                Encodings->erase(Item.Block->getUUID());
            if(Alignments)
                Alignments->erase(Item.Block->getUUID());
            Interval.removeBlock(Item.Block);
        }
        for(const OldDataBlock &Item : Remove)
        {
            gtirb::DataBlock *Left = nullptr;
            gtirb::DataBlock *Right = nullptr;
            if(Item.Begin < Begin)
            {
                Left = Interval.addBlock<gtirb::DataBlock>(
                    Context,
                    Item.Begin
                        - static_cast<uint64_t>(*Interval.getAddress()),
                    Begin - Item.Begin);
                if(Item.Encoding && Encodings)
                    (*Encodings)[Left->getUUID()] = *Item.Encoding;
                if(Item.Alignment && Alignments)
                    (*Alignments)[Left->getUUID()] = *Item.Alignment;
            }
            if(End < Item.End)
            {
                Right = Interval.addBlock<gtirb::DataBlock>(
                    Context,
                    End - static_cast<uint64_t>(*Interval.getAddress()),
                    Item.End - End);
                if(Item.Encoding && Encodings)
                    (*Encodings)[Right->getUUID()] = *Item.Encoding;
            }
            for(const Anchor &OldAnchor : Item.Anchors)
            {
                if(!OldAnchor.Symbol)
                    continue;
                if(ddisasm::pcrel::deferDataAtEndToReplacement(
                       OldAnchor.Symbol->getAtEnd(),
                       OldAnchor.NamedAddress, Item.Begin, Item.End,
                       Begin, End,
                       Right != nullptr))
                {
                    OldAnchor.Symbol->setAddress(
                        gtirb::Addr(OldAnchor.NamedAddress));
                    OldAnchor.Symbol->setAtEnd(false);
                    PendingDataAtEndAnchors[OldAnchor.NamedAddress]
                        .push_back(OldAnchor.Symbol);
                }
                else if(OldAnchor.NamedAddress < Begin && Left)
                {
                    OldAnchor.Symbol->setReferent(Left);
                    AnchorsByReferent[Left->getUUID()].push_back(OldAnchor);
                }
                else if(OldAnchor.NamedAddress >= End && Right)
                {
                    OldAnchor.Symbol->setReferent(Right);
                    AnchorsByReferent[Right->getUUID()].push_back(OldAnchor);
                }
                else
                {
                    // The replacement CodeBlock is created immediately after
                    // this carve.  Preserve the exact address until that block
                    // exists; connectSymbolsToBlocks will attach it later.
                    OldAnchor.Symbol->setAddress(
                        gtirb::Addr(OldAnchor.NamedAddress));
                    OldAnchor.Symbol->setAtEnd(false);
                }
            }
        }
        return !Remove.empty();
    };

    struct AnalyzerDataSpanPlan
    {
        uint64_t Begin;
        uint64_t End;
        std::optional<std::string> Encoding;
        std::optional<uint64_t> Alignment;
    };
    struct AnalyzerCodeSpanMetadata
    {
        std::optional<std::string> Encoding;
        std::optional<uint64_t> Alignment;
        std::optional<uint64_t> Owner;
    };
    struct AnalyzerRepairSpanPlan
    {
        uint64_t Begin = 0;
        uint64_t End = 0;
        std::vector<AnalyzerCodeSpan> CodeSpans;
        std::vector<AnalyzerCodeSpanMetadata> CodeMetadata;
        std::vector<AnalyzerDataSpanPlan> DataSpans;
    };
    auto BuildAnalyzerRepairSpanPlan =
        [&](gtirb::ByteInterval &Interval, uint64_t CandidateBegin,
            uint64_t CandidateEnd, AnalyzerRepairSpanPlan &Plan)
        -> std::string {
        if(!Interval.getAddress() || !Interval.getSection()
           || CandidateBegin >= CandidateEnd)
            return "analyzer_repair_invalid_interval";

        const std::string &SectionName = Interval.getSection()->getName();
        uint64_t RepairBegin = CandidateBegin;
        uint64_t RepairEnd = CandidateEnd;
        bool HasStaleCode = false;
        while(true)
        {
            const uint64_t PreviousBegin = RepairBegin;
            const uint64_t PreviousEnd = RepairEnd;
            VisitIndexedSpans(
                Interval, RepairBegin, RepairEnd, true,
                [&](const IndexedBlockSpan &Block) {
                    if(Block.Begin == Block.End)
                        return;
                    HasStaleCode = true;
                    RepairBegin = std::min(RepairBegin, Block.Begin);
                    RepairEnd = std::max(RepairEnd, Block.End);
                });
            Plan.CodeSpans = ddisasm::pcrel::selectAnalyzerRepairSpans(
                AnalyzerCodeSpans, RepairBegin, RepairEnd, CandidateBegin,
                CandidateEnd);
            if(Plan.CodeSpans.empty())
                return "analyzer_repair_missing_code_spans";
            for(const AnalyzerCodeSpan &Span : Plan.CodeSpans)
            {
                RepairBegin = std::min(RepairBegin, Span.Begin);
                RepairEnd = std::max(RepairEnd, Span.End);
            }
            auto Alignment = std::lower_bound(
                AnalyzerAlignmentSpans.begin(),
                AnalyzerAlignmentSpans.end(), RepairBegin,
                [](const AnalyzerAlignmentSpan &Span, uint64_t Address) {
                    return Span.Begin < Address;
                });
            if(Alignment != AnalyzerAlignmentSpans.begin())
                --Alignment;
            for(; Alignment != AnalyzerAlignmentSpans.end()
                  && Alignment->Begin < RepairEnd;
                ++Alignment)
            {
                if(Alignment->End <= RepairBegin
                   || Alignment->Section != SectionName)
                    continue;
                RepairBegin = std::min(RepairBegin, Alignment->Begin);
                RepairEnd = std::max(RepairEnd, Alignment->End);
            }
            if(RepairBegin == PreviousBegin && RepairEnd == PreviousEnd)
                break;
        }
        if(!HasStaleCode)
            return "analyzer_repair_missing_stale_code";
        Plan.Begin = RepairBegin;
        Plan.End = RepairEnd;
        if(Plan.Begin < static_cast<uint64_t>(*Interval.getAddress())
           || Plan.End
                  > static_cast<uint64_t>(*Interval.getAddress())
                        + Interval.getSize())
            return "analyzer_repair_closure_outside_interval";

        std::set<uint64_t> CodePartitionBoundaries{
            CandidateBegin, CandidateEnd};
        for(const AnalyzerCodeSpan &Span : Plan.CodeSpans)
        {
            for(auto Boundary = RuntimeFunctionBoundaries.upper_bound(Span.Begin);
                Boundary != RuntimeFunctionBoundaries.end()
                    && *Boundary < Span.End;
                ++Boundary)
                CodePartitionBoundaries.insert(*Boundary);
            auto Owned = std::lower_bound(
                AnalyzerOwnedSpans.begin(), AnalyzerOwnedSpans.end(),
                Span.Begin,
                [](const AnalyzerOwnedSpan &Item, uint64_t Address) {
                    return Item.Begin < Address;
                });
            if(Owned != AnalyzerOwnedSpans.begin())
                --Owned;
            for(; Owned != AnalyzerOwnedSpans.end()
                  && Owned->Begin < Span.End;
                ++Owned)
            {
                if(Span.Begin < Owned->Begin && Owned->Begin < Span.End)
                    CodePartitionBoundaries.insert(Owned->Begin);
                if(Span.Begin < Owned->End && Owned->End < Span.End)
                    CodePartitionBoundaries.insert(Owned->End);
                if(Span.Begin < Owned->Owner && Owned->Owner < Span.End)
                    CodePartitionBoundaries.insert(Owned->Owner);
            }
            for(auto Symbol = ExactSymbols.upper_bound(Span.Begin);
                Symbol != ExactSymbols.end() && Symbol->first < Span.End;
                ++Symbol)
            {
                const bool HasExactSymbol = std::any_of(
                    Symbol->second.begin(), Symbol->second.end(),
                    [](const gtirb::Symbol *Item) {
                        return Item != nullptr;
                    });
                if(HasExactSymbol)
                {
                    if(AnalyzerInstructionBoundaries.count(Symbol->first)
                       == 0)
                        return "analyzer_repair_symbol_inside_instruction";
                    CodePartitionBoundaries.insert(Symbol->first);
                }
            }
        }
        Plan.CodeSpans = ddisasm::pcrel::partitionCodeSpans(
            Plan.CodeSpans,
            std::vector<uint64_t>(CodePartitionBoundaries.begin(),
                                  CodePartitionBoundaries.end()));
        const auto *CodeEncodings =
            Module.getAuxData<gtirb::schema::Encodings>();
        const auto *CodeAlignments =
            Module.getAuxData<gtirb::schema::Alignment>();
        Plan.CodeMetadata.reserve(Plan.CodeSpans.size());
        for(const AnalyzerCodeSpan &Span : Plan.CodeSpans)
        {
            AnalyzerCodeSpanMetadata Metadata;
            bool HasEncoding = false, HasAlignment = false, HasOwner = false;
            std::string CodeMetadataFailure;
            VisitIndexedSpans(
                Interval, Span.Begin, Span.End, true,
                [&](const IndexedBlockSpan &Indexed) {
                if(!CodeMetadataFailure.empty())
                    return;
                const gtirb::CodeBlock &Block = *Indexed.Code;
                const uint64_t BlockBegin = Indexed.Begin;
                std::optional<std::string> Encoding;
                if(CodeEncodings)
                {
                    if(auto It = CodeEncodings->find(Block.getUUID());
                       It != CodeEncodings->end())
                        Encoding = It->second;
                }
                if(!ddisasm::pcrel::mergeConsistentEvidence(
                       Metadata.Encoding, HasEncoding, Encoding))
                {
                    CodeMetadataFailure =
                        "analyzer_repair_code_encoding_conflict";
                    return;
                }
                if(BlockBegin == Span.Begin)
                {
                    std::optional<uint64_t> Alignment;
                    if(CodeAlignments)
                    {
                        if(auto It = CodeAlignments->find(Block.getUUID());
                           It != CodeAlignments->end())
                            Alignment = It->second;
                    }
                    if(!ddisasm::pcrel::mergeConsistentEvidence(
                           Metadata.Alignment, HasAlignment, Alignment))
                        CodeMetadataFailure =
                            "analyzer_repair_code_alignment_conflict";
                }
            });
            if(!CodeMetadataFailure.empty())
                return CodeMetadataFailure;
            auto Owned = std::lower_bound(
                AnalyzerOwnedSpans.begin(), AnalyzerOwnedSpans.end(),
                Span.Begin,
                [](const AnalyzerOwnedSpan &Item, uint64_t Address) {
                    return Item.Begin < Address;
                });
            if(Owned != AnalyzerOwnedSpans.begin())
                --Owned;
            for(; Owned != AnalyzerOwnedSpans.end()
                  && Owned->Begin < Span.End;
                ++Owned)
            {
                if(!(Owned->Begin < Span.End && Span.Begin < Owned->End))
                    continue;
                if(!(Owned->Begin <= Span.Begin && Span.End <= Owned->End))
                    return "analyzer_repair_owner_boundary_conflict";
                if(!ddisasm::pcrel::mergeConsistentEvidence(
                       Metadata.Owner, HasOwner,
                       std::optional<uint64_t>(Owned->Owner)))
                    return "analyzer_repair_code_owner_conflict";
            }
            Plan.CodeMetadata.push_back(std::move(Metadata));
        }

        // An analyzer Alignment record is independent data evidence for bytes
        // between decoded code spans.  Its loader retained only uniform runs;
        // re-read the original Module bytes and require the exact fill byte so
        // the plan remains self-contained even when stale CodeBlocks are the
        // only current view of those bytes.
        std::vector<std::tuple<uint64_t, uint64_t, uint64_t>>
            AcceptedAlignmentEvidence;
        auto Alignment = std::lower_bound(
            AnalyzerAlignmentSpans.begin(), AnalyzerAlignmentSpans.end(),
            Plan.Begin,
            [](const AnalyzerAlignmentSpan &Span, uint64_t Address) {
                return Span.Begin < Address;
            });
        if(Alignment != AnalyzerAlignmentSpans.begin())
            --Alignment;
        for(; Alignment != AnalyzerAlignmentSpans.end()
              && Alignment->Begin < Plan.End;
            ++Alignment)
        {
            if(Alignment->End <= Plan.Begin
               || Alignment->Section != SectionName)
                continue;
            const uint64_t DataBegin =
                std::max(Alignment->Begin, Plan.Begin);
            const uint64_t DataEnd = std::min(Alignment->End, Plan.End);
            bool CodeConflict = false;
            for(const AnalyzerCodeSpan &Code : Plan.CodeSpans)
                CodeConflict = CodeConflict
                    || (Code.Begin < DataEnd && DataBegin < Code.End);
            if(CodeConflict)
                return "analyzer_repair_code_data_conflict";
            for(const auto &[OtherBegin, OtherEnd, OtherFill] :
                AcceptedAlignmentEvidence)
            {
                if(OtherBegin < DataEnd && DataBegin < OtherEnd
                   && (OtherBegin != DataBegin || OtherEnd != DataEnd
                       || OtherFill != Alignment->FillByte))
                    return "analyzer_repair_alignment_conflict";
            }
            std::vector<uint8_t> RawBytes;
            RawBytes.reserve(static_cast<size_t>(DataEnd - DataBegin));
            for(uint64_t Address = DataBegin; Address < DataEnd; ++Address)
            {
                const auto Byte = Reader.read(Address, 1);
                if(!Byte)
                    return "analyzer_repair_alignment_bytes_unmapped";
                RawBytes.push_back(static_cast<uint8_t>(*Byte));
            }
            if(!ddisasm::pcrel::uniformAlignmentBytesMatch(
                   RawBytes, Alignment->FillByte))
                return "analyzer_repair_alignment_bytes_mismatch";
            AcceptedAlignmentEvidence.emplace_back(
                DataBegin, DataEnd, Alignment->FillByte);

            // PE RUNTIME_FUNCTION boundaries and exact-address symbols must
            // remain referent-backed.  Split an analyzer Alignment extent at
            // those semantic anchors before materializing DataBlocks.
            std::set<uint64_t> Cuts{DataBegin, DataEnd};
            for(auto Boundary = RuntimeFunctionBoundaries.upper_bound(DataBegin);
                Boundary != RuntimeFunctionBoundaries.end()
                    && *Boundary < DataEnd;
                ++Boundary)
                Cuts.insert(*Boundary);
            for(auto Symbol = ExactSymbols.upper_bound(DataBegin);
                Symbol != ExactSymbols.end() && Symbol->first < DataEnd;
                ++Symbol)
                Cuts.insert(Symbol->first);
            VisitIndexedSpans(
                Interval, DataBegin, DataEnd, false,
                [&](const IndexedBlockSpan &Block) {
                    if(DataBegin < Block.Begin && Block.Begin < DataEnd)
                        Cuts.insert(Block.Begin);
                    if(DataBegin < Block.End && Block.End < DataEnd)
                        Cuts.insert(Block.End);
                });
            const auto *Encodings =
                Module.getAuxData<gtirb::schema::Encodings>();
            const auto *Alignments =
                Module.getAuxData<gtirb::schema::Alignment>();
            for(auto Cut = Cuts.begin(), Next = std::next(Cut);
                Next != Cuts.end(); ++Cut, ++Next)
            {
                std::optional<std::string> Encoding;
                std::optional<uint64_t> AlignmentValue;
                bool HaveEncodingEvidence = false;
                bool HaveAlignmentEvidence = false;
                std::string DataMetadataFailure;
                VisitIndexedSpans(
                    Interval, *Cut, *Next, false,
                    [&](const IndexedBlockSpan &Indexed) {
                    if(!DataMetadataFailure.empty())
                        return;
                    const gtirb::DataBlock &Block = *Indexed.Data;
                    const uint64_t BlockBegin = Indexed.Begin;
                    std::optional<std::string> CandidateEncoding;
                    if(Encodings)
                    {
                        if(auto It = Encodings->find(Block.getUUID());
                           It != Encodings->end())
                            CandidateEncoding = It->second;
                    }
                    if(HaveEncodingEvidence
                       && Encoding != CandidateEncoding)
                    {
                        DataMetadataFailure =
                            "analyzer_repair_data_encoding_conflict";
                        return;
                    }
                    Encoding = CandidateEncoding;
                    HaveEncodingEvidence = true;
                    std::optional<uint64_t> CandidateAlignment;
                    if(Alignments && BlockBegin == *Cut)
                    {
                        if(auto It = Alignments->find(Block.getUUID());
                           It != Alignments->end())
                            CandidateAlignment = It->second;
                    }
                    if(HaveAlignmentEvidence
                       && AlignmentValue != CandidateAlignment)
                    {
                        DataMetadataFailure =
                            "analyzer_repair_data_alignment_conflict";
                        return;
                    }
                    AlignmentValue = CandidateAlignment;
                    HaveAlignmentEvidence = true;
                });
                if(!DataMetadataFailure.empty())
                    return DataMetadataFailure;
                Plan.DataSpans.push_back(
                    {*Cut, *Next, Encoding, AlignmentValue});
            }
        }
        std::sort(Plan.DataSpans.begin(), Plan.DataSpans.end(),
                  [](const AnalyzerDataSpanPlan &Left,
                     const AnalyzerDataSpanPlan &Right) {
                      return std::tie(Left.Begin, Left.End)
                           < std::tie(Right.Begin, Right.End);
                  });
        for(size_t Index = 1; Index < Plan.DataSpans.size(); ++Index)
        {
            const AnalyzerDataSpanPlan &Left = Plan.DataSpans[Index - 1];
            const AnalyzerDataSpanPlan &Right = Plan.DataSpans[Index];
            if(Left.Begin == Right.Begin && Left.End == Right.End)
            {
                if(Left.Encoding != Right.Encoding
                   || Left.Alignment != Right.Alignment)
                    return "analyzer_repair_duplicate_data_plan_conflict";
            }
            else if(Left.End > Right.Begin)
                return "analyzer_repair_data_plan_overlap";
        }
        Plan.DataSpans.erase(
            std::unique(Plan.DataSpans.begin(), Plan.DataSpans.end(),
                        [](const AnalyzerDataSpanPlan &Left,
                           const AnalyzerDataSpanPlan &Right) {
                            return Left.Begin == Right.Begin
                                && Left.End == Right.End;
                        }),
            Plan.DataSpans.end());

        const bool CandidateCoveredByCode = std::any_of(
            Plan.CodeSpans.begin(), Plan.CodeSpans.end(),
            [&](const AnalyzerCodeSpan &Span) {
                return Span.Begin <= CandidateBegin
                    && CandidateEnd <= Span.End;
            });
        if(!CandidateCoveredByCode)
            return "analyzer_repair_candidate_not_covered";
        std::optional<gtirb::DecodeMode> DecodeMode;
        for(const gtirb::CodeBlock &Block : Interval.code_blocks())
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t BlockBegin =
                static_cast<uint64_t>(*Block.getAddress());
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            if(!(BlockBegin < Plan.End && Plan.Begin < BlockEnd))
                continue;
            if(DecodeMode && *DecodeMode != Block.getDecodeMode())
                return "analyzer_repair_decode_mode_conflict";
            DecodeMode = Block.getDecodeMode();
        }
        return {};
    };

    size_t RepartitionedPcRelativeCodeSpans = 0;
    size_t MaterializedPcRelativeAlignmentSpans = 0;
    auto RepartitionCodeSpan = [&](gtirb::ByteInterval &Interval,
                                   uint64_t Begin, uint64_t End,
                                   std::optional<uint64_t> Owner,
                                   const AnalyzerRepairSpanPlan *PlannedRepair)
        -> gtirb::CodeBlock * {
        uint64_t RepairEnd = End;
        if(Owner)
        {
            const auto First = std::lower_bound(
                AnalyzerOwnedSpans.begin(), AnalyzerOwnedSpans.end(), Begin,
                [](const AnalyzerOwnedSpan &Span, uint64_t Address) {
                    return Span.Begin < Address;
                });
            std::optional<uint64_t> OwnedEnd;
            for(auto It = First;
                It != AnalyzerOwnedSpans.end() && It->Begin == Begin; ++It)
            {
                if(It->Owner != *Owner || It->End < End)
                    continue;
                if(OwnedEnd && *OwnedEnd != It->End)
                    return nullptr;
                OwnedEnd = It->End;
            }
            if(OwnedEnd)
            {
                RepairEnd = *OwnedEnd;
                AnalyzerInstructionBoundaries.insert(Begin);
                AnalyzerInstructionBoundaries.insert(RepairEnd);
            }
        }
        AnalyzerRepairSpanPlan SpanPlan;
        if(PlannedRepair)
        {
            SpanPlan = *PlannedRepair;
            if(!(SpanPlan.Begin <= Begin && RepairEnd <= SpanPlan.End))
                return nullptr;
        }
        else if(!BuildAnalyzerRepairSpanPlan(
                    Interval, Begin, RepairEnd, SpanPlan).empty())
        {
            return nullptr;
        }
        const uint64_t RepairBegin = SpanPlan.Begin;
        RepairEnd = SpanPlan.End;
        std::vector<AnalyzerCodeSpan> &RepairSpans = SpanPlan.CodeSpans;
        for(const AnalyzerCodeSpan &Span : RepairSpans)
        {
            AnalyzerInstructionBoundaries.insert(Span.Begin);
            AnalyzerInstructionBoundaries.insert(Span.End);
        }
        struct OldBlock
        {
            gtirb::CodeBlock *Block;
            uint64_t Begin;
            uint64_t End;
            gtirb::DecodeMode DecodeMode;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
            std::vector<Anchor> Anchors;
        };
        std::map<gtirb::UUID, OldBlock> OldBlocks;
        std::vector<gtirb::CodeBlock *> ExactZeroBlocks;
        auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>();
        auto *Alignments = Module.getAuxData<gtirb::schema::Alignment>();
        for(gtirb::CodeBlock &Block : Interval.code_blocks())
        {
            if(!Block.getAddress())
                continue;
            const uint64_t BlockBegin =
                static_cast<uint64_t>(*Block.getAddress());
            if(Block.getSize() == 0)
            {
                if(std::any_of(
                       RepairSpans.begin(), RepairSpans.end(),
                       [&](const AnalyzerCodeSpan &Span) {
                           return Span.Begin == BlockBegin;
                       }))
                    ExactZeroBlocks.push_back(&Block);
                continue;
            }
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            if(!(BlockBegin < RepairEnd && RepairBegin < BlockEnd))
                continue;
            OldBlock Item{&Block, BlockBegin, BlockEnd,
                          Block.getDecodeMode(), std::nullopt,
                          std::nullopt, {}};
            if(Encodings)
            {
                if(auto It = Encodings->find(Block.getUUID());
                   It != Encodings->end())
                    Item.Encoding = It->second;
            }
            if(Alignments)
            {
                if(auto It = Alignments->find(Block.getUUID());
                   It != Alignments->end())
                    Item.Alignment = It->second;
            }
            if(auto It = AnchorsByReferent.find(Block.getUUID());
               It != AnchorsByReferent.end())
                Item.Anchors = It->second;
            OldBlocks.emplace(Block.getUUID(), std::move(Item));
        }
        if(OldBlocks.empty())
            return nullptr;
        for(const auto &[Uuid, Item] : OldBlocks)
        {
            (void)Uuid;
            if(Item.Begin < RepairBegin || RepairEnd < Item.End)
                return nullptr;
        }
        const gtirb::DecodeMode DecodeMode =
            OldBlocks.begin()->second.DecodeMode;
        for(const auto &[Uuid, Item] : OldBlocks)
        {
            (void)Uuid;
            if(Item.DecodeMode != DecodeMode)
                return nullptr;
        }
        if(SpanPlan.CodeSpans.size() != SpanPlan.CodeMetadata.size())
            return nullptr;
        for(size_t Index = 0; Index < SpanPlan.CodeSpans.size(); ++Index)
        {
            const auto &Metadata = SpanPlan.CodeMetadata[Index];
            if(!Metadata.Owner)
                continue;
            auto Expected = ExpectedBlockOwners.find(
                SpanPlan.CodeSpans[Index].Begin);
            if(Expected == ExpectedBlockOwners.end()
               || Expected->second != *Metadata.Owner)
                return nullptr;
        }

        struct Replacement
        {
            OldBlock Item;
        };
        std::vector<Replacement> Replacements;
        Replacements.reserve(OldBlocks.size());
        for(auto &[Uuid, Item] : OldBlocks)
        {
            (void)Uuid;
            if(Encodings)
                Encodings->erase(Item.Block->getUUID());
            if(Alignments)
                Alignments->erase(Item.Block->getUUID());
            Interval.removeBlock(Item.Block);
            Replacements.push_back({std::move(Item)});
        }

        auto AddCodeBlock = [&](uint64_t Address, uint64_t Size,
                                gtirb::DecodeMode Mode,
                                const std::optional<std::string> &Encoding,
                                const std::optional<uint64_t> &Alignment) {
            gtirb::CodeBlock *Block = Interval.addBlock<gtirb::CodeBlock>(
                Context,
                Address - static_cast<uint64_t>(*Interval.getAddress()),
                Size, Mode);
            if(Encoding && Encodings)
                (*Encodings)[Block->getUUID()] = *Encoding;
            if(Alignment && Alignments)
                (*Alignments)[Block->getUUID()] = *Alignment;
            return Block;
        };

        gtirb::CodeBlock *Exact = nullptr;
        uint64_t ExactRequiredEnd = End;
        if(auto Instruction = ExactInstructionSizes.find(Begin);
           Instruction != ExactInstructionSizes.end()
           && Begin <= std::numeric_limits<uint64_t>::max()
                           - Instruction->second)
            ExactRequiredEnd = Begin + Instruction->second;
        std::vector<std::pair<AnalyzerCodeSpan, gtirb::CodeBlock *>>
            NewAnalyzerBlocks;
        for(size_t Index = 0; Index < RepairSpans.size(); ++Index)
        {
            const AnalyzerCodeSpan &Span = RepairSpans[Index];
            const AnalyzerCodeSpanMetadata &Metadata =
                SpanPlan.CodeMetadata[Index];
            gtirb::CodeBlock *Block = AddCodeBlock(
                Span.Begin, Span.End - Span.Begin, DecodeMode,
                Metadata.Encoding, Metadata.Alignment);
            NewAnalyzerBlocks.push_back({Span, Block});
            if(Span.Begin == Begin && Span.End >= ExactRequiredEnd)
                Exact = Block;
            if(!RecordBlockOwner(Block, Metadata.Owner))
                return nullptr;
        }
        if(!Exact)
            return nullptr;
        for(Replacement &Replacement : Replacements)
        {
            const OldBlock &Item = Replacement.Item;
            for(const Anchor &OldAnchor : Item.Anchors)
            {
                if(!OldAnchor.Symbol)
                    continue;
                gtirb::CodeBlock *Referent = nullptr;
                for(const auto &[Span, Block] : NewAnalyzerBlocks)
                {
                    const bool Matches = OldAnchor.Symbol->getAtEnd()
                        ? OldAnchor.NamedAddress == Span.End
                        : OldAnchor.NamedAddress == Span.Begin;
                    if(Matches)
                    {
                        Referent = Block;
                        break;
                    }
                }
                if(!Referent)
                {
                    const bool WasAtEnd = OldAnchor.Symbol->getAtEnd();
                    OldAnchor.Symbol->setAddress(
                        gtirb::Addr(OldAnchor.NamedAddress));
                    OldAnchor.Symbol->setAtEnd(false);
                    if(WasAtEnd)
                        PendingDataAtEndAnchors[OldAnchor.NamedAddress]
                            .push_back(OldAnchor.Symbol);
                    continue;
                }
                OldAnchor.Symbol->setReferent(Referent);
                AnchorsByReferent[Referent->getUUID()].push_back(
                    {OldAnchor.NamedAddress, OldAnchor.Symbol});
            }
        }
        for(const auto &[Span, Block] : NewAnalyzerBlocks)
        {
            CarveDataSpan(Interval, Span.Begin, Span.End);
            BindExactSymbolsToBlock(Block);
        }
        for(const AnalyzerDataSpanPlan &Span : SpanPlan.DataSpans)
        {
            CarveDataSpan(Interval, Span.Begin, Span.End);
            gtirb::DataBlock *Block = Interval.addBlock<gtirb::DataBlock>(
                Context,
                Span.Begin
                    - static_cast<uint64_t>(*Interval.getAddress()),
                Span.End - Span.Begin);
            if(Span.Encoding && Encodings)
                (*Encodings)[Block->getUUID()] = *Span.Encoding;
            if(Span.Alignment && Alignments)
                (*Alignments)[Block->getUUID()] = *Span.Alignment;
            BindExactSymbolsToDataBlock(Block);
            ++MaterializedPcRelativeAlignmentSpans;
        }
        for(gtirb::CodeBlock *ZeroBlock : ExactZeroBlocks)
        {
            const bool StillReferenced = std::any_of(
                Module.symbols().begin(), Module.symbols().end(),
                [&](const gtirb::Symbol &Symbol) {
                    return Symbol.getReferent<gtirb::CodeBlock>() == ZeroBlock;
                });
            if(StillReferenced)
                continue;
            if(Encodings)
                Encodings->erase(ZeroBlock->getUUID());
            if(Alignments)
                Alignments->erase(ZeroBlock->getUUID());
            AnchorsByReferent.erase(ZeroBlock->getUUID());
            Interval.removeBlock(ZeroBlock);
        }
        if(!RecordBlockOwner(Exact, Owner))
            return nullptr;
        ++RepartitionedPcRelativeCodeSpans;
        return Exact;
    };

    auto EnsureCodeBlock = [&](uint64_t Address, uint64_t Size,
                               bool SplitInternal,
                               std::optional<uint64_t> Owner,
                               const std::optional<gtirb::UUID> &PlannedInterval,
                               const AnalyzerRepairSpanPlan *PlannedRepair)
        -> gtirb::CodeBlock * {
        gtirb::ByteInterval *Interval = FindExecutableInterval(Address, Size);
        if(!Interval
           || (PlannedInterval
               && !ddisasm::pcrel::plannedIdentityMatches(
                   *PlannedInterval, Interval->getUUID())))
            return nullptr;
        gtirb::CodeBlock *Exact = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Address)))
        {
            if(Block.getSize() == 0)
                continue;
            if(Exact && Exact != &Block)
                return nullptr;
            Exact = &Block;
        }
        if(Exact)
        {
            if(Exact->getSize() >= Size)
            {
                CarveDataSpan(*Interval, Address, Address + Size);
                const uint64_t ReplacementEnd = Address + Size;
                if(PendingDataAtEndAnchors.count(ReplacementEnd) != 0
                   && Address + Exact->getSize() != ReplacementEnd)
                {
                    const uint64_t OldEnd = Address + Exact->getSize();
                    if(!(Address < ReplacementEnd
                         && ReplacementEnd < OldEnd))
                        return nullptr;
                    const gtirb::UUID LeftUuid = Exact->getUUID();
                    const gtirb::DecodeMode DecodeMode =
                        Exact->getDecodeMode();
                    auto *Encodings =
                        Module.getAuxData<gtirb::schema::Encodings>();
                    auto *Alignments =
                        Module.getAuxData<gtirb::schema::Alignment>();
                    std::optional<std::string> Encoding;
                    if(Encodings)
                    {
                        if(auto It = Encodings->find(LeftUuid);
                           It != Encodings->end())
                            Encoding = It->second;
                    }
                    struct CodeSymbolSnapshot
                    {
                        gtirb::Symbol *Symbol;
                        uint64_t Address;
                        bool AtEnd;
                    };
                    std::vector<CodeSymbolSnapshot> Symbols;
                    for(gtirb::Symbol &Symbol : Module.symbols())
                    {
                        if(Symbol.getReferent<gtirb::CodeBlock>() != Exact
                           || !Symbol.getAddress())
                            continue;
                        Symbols.push_back(
                            {&Symbol,
                             static_cast<uint64_t>(*Symbol.getAddress()),
                             Symbol.getAtEnd()});
                    }
                    Exact->setSize(ReplacementEnd - Address);
                    gtirb::CodeBlock *Right =
                        Interval->addBlock<gtirb::CodeBlock>(
                            Context,
                            ReplacementEnd
                                - static_cast<uint64_t>(
                                      *Interval->getAddress()),
                            OldEnd - ReplacementEnd, DecodeMode);
                    if(Encoding && Encodings)
                        (*Encodings)[Right->getUUID()] = *Encoding;
                    (void)Alignments;
                    for(const CodeSymbolSnapshot &Snapshot : Symbols)
                    {
                        if(ddisasm::pcrel::moveSymbolToRightSplit(
                               Snapshot.AtEnd, Snapshot.Address,
                               ReplacementEnd))
                            Snapshot.Symbol->setReferent(Right);
                        Snapshot.Symbol->setAtEnd(Snapshot.AtEnd);
                    }
                }
                BindExactSymbolsToBlock(Exact);
                return (!SplitInternal || RecordBlockOwner(Exact, Owner))
                    ? Exact : nullptr;
            }
            // A stale boundary splits the analyzer-proven instruction.  The
            // immutable geometry plan classifies this as repartition below.
            Exact = nullptr;
        }

        gtirb::CodeBlock *Containing = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t BlockBegin =
                static_cast<uint64_t>(*Block.getAddress());
            const uint64_t BlockEnd = BlockBegin + Block.getSize();
            if(!(BlockBegin < Address && Address < BlockEnd))
                continue;
            if(Containing && Containing != &Block)
                return nullptr;
            Containing = &Block;
        }
        if(Containing
           && !ddisasm::pcrel::spanFits(
               Address, Size,
               static_cast<uint64_t>(*Containing->getAddress())
                   + Containing->getSize()))
        {
            if(PlannedInterval && !PlannedRepair)
                return nullptr;
            return RepartitionCodeSpan(
                *Interval, Address, Address + Size, Owner, PlannedRepair);
        }
        if(Containing && !SplitInternal)
        {
            return Containing;
        }
        if(Containing)
        {
            const uint64_t BlockBegin =
                static_cast<uint64_t>(*Containing->getAddress());
            const uint64_t BlockEnd = BlockBegin + Containing->getSize();
            const gtirb::DecodeMode DecodeMode = Containing->getDecodeMode();
            const gtirb::UUID LeftUuid = Containing->getUUID();
            Containing->setSize(Address - BlockBegin);
            gtirb::CodeBlock *Right = Interval->addBlock<gtirb::CodeBlock>(
                Context,
                Address - static_cast<uint64_t>(*Interval->getAddress()),
                BlockEnd - Address, DecodeMode);
            if(auto *Encodings = Module.getAuxData<gtirb::schema::Encodings>())
            {
                if(auto It = Encodings->find(LeftUuid);
                   It != Encodings->end())
                    (*Encodings)[Right->getUUID()] = It->second;
            }
            if(auto It = AnchorsByReferent.find(LeftUuid);
               It != AnchorsByReferent.end())
            {
                std::vector<Anchor> LeftAnchors;
                for(const Anchor &ExistingAnchor : It->second)
                {
                    if(ExistingAnchor.NamedAddress >= Address
                       && ExistingAnchor.Symbol)
                    {
                        ExistingAnchor.Symbol->setReferent(Right);
                        AnchorsByReferent[Right->getUUID()].push_back(
                            ExistingAnchor);
                    }
                    else
                        LeftAnchors.push_back(ExistingAnchor);
                }
                It->second = std::move(LeftAnchors);
            }
            CarveDataSpan(*Interval, Address, Address + Size);
            ++SplitConditionalTargetBlocks;
            BindExactSymbolsToBlock(Right);
            return RecordBlockOwner(Right, Owner) ? Right : nullptr;
        }

        bool HasPartialCodeOverlap = false;
        std::set<gtirb::UUID> SeenPartialBlocks;
        VisitIndexedSpans(
            *Interval, Address, Address + Size, true,
            [&](const IndexedBlockSpan &Span) {
                if(Span.Begin != Span.End
                   && SeenPartialBlocks.insert(Span.Block).second)
                    HasPartialCodeOverlap = true;
            });
        if(HasPartialCodeOverlap)
        {
            if(PlannedInterval && !PlannedRepair)
                return nullptr;
            return RepartitionCodeSpan(
                *Interval, Address, Address + Size, Owner, PlannedRepair);
        }
        if(CarveDataSpan(*Interval, Address, Address + Size))
            ++CarvedPcRelativeInstructions;
        gtirb::CodeBlock *Block = Interval->addBlock<gtirb::CodeBlock>(
            Context,
            Address - static_cast<uint64_t>(*Interval->getAddress()), Size,
            gtirb::DecodeMode::Default);
        BindExactSymbolsToBlock(Block);
        return RecordBlockOwner(Block, Owner) ? Block : nullptr;
    };

    auto CreateExactJumpTarget = [&](uint64_t Target, bool RequireBlock,
                                     std::optional<uint64_t> Owner)
        -> gtirb::Symbol * {
        gtirb::CodeBlock *TargetBlock = nullptr;
        if(RequireBlock)
        {
            auto Size = ExactInstructionSizes.find(Target);
            if(Size == ExactInstructionSizes.end())
                return nullptr;
            TargetBlock = EnsureCodeBlock(
                Target, Size->second, true, Owner, std::nullopt, nullptr);
            if(!TargetBlock)
                return nullptr;
        }
        else
        {
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksAt(gtirb::Addr(Target)))
            {
                if(Block.getSize() == 0)
                    continue;
                if(TargetBlock && TargetBlock != &Block)
                    return nullptr;
                TargetBlock = &Block;
            }
            if(!TargetBlock && !FindExecutableInterval(Target, 1))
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
        else
            Symbol->setAddress(gtirb::Addr(Target));
        ExactSymbols[Target].push_back(Symbol);
        LocalTargets[Target] = Symbol;
        if(TargetBlock)
            AnchorsByReferent[TargetBlock->getUUID()].push_back({Target, Symbol});
        return Symbol;
    };

    auto CreateContainingAnchor = [&](uint64_t Target)
        -> std::optional<Anchor> {
        gtirb::CodeBlock *Code = nullptr;
        gtirb::DataBlock *Data = nullptr;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            if(Code && Code != &Block)
                return std::nullopt;
            Code = &Block;
        }
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Target)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            if(Data && Data != &Block)
                return std::nullopt;
            Data = &Block;
        }
        if((Code != nullptr) == (Data != nullptr))
            return std::nullopt;
        const uint64_t Address = Code
            ? static_cast<uint64_t>(*Code->getAddress())
            : static_cast<uint64_t>(*Data->getAddress());
        std::ostringstream Name;
        Name << ".L_" << std::hex << Address;
        gtirb::Symbol *Symbol =
            findSymbol(Module, gtirb::Addr(Address), Name.str());
        if(!Symbol)
            Symbol = Module.addSymbol(Context, gtirb::Addr(Address), Name.str());
        Symbol->setAtEnd(false);
        if(Code)
            Symbol->setReferent(Code);
        else
            Symbol->setReferent(Data);
        ExactSymbols[Address].push_back(Symbol);
        LocalTargets[Address] = Symbol;
        const gtirb::UUID Referent =
            Code ? Code->getUUID() : Data->getUUID();
        AnchorsByReferent[Referent].push_back({Address, Symbol});
        return Anchor{Address, Symbol};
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

    auto ResolveTarget = [&](uint64_t Target, const std::string &Kind,
                              uint64_t Instruction,
                              std::optional<uint64_t> PlannedOwner,
                              bool RequireExactCodeAnchor)
        -> std::optional<Anchor> {
        (void)Instruction;
        const bool IsConditional = Kind == "jcc8" || Kind == "jcc32";
        const bool IsCodeControl =
            RequireExactCodeAnchor || IsConditional || Kind == "call"
            || Kind == "jump";
        if(IsCodeControl)
        {
            const std::optional<uint64_t> Owner = PlannedOwner;

            auto ExactCodeAnchor = [&](gtirb::Symbol *Symbol)
                -> std::optional<Anchor> {
                if(!Symbol || Symbol->getAtEnd())
                    return std::nullopt;
                auto *Code = Symbol->getReferent<gtirb::CodeBlock>();
                if(!Code || !Code->getAddress()
                   || static_cast<uint64_t>(*Code->getAddress()) != Target
                   || !RecordBlockOwner(Code, Owner))
                    return std::nullopt;
                return Anchor{Target, Symbol};
            };
            if(Kind == "call")
            {
                if(auto It = FunctionTargets.find(Target);
                   It != FunctionTargets.end())
                {
                    if(auto Anchor = ExactCodeAnchor(It->second))
                        return Anchor;
                }
            }
            else if(auto It = LocalTargets.find(Target);
                    It != LocalTargets.end())
            {
                if(auto Anchor = ExactCodeAnchor(It->second))
                    return Anchor;
            }
            if(gtirb::Symbol *Symbol =
                   CreateExactJumpTarget(Target, true, Owner))
                return Anchor{Target, Symbol};
            return std::nullopt;
        }
        if(auto It = ExactSymbols.find(Target); It != ExactSymbols.end())
        {
            for(gtirb::Symbol *Symbol : It->second)
            {
                if(Symbol && !Symbol->getAtEnd()
                   && (Symbol->getReferent<gtirb::CodeBlock>()
                       || Symbol->getReferent<gtirb::DataBlock>()
                       || (Target == PreferredImageBase
                           && Symbol->getName() == "__ImageBase")))
                    return Anchor{Target, Symbol};
            }
        }
        if(Target == PreferredImageBase && PreferredImageBaseSymbol)
            return Anchor{Target, PreferredImageBaseSymbol};
        if(PreferredImageBaseSymbol && Target >= PreferredImageBase
           && Target < FirstMappedAddress)
            return Anchor{PreferredImageBase, PreferredImageBaseSymbol};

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
        if(Best)
            return Best;
        return CreateContainingAnchor(Target);
    };

    size_t Recovered = 0;
    size_t MarkedBranches = 0;
    size_t MaterializedConditionalExpressions = 0;
    size_t MaterializedJneExpressions = 0;
    std::set<uint64_t> ProcessedConditionalOperands;
    size_t ProcessedPcRelative = 0;
    size_t CorrectExistingPcRelative = 0;
    size_t ReplacedPcRelative = 0;
    size_t CreatedPcRelative = 0;
    struct PreflightFailure
    {
        uint64_t Instruction;
        std::string Bytes;
        uint64_t Operand;
        uint64_t Width;
        uint64_t Target;
        std::string Owner;
        std::string Blocks;
        std::string Expressions;
        std::string FailureClass;
    };
    std::vector<PreflightFailure> PreflightFailures;
    std::map<std::string, size_t> PreflightFailureCounts;
    size_t ValidatedPcRelative = 0;

    auto InstructionBytesText = [&](uint64_t Instruction, uint64_t Size) {
        std::ostringstream Text;
        Text << std::hex << std::setfill('0');
        for(uint64_t Index = 0; Index < Size; ++Index)
        {
            const auto Byte = Reader.read(Instruction + Index, 1);
            if(!Byte)
                return std::string("unmapped");
            Text << std::setw(2) << static_cast<unsigned>(*Byte & 0xff);
        }
        return Text.str();
    };
    auto BlockSummary = [&](uint64_t Address) {
        size_t CodeAt = 0, CodeOn = 0, DataAt = 0, DataOn = 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Address)))
            CodeAt += Block.getSize() != 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Address)))
            CodeOn += Block.getSize() != 0;
        for(const gtirb::DataBlock &Block :
            Module.findDataBlocksAt(gtirb::Addr(Address)))
            DataAt += Block.getSize() != 0;
        for(const gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Address)))
            DataOn += Block.getSize() != 0;
        std::ostringstream Text;
        Text << "code_at=" << CodeAt << ",code_on=" << CodeOn
             << ",data_at=" << DataAt << ",data_on=" << DataOn;
        return Text.str();
    };
    auto ExpressionSummary = [&](uint64_t Operand) {
        std::ostringstream Text;
        size_t Count = 0;
        for(gtirb::ByteInterval &Interval :
            Module.findByteIntervalsOn(gtirb::Addr(Operand)))
        {
            if(!Interval.getAddress())
                continue;
            const uint64_t Offset =
                Operand - static_cast<uint64_t>(*Interval.getAddress());
            for(auto Expression :
                Interval.findSymbolicExpressionsAtOffset(Offset))
            {
                if(Count++ != 0)
                    Text << ';';
                if(const auto *Value = std::get_if<gtirb::SymAddrConst>(
                       &Expression.getSymbolicExpression()))
                {
                    Text << "SAC:";
                    if(Value->Sym)
                        Text << Value->Sym->getName();
                    else
                        Text << "null";
                    Text << ':' << Value->Offset << ":attrs="
                         << Value->Attributes.size();
                }
                else if(std::get_if<gtirb::SymAddrAddr>(
                            &Expression.getSymbolicExpression()))
                    Text << "SAA";
                else
                    Text << "unknown";
            }
        }
        if(Count == 0)
            return std::string("none");
        return Text.str();
    };
    auto CanEnsureCodeBlock = [&](uint64_t Address, uint64_t Size,
                                  bool SplitInternal) -> std::string {
        gtirb::ByteInterval *Interval = FindExecutableInterval(Address, Size);
        if(!Interval)
            return "missing_or_ambiguous_executable_interval";
        size_t Exact = 0;
        bool ExactCovers = false;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Address)))
        {
            if(Block.getSize() == 0)
                continue;
            ++Exact;
            ExactCovers = Block.getSize() >= Size;
        }
        if(Exact > 1)
            return "ambiguous_exact_code_blocks";
        if(Exact == 1 && ExactCovers)
            return {};
        size_t Containing = 0;
        bool ContainingCrossesBoundary = false;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin < Address && Address < End)
            {
                ++Containing;
                if(!ddisasm::pcrel::spanFits(Address, Size, End))
                    ContainingCrossesBoundary = true;
            }
        }
        if(Containing > 1)
            return "ambiguous_containing_code_blocks";
        if(Containing == 1 && !ContainingCrossesBoundary)
            return {};
        std::optional<gtirb::DecodeMode> PartialDecodeMode;
        std::set<gtirb::UUID> SeenPartialBlocks;
        bool DecodeModeConflict = false;
        VisitIndexedSpans(
            *Interval, Address, Address + Size, true,
            [&](const IndexedBlockSpan &Span) {
                if(Span.Begin == Span.End
                   || !SeenPartialBlocks.insert(Span.Block).second)
                    return;
                const gtirb::DecodeMode Mode = Span.Code->getDecodeMode();
                DecodeModeConflict = DecodeModeConflict
                    || (PartialDecodeMode && *PartialDecodeMode != Mode);
                if(!PartialDecodeMode)
                    PartialDecodeMode = Mode;
            });
        if(DecodeModeConflict)
            return "partial_code_block_decode_mode_conflict";
        if(PartialDecodeMode)
        {
            AnalyzerRepairSpanPlan Plan;
            if(const std::string Failure = BuildAnalyzerRepairSpanPlan(
                   *Interval, Address, Address + Size, Plan);
               !Failure.empty())
                return Failure;
        }
        return {};
    };
    auto PlannedCodeAction = [&](uint64_t Address, uint64_t Size,
                                 bool SplitInternal) {
        size_t Exact = 0;
        bool ExactCovers = false;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Address)))
        {
            if(Block.getSize() != 0)
            {
                ++Exact;
                ExactCovers = Block.getSize() >= Size;
            }
        }
        if(Exact > 1)
            return ddisasm::pcrel::BlockAction::Reject;
        if(Exact == 1 && ExactCovers)
            return ddisasm::pcrel::BlockAction::Reuse;

        size_t Containing = 0;
        bool ContainingCovers = false;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Address)))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            const uint64_t End = Begin + Block.getSize();
            if(Begin < Address && Address < End)
            {
                ++Containing;
                ContainingCovers =
                    ddisasm::pcrel::spanFits(Address, Size, End);
            }
        }
        if(Containing == 1 && ContainingCovers)
            return SplitInternal ? ddisasm::pcrel::BlockAction::Split
                                 : ddisasm::pcrel::BlockAction::Reuse;

        bool PartialCode = false, DataOverlap = false;
        if(gtirb::ByteInterval *IndexedInterval =
               FindExecutableInterval(Address, Size))
        {
            VisitIndexedSpans(
                *IndexedInterval, Address, Address + Size, true,
                [&](const IndexedBlockSpan &Span) {
                    PartialCode = PartialCode || Span.Begin != Span.End;
                });
            VisitIndexedSpans(
                *IndexedInterval, Address, Address + Size, false,
                [&](const IndexedBlockSpan &) { DataOverlap = true; });
        }
        return ddisasm::pcrel::blockAction(
            true, 0, Containing, PartialCode, DataOverlap);
    };
    auto AnalyzerOwnedPlanSize = [&](uint64_t Address, uint64_t Size,
                                     std::optional<uint64_t> Owner) {
        if(!Owner)
            return Size;
        const auto First = std::lower_bound(
            AnalyzerOwnedSpans.begin(), AnalyzerOwnedSpans.end(), Address,
            [](const AnalyzerOwnedSpan &Span, uint64_t Value) {
                return Span.Begin < Value;
            });
        std::optional<uint64_t> Result;
        for(auto It = First;
            It != AnalyzerOwnedSpans.end() && It->Begin == Address; ++It)
        {
            if(It->Owner != *Owner || It->End < Address + Size)
                continue;
            const uint64_t Candidate = It->End - Address;
            if(Result && *Result != Candidate)
                return Size;
            Result = Candidate;
        }
        return Result.value_or(Size);
    };

    struct PcRelativeCandidatePlan
    {
        uint64_t Instruction;
        uint64_t InstructionSize;
        uint64_t Operand;
        uint64_t Width;
        uint64_t Target;
        std::string Kind;
        gtirb::UUID OperandInterval;
        std::optional<uint64_t> SourceOwner;
        std::optional<uint64_t> TargetOwner;
        bool SourceOwnerlessComponent;
        bool OwnerlessComponent;
        bool RequireExactCodeAnchor;
        bool RequireExactDataAnchor;
    };
    struct GeometryRequest
    {
        uint64_t Address;
        uint64_t Size;
        std::optional<uint64_t> Owner;
        uint64_t Instruction;
        uint64_t InstructionSize;
        uint64_t Operand;
        uint64_t Width;
        uint64_t Target;
        size_t CandidateIndex;
    };
    struct GeometryPlan
    {
        uint64_t Address;
        uint64_t Size;
        std::optional<uint64_t> Owner;
        uint64_t Instruction;
        uint64_t InstructionSize;
        uint64_t Operand;
        uint64_t Width;
        uint64_t Target;
        size_t CandidateIndex;
        std::optional<gtirb::UUID> Interval;
        std::optional<AnalyzerRepairSpanPlan> Repair;
        std::optional<AnalyzerRepairSpanPlan> CanonicalUnion;
        uint64_t ExpandedBegin;
        uint64_t ExpandedEnd;
        std::vector<gtirb::UUID> OldCodeBlocks;
        std::vector<gtirb::UUID> OldDataBlocks;
        std::vector<GeometryRequest> Requests;
    };
    std::vector<PcRelativeCandidatePlan> PcRelativePlans;
    std::map<uint64_t, GeometryPlan> GeometryPlans;
    auto AddPreflightFailure = [&](uint64_t Instruction, uint64_t Size,
                                   uint64_t Operand, uint64_t Width,
                                   uint64_t Target,
                                   std::optional<uint64_t> Owner,
                                   const std::string &FailureClass) {
        std::ostringstream OwnerText;
        if(Owner)
            OwnerText << "0x" << std::hex << *Owner;
        else
            OwnerText << "none";
        PreflightFailures.push_back(
            {Instruction, InstructionBytesText(Instruction, Size), Operand,
             Width, Target, OwnerText.str(),
             "source{" + BlockSummary(Instruction) + "},target{" +
                 BlockSummary(Target) + "}",
             ExpressionSummary(Operand), FailureClass});
        ++PreflightFailureCounts[FailureClass];
    };
    auto RegisterGeometryPlan = [&](size_t CandidateIndex, uint64_t Address,
                                     uint64_t Size, uint64_t ExactSize,
                                     std::optional<uint64_t> Owner,
                                     const PcRelativeCandidatePlan &Candidate) {
        GeometryPlan Item{Address, Size, Owner, Candidate.Instruction,
                          Candidate.InstructionSize, Candidate.Operand,
                          Candidate.Width, Candidate.Target, CandidateIndex,
                          std::nullopt, std::nullopt, std::nullopt, Address,
                          Address + Size, {}, {},
                          {{Address, ExactSize, Owner, Candidate.Instruction,
                            Candidate.InstructionSize, Candidate.Operand,
                            Candidate.Width, Candidate.Target,
                            CandidateIndex}}};
        auto [It, Inserted] = GeometryPlans.emplace(Address, Item);
        if(!Inserted)
        {
            if(It->second.Size != Size)
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width, Candidate.Target,
                    Candidate.SourceOwner,
                    "planned_geometry_size_conflict");
            if(ddisasm::pcrel::ownerAssignmentsConflict(
                   It->second.Owner, Owner))
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width, Candidate.Target,
                    Owner, "planned_block_owner_conflict");
            else if(!It->second.Owner && Owner)
                It->second.Owner = Owner;
            const bool KnownRequest = std::any_of(
                It->second.Requests.begin(), It->second.Requests.end(),
                [&](const GeometryRequest &Request) {
                    return Request.CandidateIndex == CandidateIndex
                        && Request.Address == Address
                        && Request.Size == ExactSize;
                });
            if(!KnownRequest)
                It->second.Requests.push_back(
                    {Address, ExactSize, Owner, Candidate.Instruction,
                     Candidate.InstructionSize, Candidate.Operand,
                     Candidate.Width, Candidate.Target, CandidateIndex});
        }
    };

    std::set<uint64_t> InferredFunctionEntries;
    if(souffle::Relation *Functions =
           Program.getRelation("function_inference.function_entry_name"))
    {
        for(auto &Tuple : *Functions)
        {
            gtirb::Addr Entry;
            std::string Name;
            Tuple >> Entry >> Name;
            const uint64_t Address = static_cast<uint64_t>(Entry);
            InferredFunctionEntries.insert(Address);
            (void)Name;
        }
    }
    std::set<uint64_t> AnalyzerFunctionEntries;
    if(souffle::Relation *Functions =
           Program.getRelation("analyzer_function_entry_final"))
        for(auto &Tuple : *Functions)
        {
            gtirb::Addr Entry;
            Tuple >> Entry;
            AnalyzerFunctionEntries.insert(
                static_cast<uint64_t>(Entry));
        }
    std::map<uint64_t, uint64_t> AnalyzerSelfBlockSizes;
    std::set<uint64_t> AmbiguousSelfBlockSizes;
    for(const AnalyzerOwnedSpan &Span : AnalyzerOwnedSpans)
    {
        if(Span.Begin != Span.Owner)
            continue;
        const uint64_t Size = Span.End - Span.Begin;
        auto [It, Inserted] =
            AnalyzerSelfBlockSizes.emplace(Span.Begin, Size);
        if(!Inserted && It->second != Size)
            AmbiguousSelfBlockSizes.insert(Span.Begin);
    }
    for(uint64_t Entry : AmbiguousSelfBlockSizes)
        AnalyzerSelfBlockSizes.erase(Entry);
    std::map<uint64_t,
             const ddisasm::exact_target::PlannedFunctionEntry *>
        PlannedAnalyzerFunctionByEntry;
    for(const ddisasm::exact_target::PlannedFunctionEntry &Function :
        PlannedAnalyzerFunctions)
        PlannedAnalyzerFunctionByEntry.emplace(Function.Entry, &Function);

    auto FindUniqueOperandInterval = [&](uint64_t Operand, uint64_t Width)
        -> std::optional<gtirb::UUID> {
        size_t Count = 0;
        std::optional<gtirb::UUID> Result;
        for(const gtirb::ByteInterval &Interval :
            Module.findByteIntervalsOn(gtirb::Addr(Operand)))
        {
            if(!Interval.getAddress()
               || Operand + Width
                      > static_cast<uint64_t>(*Interval.getAddress())
                            + Interval.getSize())
                continue;
            ++Count;
            Result = Interval.getUUID();
        }
        return Count == 1 ? Result : std::nullopt;
    };

    auto HasDataAnchor = [&](uint64_t Target) {
        if(auto Symbols = ExactSymbols.find(Target); Symbols != ExactSymbols.end())
        {
            for(const gtirb::Symbol *Symbol : Symbols->second)
            {
                if(Symbol && !Symbol->getAtEnd()
                   && (Symbol->getReferent<gtirb::CodeBlock>()
                       || Symbol->getReferent<gtirb::DataBlock>()
                       || (Target == PreferredImageBase
                           && Symbol->getName() == "__ImageBase")))
                    return true;
            }
        }
        if(ddisasm::pcrel::isHeaderProxyTarget(
               Target, PreferredImageBase, FirstMappedAddress,
               PreferredImageBaseSymbol != nullptr))
            return true;
        auto InspectBlocks = [&](const auto &Blocks) {
            for(const auto &Block : Blocks)
            {
                auto Anchors = AnchorsByReferent.find(Block.getUUID());
                if(Anchors == AnchorsByReferent.end())
                    continue;
                for(const Anchor &Candidate : Anchors->second)
                {
                    if(Candidate.NamedAddress <= Target && Candidate.Symbol
                       && !Candidate.Symbol->getAtEnd())
                        return true;
                }
            }
            return false;
        };
        if(InspectBlocks(Module.findCodeBlocksOn(gtirb::Addr(Target)))
           || InspectBlocks(Module.findDataBlocksOn(gtirb::Addr(Target))))
            return true;
        size_t PositiveCode = 0, PositiveData = 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Target)))
            PositiveCode += Block.getSize() != 0;
        for(const gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Target)))
            PositiveData += Block.getSize() != 0;
        return PositiveCode + PositiveData == 1;
    };
    auto MappedTargetIntervalCount = [&](uint64_t Target) {
        size_t Count = 0;
        for(const gtirb::ByteInterval &Interval :
            Module.findByteIntervalsOn(gtirb::Addr(Target)))
            if(Interval.getAddress() && Interval.getSize() != 0
               && static_cast<uint64_t>(*Interval.getAddress()) <= Target
               && Target < static_cast<uint64_t>(*Interval.getAddress())
                               + Interval.getSize())
                ++Count;
        return Count;
    };
    auto HasUniqueExactPositiveDataBlock = [&](uint64_t Target) {
        size_t Count = 0;
        for(const gtirb::DataBlock &Block :
            Module.findDataBlocksAt(gtirb::Addr(Target)))
            Count += Block.getSize() != 0;
        return Count == 1;
    };
    std::vector<std::pair<uint64_t, uint64_t>> ProvenInlineRvaDataSpans;
    std::map<uint64_t, uint64_t> InlineRvaCountByReference;
    if(auto *Tables =
           Program.getRelation("analyzer_ida_inline_rva_jump_table"))
        for(auto &Tuple : *Tables)
        {
            gtirb::Addr Jump, TableStart, Reference;
            uint64_t Count;
            Tuple >> Jump >> TableStart >> Count >> Reference;
            (void)Jump;
            const uint64_t Begin = static_cast<uint64_t>(TableStart);
            if(Count != 0 && Count <= 4096
               && Begin <= std::numeric_limits<uint64_t>::max() - Count * 4)
                ProvenInlineRvaDataSpans.emplace_back(
                    Begin, Begin + Count * 4);
            const uint64_t Ref = static_cast<uint64_t>(Reference);
            auto [It, Inserted] =
                InlineRvaCountByReference.emplace(Ref, Count);
            if(!Inserted && It->second != Count)
                It->second = 0;
        }
    if(auto *Operands = Program.getRelation(
           "analyzer_ida_inline_rva_jump_table_operand"))
        for(auto &Tuple : *Operands)
        {
            gtirb::Addr Operand, Reference, Destination;
            Tuple >> Operand >> Reference >> Destination;
            (void)Operand;
            const auto Count = InlineRvaCountByReference.find(
                static_cast<uint64_t>(Reference));
            const uint64_t Begin = static_cast<uint64_t>(Destination);
            if(Count != InlineRvaCountByReference.end()
               && Count->second != 0
               && Begin <= std::numeric_limits<uint64_t>::max() - Count->second)
                ProvenInlineRvaDataSpans.emplace_back(
                    Begin, Begin + Count->second);
        }
    if(auto *Predecessors = Program.getRelation(
           "analyzer_ida_inline_rva_jump_table_predecessor"))
        for(auto &Tuple : *Predecessors)
        {
            gtirb::Addr Jump, TableStart, Reference, Entry, Destination;
            Tuple >> Jump >> TableStart >> Reference >> Entry >> Destination;
            (void)Jump;
            (void)TableStart;
            (void)Reference;
            (void)Destination;
            const uint64_t Begin = static_cast<uint64_t>(Entry);
            if(Begin <= std::numeric_limits<uint64_t>::max() - 4)
                ProvenInlineRvaDataSpans.emplace_back(Begin, Begin + 4);
        }
    std::sort(ProvenInlineRvaDataSpans.begin(),
              ProvenInlineRvaDataSpans.end());
    std::vector<std::pair<uint64_t, uint64_t>> MergedInlineRvaDataSpans;
    for(const auto &[Begin, End] : ProvenInlineRvaDataSpans)
    {
        if(Begin >= End)
            continue;
        if(MergedInlineRvaDataSpans.empty()
           || MergedInlineRvaDataSpans.back().second < Begin)
            MergedInlineRvaDataSpans.emplace_back(Begin, End);
        else
            MergedInlineRvaDataSpans.back().second = std::max(
                MergedInlineRvaDataSpans.back().second, End);
    }
    auto IsProvenInlineRvaDataSource = [&](uint64_t Address, uint64_t Size) {
        if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
            return false;
        auto Span = std::upper_bound(
            MergedInlineRvaDataSpans.begin(),
            MergedInlineRvaDataSpans.end(), Address,
            [](uint64_t Value, const auto &Item) {
                return Value < Item.first;
            });
        if(Span == MergedInlineRvaDataSpans.begin())
            return false;
        --Span;
        return Span->first <= Address && Address + Size <= Span->second;
    };

    for(const FactFailure &Failure : FactFailures)
        AddPreflightFailure(
            Failure.Instruction, Failure.InstructionSize, Failure.Operand,
            Failure.Width, Failure.Target, Failure.Owner,
            Failure.FailureClass);

    std::set<std::pair<uint64_t, std::string>> PreflightSeen;
    std::set<uint64_t> ImageRelativeDataExpressionSources;
    for(const gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        const uint64_t Begin =
            static_cast<uint64_t>(*Interval.getAddress());
        for(const auto Element : Interval.symbolic_expressions())
        {
            const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                &Element.getSymbolicExpression());
            if(!Value || Value->Scale != 1 || !Value->Sym2
               || Value->Sym2->getName() != "__ImageBase"
               || Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0)
                continue;
            if(Begin <= std::numeric_limits<uint64_t>::max()
                            - Element.getOffset())
                ImageRelativeDataExpressionSources.insert(
                    Begin + Element.getOffset());
        }
    }
    std::set<uint64_t> PositiveCodeBlockStarts;
    for(const gtirb::CodeBlock &Block : Module.code_blocks())
        if(Block.getAddress() && Block.getSize() != 0)
            PositiveCodeBlockStarts.insert(
                static_cast<uint64_t>(*Block.getAddress()));
    size_t SuppressedInlineRvaDataCandidates = 0;
    size_t SuppressedInlineRvaConditionalCandidates = 0;
    size_t SuppressedInlineRvaJneCandidates = 0;
    size_t SuppressedFunctionEntryOverlapCandidates = 0;
    size_t SuppressedFunctionEntryOverlapConditionalCandidates = 0;
    size_t SuppressedFunctionEntryOverlapJneCandidates = 0;
    size_t SuppressedImageRelativeDataCandidates = 0;
    size_t SuppressedImageRelativeDataConditionalCandidates = 0;
    size_t SuppressedImageRelativeDataJneCandidates = 0;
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
        if(!PreflightSeen.emplace(Operand, Kind).second)
            continue;
        ++ValidatedPcRelative;
        if(ImageRelativeDataExpressionSources.count(Instruction) != 0)
        {
            ++SuppressedImageRelativeDataCandidates;
            SuppressedImageRelativeDataConditionalCandidates +=
                Kind == "jcc8" || Kind == "jcc32";
            SuppressedImageRelativeDataJneCandidates +=
                JneOperands.count(Operand) != 0;
            continue;
        }
        bool OverlapsMaterialInferredFunctionEntry = false;
        if(InstructionSize != 0
           && Instruction
                  <= std::numeric_limits<uint64_t>::max() - InstructionSize)
        {
            const auto Entry = PositiveCodeBlockStarts.upper_bound(Instruction);
            if(Entry != PositiveCodeBlockStarts.end()
               && *Entry < Instruction + InstructionSize)
                OverlapsMaterialInferredFunctionEntry = true;
        }
        if(OverlapsMaterialInferredFunctionEntry)
        {
            ++SuppressedFunctionEntryOverlapCandidates;
            SuppressedFunctionEntryOverlapConditionalCandidates +=
                Kind == "jcc8" || Kind == "jcc32";
            SuppressedFunctionEntryOverlapJneCandidates +=
                JneOperands.count(Operand) != 0;
            continue;
        }
        if(IsProvenInlineRvaDataSource(Instruction, InstructionSize))
        {
            ++SuppressedInlineRvaDataCandidates;
            SuppressedInlineRvaConditionalCandidates +=
                Kind == "jcc8" || Kind == "jcc32";
            SuppressedInlineRvaJneCandidates +=
                JneOperands.count(Operand) != 0;
            continue;
        }
        const bool IsConditional = Kind == "jcc8" || Kind == "jcc32";
        const auto MetadataInstructionOwner =
            InstructionOwners.find(Target);
        const std::optional<uint64_t> MetadataBlockOwner =
            ResolveAnalyzerBlockOwner(Target);
        const bool IsAnalyzerMetadataCodeTarget =
            ddisasm::pcrel::isAnalyzerMetadataCodeTarget(
                Kind == "data", ExactInstructionSizes.count(Target) != 0,
                MetadataInstructionOwner == InstructionOwners.end()
                    ? std::nullopt
                    : std::optional<uint64_t>(
                          MetadataInstructionOwner->second),
                MetadataBlockOwner);
        const std::optional<uint64_t> AnalyzerExtentCodeSize =
            Kind == "data" ? AnalyzerExactCodeTargetSize(Target)
                           : std::nullopt;
        const bool IsAnalyzerExtentCodeTarget =
            Kind == "data" && AnalyzerExtentCodeSize.has_value();
        const bool IsCodeTarget =
            IsConditional || Kind == "call" || Kind == "jump"
            || IsAnalyzerMetadataCodeTarget
            || IsAnalyzerExtentCodeTarget;
        const size_t MappedTargetIntervals =
            MappedTargetIntervalCount(Target);
        const bool RequireExactDataAnchor = Kind == "data" && !IsCodeTarget
            && !ddisasm::pcrel::isHeaderProxyTarget(
                Target, PreferredImageBase, FirstMappedAddress,
                PreferredImageBaseSymbol != nullptr)
            && MappedTargetIntervals == 1;
        const bool AmbiguousMappedDataTarget = Kind == "data" && !IsCodeTarget
            && MappedTargetIntervals > 1;
        const uint64_t Width = Kind == "jcc8" ? 1 : 4;
        std::optional<uint64_t> Owner;
        if(auto It = InstructionOwners.find(Instruction);
           It != InstructionOwners.end())
            Owner = It->second;
        const std::optional<uint64_t> SourceBlockOwner =
            ResolveAnalyzerBlockOwner(Instruction);
        if(!Owner && SourceBlockOwner)
            Owner = SourceBlockOwner;
        const bool SourceOwnerlessComponent = !Owner
            && AmbiguousInstructionOwners.count(Instruction) == 0
            && !HasAnalyzerBlockOwner(Instruction);
        ddisasm::pcrel::CandidateEvidence Evidence;
        Evidence.ValidOperandExtent =
            InstructionSize >= Width && Operand >= Instruction
            && Operand + Width <= Instruction + InstructionSize;

        const auto Opcode = Reader.read(
            Instruction, Kind == "jcc8" ? 1 : Kind == "jcc32" ? 2 : 1);
        Evidence.OpcodeMatchesKind =
            !IsConditional
            || (Opcode
                && ((Kind == "jcc8" && InstructionSize == 2
                     && Operand == Instruction + 1
                     && (*Opcode & 0xff) >= 0x70
                     && (*Opcode & 0xff) <= 0x7f)
                    || (Kind == "jcc32" && InstructionSize == 6
                        && Operand == Instruction + 2
                        && (*Opcode & 0xff) == 0x0f
                        && ((*Opcode >> 8) & 0xff) >= 0x80
                        && ((*Opcode >> 8) & 0xff) <= 0x8f)));

        const int64_t Displacement = static_cast<int64_t>(Target)
                                   - static_cast<int64_t>(Instruction + InstructionSize);
        const bool InRange =
            (Width == 1 && Displacement >= INT8_MIN && Displacement <= INT8_MAX)
            || (Width == 4 && Displacement >= INT32_MIN
                && Displacement <= INT32_MAX);
        const auto Encoded = Evidence.ValidOperandExtent
            ? Reader.read(Operand, Width)
            : std::optional<uint64_t>{};
        Evidence.EncodedTargetMatches =
            InRange && Encoded
            && ((Width == 1
                 && static_cast<uint8_t>(*Encoded)
                        == static_cast<uint8_t>(static_cast<int8_t>(Displacement)))
                || (Width == 4
                    && static_cast<uint32_t>(*Encoded)
                           == static_cast<uint32_t>(
                               static_cast<int32_t>(Displacement))));
        Evidence.SourceInstructionBoundary =
            AmbiguousExactInstructions.count(Instruction) == 0;
        if(auto Exact = ExactInstructionSizes.find(Instruction);
           Exact != ExactInstructionSizes.end())
            Evidence.SourceInstructionBoundary =
                Evidence.SourceInstructionBoundary
                && Exact->second == InstructionSize;

        const std::string SourceFailure =
            CanEnsureCodeBlock(Instruction, InstructionSize, false);
        Evidence.SourceSpanMaterializable = SourceFailure.empty();
        const std::optional<gtirb::UUID> OperandInterval =
            Evidence.ValidOperandExtent
                ? FindUniqueOperandInterval(Operand, Width)
                : std::nullopt;
        Evidence.OperandInterval =
            OperandInterval.has_value();

        std::string TargetFailure;
        std::optional<uint64_t> TargetOwner;
        bool OwnerlessComponent = false;
        uint64_t TargetInstructionSize = 0;
        if(IsCodeTarget)
        {
            const std::optional<uint64_t> TargetSize =
                ResolveCodeTargetInstructionSize(Target);
            if(IsAnalyzerExtentCodeTarget
               && (!TargetSize || !AnalyzerExtentCodeSize
                   || *TargetSize != *AnalyzerExtentCodeSize))
                AddPreflightFailure(
                    Instruction, InstructionSize, Operand, Width, Target,
                    std::nullopt,
                    "target_instruction_provenance_size_conflict");
            Evidence.TargetInstructionBoundary =
                TargetSize.has_value()
                && AmbiguousExactInstructions.count(Target) == 0;
            TargetOwner = ResolveConditionalOwner(Target, Instruction);
            const bool ProvenOwnerlessAnalyzerCodeTarget =
                IsAnalyzerExtentCodeTarget && !TargetOwner
                && AmbiguousInstructionOwners.count(Target) == 0
                && InstructionOwners.count(Target) == 0
                && !HasAnalyzerBlockOwner(Target);
            OwnerlessComponent =
                !TargetOwner
                && (ProvenOwnerlessAnalyzerCodeTarget
                    || CanUseOwnerlessComponent(
                        Target, Instruction, InstructionSize));
            Evidence.TargetOwner =
                TargetOwner.has_value() || OwnerlessComponent;
            Evidence.OwnerFunction =
                OwnerlessComponent
                || !TargetOwner
                || InferredFunctionEntries.count(*TargetOwner) != 0
                || PlannedAnalyzerFunctionByEntry.count(*TargetOwner) != 0
                || AnalyzerFunctionEntries.count(*TargetOwner) != 0;
            if(TargetSize)
            {
                TargetInstructionSize = *TargetSize;
                TargetFailure =
                    CanEnsureCodeBlock(Target, *TargetSize, true);
            }
            Evidence.TargetSpanMaterializable =
                Evidence.TargetInstructionBoundary && TargetFailure.empty();
            Evidence.TargetAnchorMaterializable =
                Evidence.TargetSpanMaterializable;
        }
        else
        {
            Evidence.TargetAnchorMaterializable = !AmbiguousMappedDataTarget
                && (RequireExactDataAnchor
                        ? HasUniqueExactPositiveDataBlock(Target)
                        : HasDataAnchor(Target));
        }

        const std::vector<std::string> CandidateFailures =
            ddisasm::pcrel::failureClasses(Evidence, IsCodeTarget);
        for(const std::string &FailureClass : CandidateFailures)
        {
            std::string DetailedClass = FailureClass;
            if(FailureClass == "source_span_not_materializable"
               && !SourceFailure.empty())
                DetailedClass += ":" + SourceFailure;
            if(FailureClass == "target_span_not_materializable"
               && !TargetFailure.empty())
                DetailedClass += ":" + TargetFailure;
            AddPreflightFailure(Instruction, InstructionSize, Operand, Width,
                                Target, Owner, DetailedClass);
        }
        if(CandidateFailures.empty() && OperandInterval)
        {
            PcRelativeCandidatePlan Candidate{
                Instruction, InstructionSize, Operand, Width, Target, Kind,
                *OperandInterval, Owner, TargetOwner,
                SourceOwnerlessComponent, OwnerlessComponent, IsCodeTarget,
                RequireExactDataAnchor};
            PcRelativePlans.push_back(Candidate);
            const size_t CandidateIndex = PcRelativePlans.size() - 1;

            const ddisasm::pcrel::BlockAction SourceAction =
                PlannedCodeAction(Instruction, InstructionSize, false);
            if(SourceAction == ddisasm::pcrel::BlockAction::CarveDataAndCreate
               || SourceAction
                      == ddisasm::pcrel::BlockAction::CreatePositiveCode
               || SourceAction
                      == ddisasm::pcrel::BlockAction::RepartitionCodeAndCreate)
                RegisterGeometryPlan(
                    CandidateIndex, Instruction,
                    AnalyzerOwnedPlanSize(
                        Instruction, InstructionSize, Owner),
                    InstructionSize,
                    Owner, Candidate);
            if(IsCodeTarget)
            {
                const ddisasm::pcrel::BlockAction TargetAction =
                    PlannedCodeAction(
                        Target, TargetInstructionSize, true);
                RegisterGeometryPlan(
                    CandidateIndex, Target,
                    TargetAction
                                == ddisasm::pcrel::BlockAction::RepartitionCodeAndCreate
                            || TargetAction
                                   == ddisasm::pcrel::BlockAction::CarveDataAndCreate
                            || TargetAction
                                   == ddisasm::pcrel::BlockAction::CreatePositiveCode
                        ? AnalyzerOwnedPlanSize(
                              Target, TargetInstructionSize, TargetOwner)
                        : TargetInstructionSize,
                    TargetInstructionSize,
                    TargetOwner, Candidate);
            }
        }
    }

    for(auto &[Address, Plan] : GeometryPlans)
    {
        (void)Address;
        gtirb::ByteInterval *Interval =
            FindExecutableInterval(Plan.Address, Plan.Size);
        if(!Interval)
        {
            AddPreflightFailure(
                Plan.Instruction, Plan.InstructionSize, Plan.Operand,
                Plan.Width, Plan.Target, Plan.Owner,
                "planned_geometry_interval_invalid");
            continue;
        }
        Plan.Interval = Interval->getUUID();
        const ddisasm::pcrel::BlockAction Action =
            PlannedCodeAction(Plan.Address, Plan.Size, true);
        if(Action
           == ddisasm::pcrel::BlockAction::RepartitionCodeAndCreate)
        {
            AnalyzerRepairSpanPlan Repair;
            const std::string Failure = BuildAnalyzerRepairSpanPlan(
                *Interval, Plan.Address, Plan.Address + Plan.Size, Repair);
            if(!Failure.empty())
            {
                AddPreflightFailure(
                    Plan.Instruction, Plan.InstructionSize, Plan.Operand,
                    Plan.Width, Plan.Target, Plan.Owner,
                    "planned_geometry_repair:" + Failure);
                continue;
            }
            bool ClosureIncomplete = false;
            VisitIndexedSpans(
                *Interval, Repair.Begin, Repair.End, true,
                [&](const IndexedBlockSpan &Span) {
                    if(Span.Begin != Span.End
                       && (Span.Begin < Repair.Begin
                           || Repair.End < Span.End))
                        ClosureIncomplete = true;
                });
            if(ClosureIncomplete)
            {
                AddPreflightFailure(
                    Plan.Instruction, Plan.InstructionSize, Plan.Operand,
                    Plan.Width, Plan.Target, Plan.Owner,
                    "planned_geometry_repair_closure_incomplete");
                continue;
            }
            Plan.ExpandedBegin = Repair.Begin;
            Plan.ExpandedEnd = Repair.End;
            Plan.Repair = std::move(Repair);
        }
        VisitIndexedSpans(
            *Interval, Plan.ExpandedBegin, Plan.ExpandedEnd, true,
            [&](const IndexedBlockSpan &Span) {
                Plan.OldCodeBlocks.push_back(Span.Block);
            });
        VisitIndexedSpans(
            *Interval, Plan.ExpandedBegin, Plan.ExpandedEnd, false,
            [&](const IndexedBlockSpan &Span) {
                Plan.OldDataBlocks.push_back(Span.Block);
            });
        std::sort(Plan.OldCodeBlocks.begin(), Plan.OldCodeBlocks.end());
        std::sort(Plan.OldDataBlocks.begin(), Plan.OldDataBlocks.end());
    }

    const size_t GeometryPlanCountBeforeMerge = GeometryPlans.size();
    size_t GeometryRequestCountBeforeMerge = 0;
    std::set<uint64_t> GeometryRequestAddressesBeforeMerge;
    for(const auto &[Address, Plan] : GeometryPlans)
    {
        (void)Address;
        GeometryRequestCountBeforeMerge += Plan.Requests.size();
        for(const GeometryRequest &Request : Plan.Requests)
            GeometryRequestAddressesBeforeMerge.insert(
                Request.Address);
    }
    struct PcRelativeSourceSpanEvidence
    {
        uint64_t Begin;
        uint64_t End;
        std::optional<uint64_t> Owner;
        std::optional<gtirb::UUID> ContainingBlock;
    };
    std::map<gtirb::UUID, std::vector<PcRelativeSourceSpanEvidence>>
        PcRelativeSourceSpansByInterval;
    std::map<gtirb::UUID, std::vector<PcRelativeSourceSpanEvidence>>
        PcRelativeSourceSpansByBlock;
    for(const PcRelativeCandidatePlan &Candidate : PcRelativePlans)
        if(Candidate.InstructionSize != 0
           && Candidate.Instruction
                  <= std::numeric_limits<uint64_t>::max()
                       - Candidate.InstructionSize)
        {
            const uint64_t End =
                Candidate.Instruction + Candidate.InstructionSize;
            std::set<gtirb::UUID> ContainingBlocks;
            if(auto *Interval = gtirb::dyn_cast_or_null<gtirb::ByteInterval>(
                   gtirb::Node::getByUUID(
                       Context, Candidate.OperandInterval)))
                VisitIndexedSpans(
                    *Interval, Candidate.Instruction, End, true,
                    [&](const IndexedBlockSpan &Span) {
                        if(Span.Begin < Span.End
                           && Span.Begin <= Candidate.Instruction
                           && Candidate.Instruction < Span.End)
                            ContainingBlocks.insert(Span.Block);
                    });
            const std::optional<gtirb::UUID> ContainingBlock =
                ContainingBlocks.size() == 1
                ? std::optional<gtirb::UUID>(*ContainingBlocks.begin())
                : std::nullopt;
            const PcRelativeSourceSpanEvidence Evidence{
                Candidate.Instruction, End, Candidate.SourceOwner,
                ContainingBlock};
            PcRelativeSourceSpansByInterval[Candidate.OperandInterval]
                .push_back(Evidence);
            if(ContainingBlock)
                PcRelativeSourceSpansByBlock[*ContainingBlock]
                    .push_back(Evidence);
        }
    for(auto &[Interval, Spans] : PcRelativeSourceSpansByInterval)
    {
        (void)Interval;
        std::sort(
            Spans.begin(), Spans.end(),
            [](const PcRelativeSourceSpanEvidence &Left,
               const PcRelativeSourceSpanEvidence &Right) {
                return std::tie(
                           Left.Begin, Left.End, Left.Owner,
                           Left.ContainingBlock)
                    < std::tie(
                           Right.Begin, Right.End, Right.Owner,
                           Right.ContainingBlock);
            });
        Spans.erase(
            std::unique(
                Spans.begin(), Spans.end(),
                [](const PcRelativeSourceSpanEvidence &Left,
                   const PcRelativeSourceSpanEvidence &Right) {
                    return Left.Begin == Right.Begin
                        && Left.End == Right.End
                        && Left.Owner == Right.Owner
                        && Left.ContainingBlock == Right.ContainingBlock;
                }),
            Spans.end());
    }
    for(auto &[Block, Spans] : PcRelativeSourceSpansByBlock)
    {
        (void)Block;
        std::sort(
            Spans.begin(), Spans.end(),
            [](const PcRelativeSourceSpanEvidence &Left,
               const PcRelativeSourceSpanEvidence &Right) {
                return std::tie(Left.Begin, Left.End, Left.Owner)
                    < std::tie(Right.Begin, Right.End, Right.Owner);
            });
        Spans.erase(
            std::unique(
                Spans.begin(), Spans.end(),
                [](const PcRelativeSourceSpanEvidence &Left,
                   const PcRelativeSourceSpanEvidence &Right) {
                    return Left.Begin == Right.Begin
                        && Left.End == Right.End
                        && Left.Owner == Right.Owner;
                }),
            Spans.end());
    }
    auto MergeRepairComponent =
        [&](const std::vector<const GeometryPlan *> &Component)
        -> std::optional<GeometryPlan> {
        if(Component.empty())
            return std::nullopt;
        GeometryPlan Merged = *Component.front();
        Merged.CanonicalUnion.reset();
        Merged.Requests.clear();
        Merged.OldCodeBlocks.clear();
        Merged.OldDataBlocks.clear();
        Merged.ExpandedBegin =
            std::numeric_limits<uint64_t>::max();
        Merged.ExpandedEnd = 0;
        AnalyzerRepairSpanPlan Canonical;
        std::set<uint64_t> Boundaries;
        struct CodePiece
        {
            AnalyzerCodeSpan Span;
            AnalyzerCodeSpanMetadata Metadata;
        };
        std::vector<CodePiece> CodePieces;
        std::vector<AnalyzerDataSpanPlan> DataPieces;
        std::set<gtirb::UUID> ComponentOldBlocks;
        for(const GeometryPlan *Plan : Component)
        {
            ComponentOldBlocks.insert(
                Plan->OldCodeBlocks.begin(), Plan->OldCodeBlocks.end());
            ComponentOldBlocks.insert(
                Plan->OldDataBlocks.begin(), Plan->OldDataBlocks.end());
        }
        const bool ComponentHasRepair = std::any_of(
            Component.begin(), Component.end(),
            [](const GeometryPlan *Plan) {
                return Plan->Repair.has_value();
            });
        for(const GeometryPlan *Plan : Component)
        {
            if(Plan->Interval != Merged.Interval)
                return std::nullopt;
            Merged.ExpandedBegin =
                std::min(Merged.ExpandedBegin, Plan->ExpandedBegin);
            Merged.ExpandedEnd =
                std::max(Merged.ExpandedEnd, Plan->ExpandedEnd);
            Merged.Requests.insert(
                Merged.Requests.end(), Plan->Requests.begin(),
                Plan->Requests.end());
            if(!Plan->Repair)
            {
                AnalyzerCodeSpanMetadata Metadata;
                Metadata.Owner = Plan->Owner;
                const AnalyzerCodeSpan Span{
                    Plan->ExpandedBegin, Plan->ExpandedEnd};
                Boundaries.insert(Span.Begin);
                Boundaries.insert(Span.End);
                CodePieces.push_back(
                    {Span, std::move(Metadata)});
                continue;
            }
            if(Plan->Repair->CodeSpans.size()
               != Plan->Repair->CodeMetadata.size())
                return std::nullopt;
            for(size_t Index = 0;
                Index < Plan->Repair->CodeSpans.size(); ++Index)
            {
                const AnalyzerCodeSpan &Span =
                    Plan->Repair->CodeSpans[Index];
                Boundaries.insert(Span.Begin);
                Boundaries.insert(Span.End);
                CodePieces.push_back(
                    {Span, Plan->Repair->CodeMetadata[Index]});
            }
            for(const AnalyzerDataSpanPlan &Span :
                Plan->Repair->DataSpans)
            {
                Boundaries.insert(Span.Begin);
                Boundaries.insert(Span.End);
                DataPieces.push_back(Span);
            }
        }
        std::set<std::tuple<uint64_t, uint64_t, std::optional<uint64_t>>>
            AddedSourceSpans;
        auto AddSourceSpan = [&](const PcRelativeSourceSpanEvidence &Source) {
            if(!AddedSourceSpans.emplace(
                   Source.Begin, Source.End, Source.Owner).second)
                return;
            Merged.ExpandedBegin = std::min(
                Merged.ExpandedBegin, Source.Begin);
            Merged.ExpandedEnd = std::max(
                Merged.ExpandedEnd, Source.End);
            AnalyzerCodeSpanMetadata Metadata;
            Metadata.Owner = Source.Owner;
            const AnalyzerCodeSpan Span{Source.Begin, Source.End};
            Boundaries.insert(Span.Begin);
            Boundaries.insert(Span.End);
            CodePieces.push_back({Span, std::move(Metadata)});
        };
        const uint64_t InitialExpandedBegin = Merged.ExpandedBegin;
        const uint64_t InitialExpandedEnd = Merged.ExpandedEnd;
        if(Merged.Interval)
            if(auto Sources = PcRelativeSourceSpansByInterval.find(
                   *Merged.Interval);
               Sources != PcRelativeSourceSpansByInterval.end())
            {
                auto Source = std::lower_bound(
                    Sources->second.begin(), Sources->second.end(),
                    InitialExpandedBegin,
                    [](const PcRelativeSourceSpanEvidence &Span,
                       uint64_t Address) {
                        return Span.Begin < Address;
                    });
                for(; Source != Sources->second.end()
                      && Source->Begin < InitialExpandedEnd;
                    ++Source)
                {
                    if(Source->Begin < InitialExpandedBegin
                       || InitialExpandedEnd < Source->End)
                        continue;
                    AddSourceSpan(*Source);
                }
            }
        for(const gtirb::UUID &Block : ComponentOldBlocks)
            if(auto Sources = PcRelativeSourceSpansByBlock.find(Block);
               Sources != PcRelativeSourceSpansByBlock.end())
                for(const PcRelativeSourceSpanEvidence &Source :
                    Sources->second)
                    AddSourceSpan(Source);
        std::sort(
            Merged.Requests.begin(), Merged.Requests.end(),
            [](const GeometryRequest &Left,
               const GeometryRequest &Right) {
                return std::tie(
                           Left.Address, Left.Size,
                           Left.CandidateIndex, Left.Operand)
                     < std::tie(
                           Right.Address, Right.Size,
                           Right.CandidateIndex, Right.Operand);
            });
        Merged.Requests.erase(
            std::unique(
                Merged.Requests.begin(), Merged.Requests.end(),
                [](const GeometryRequest &Left,
                   const GeometryRequest &Right) {
                    return Left.Address == Right.Address
                        && Left.Size == Right.Size
                        && Left.CandidateIndex == Right.CandidateIndex
                        && Left.Operand == Right.Operand;
                }),
            Merged.Requests.end());
        for(const GeometryRequest &Request : Merged.Requests)
        {
            Boundaries.insert(Request.Address);
            if(Request.Address
               <= std::numeric_limits<uint64_t>::max()
                      - Request.Size)
                Boundaries.insert(Request.Address + Request.Size);
        }
        Boundaries.insert(Merged.ExpandedBegin);
        Boundaries.insert(Merged.ExpandedEnd);
        Canonical.Begin = Merged.ExpandedBegin;
        Canonical.End = Merged.ExpandedEnd;
        auto AddUnionFailure = [&](const std::string &Class) {
            AddPreflightFailure(
                Merged.Instruction, Merged.InstructionSize,
                Merged.Operand, Merged.Width, Merged.Target,
                Merged.Owner, Class);
        };
        std::map<uint64_t, std::vector<size_t>> CodeStarts, CodeEnds;
        std::map<uint64_t, std::vector<size_t>> DataStarts, DataEnds;
        for(size_t Index = 0; Index < CodePieces.size(); ++Index)
        {
            CodeStarts[CodePieces[Index].Span.Begin].push_back(Index);
            CodeEnds[CodePieces[Index].Span.End].push_back(Index);
        }
        for(size_t Index = 0; Index < DataPieces.size(); ++Index)
        {
            DataStarts[DataPieces[Index].Begin].push_back(Index);
            DataEnds[DataPieces[Index].End].push_back(Index);
        }
        std::set<size_t> ActiveCode, ActiveData;
        std::map<std::optional<std::string>, size_t> ActiveCodeEncodings;
        std::map<std::optional<uint64_t>, size_t> ActiveCodeOwners;
        std::map<std::optional<std::string>, size_t> ActiveDataEncodings;
        const auto AddEvidence = [](auto &Counts, const auto &Value) {
            ++Counts[Value];
        };
        const auto RemoveEvidence = [](auto &Counts, const auto &Value) {
            auto It = Counts.find(Value);
            if(It == Counts.end())
                return;
            if(--It->second == 0)
                Counts.erase(It);
        };
        bool Valid = true;
        for(auto Begin = Boundaries.begin(), End = std::next(Begin);
            End != Boundaries.end(); ++Begin, ++End)
        {
            if(*Begin == *End || *End <= Merged.ExpandedBegin
               || Merged.ExpandedEnd <= *Begin)
                continue;
            const uint64_t SegmentBegin =
                std::max(*Begin, Merged.ExpandedBegin);
            const uint64_t SegmentEnd =
                std::min(*End, Merged.ExpandedEnd);
            if(auto Ending = CodeEnds.find(SegmentBegin);
               Ending != CodeEnds.end())
                for(size_t Index : Ending->second)
                {
                    ActiveCode.erase(Index);
                    RemoveEvidence(
                        ActiveCodeEncodings,
                        CodePieces[Index].Metadata.Encoding);
                    RemoveEvidence(
                        ActiveCodeOwners,
                        CodePieces[Index].Metadata.Owner);
                }
            if(auto Starting = CodeStarts.find(SegmentBegin);
               Starting != CodeStarts.end())
                for(size_t Index : Starting->second)
                {
                    ActiveCode.insert(Index);
                    AddEvidence(
                        ActiveCodeEncodings,
                        CodePieces[Index].Metadata.Encoding);
                    AddEvidence(
                        ActiveCodeOwners,
                        CodePieces[Index].Metadata.Owner);
                }
            if(auto Ending = DataEnds.find(SegmentBegin);
               Ending != DataEnds.end())
                for(size_t Index : Ending->second)
                {
                    ActiveData.erase(Index);
                    RemoveEvidence(
                        ActiveDataEncodings, DataPieces[Index].Encoding);
                }
            if(auto Starting = DataStarts.find(SegmentBegin);
               Starting != DataStarts.end())
                for(size_t Index : Starting->second)
                {
                    ActiveData.insert(Index);
                    AddEvidence(
                        ActiveDataEncodings, DataPieces[Index].Encoding);
                }
            AnalyzerCodeSpanMetadata CodeMetadata;
            const bool HasCode = !ActiveCode.empty();
            if(ActiveCodeEncodings.size() > 1 || ActiveCodeOwners.size() > 1)
                Valid = false;
            if(ActiveCodeEncodings.size() == 1)
                CodeMetadata.Encoding = ActiveCodeEncodings.begin()->first;
            if(ActiveCodeOwners.size() == 1)
                CodeMetadata.Owner = ActiveCodeOwners.begin()->first;
            if(auto Starting = CodeStarts.find(SegmentBegin);
               Starting != CodeStarts.end())
            {
                std::set<std::optional<uint64_t>> Alignments;
                for(size_t Index : Starting->second)
                    Alignments.insert(
                        CodePieces[Index].Metadata.Alignment);
                if(Alignments.size() > 1)
                    Valid = false;
                else if(Alignments.size() == 1)
                    CodeMetadata.Alignment = *Alignments.begin();
            }
            AnalyzerDataSpanPlan DataMetadata{
                SegmentBegin, SegmentEnd, std::nullopt,
                std::nullopt};
            const bool HasData = !ActiveData.empty();
            if(ActiveDataEncodings.size() > 1)
                Valid = false;
            if(ActiveDataEncodings.size() == 1)
                DataMetadata.Encoding = ActiveDataEncodings.begin()->first;
            if(auto Starting = DataStarts.find(SegmentBegin);
               Starting != DataStarts.end())
            {
                std::set<std::optional<uint64_t>> Alignments;
                for(size_t Index : Starting->second)
                    Alignments.insert(DataPieces[Index].Alignment);
                if(Alignments.size() > 1)
                    Valid = false;
                else if(Alignments.size() == 1)
                    DataMetadata.Alignment = *Alignments.begin();
            }
            if(HasCode && HasData)
            {
                Valid = false;
                AddUnionFailure(
                    "planned_repair_union_code_data_conflict");
                continue;
            }
            if(!HasCode && !HasData)
                continue;
            if(HasCode)
            {
                Canonical.CodeSpans.push_back(
                    {SegmentBegin, SegmentEnd});
                Canonical.CodeMetadata.push_back(
                    std::move(CodeMetadata));
            }
            else
                Canonical.DataSpans.push_back(
                    std::move(DataMetadata));
        }
        if(!Valid)
        {
            AddUnionFailure(
                "planned_repair_union_metadata_conflict");
            return std::nullopt;
        }
        std::map<uint64_t, std::vector<uint64_t>> CanonicalCodeEndsByBegin;
        for(const AnalyzerCodeSpan &Span : Canonical.CodeSpans)
            CanonicalCodeEndsByBegin[Span.Begin].push_back(Span.End);
        for(const GeometryRequest &Request : Merged.Requests)
        {
            size_t Matches = 0;
            if(auto Spans = CanonicalCodeEndsByBegin.find(Request.Address);
               Spans != CanonicalCodeEndsByBegin.end()
               && Request.Address
                      <= std::numeric_limits<uint64_t>::max()
                           - Request.Size)
                for(uint64_t End : Spans->second)
                    Matches += Request.Address + Request.Size <= End;
            if(Matches != 1)
            {
                AddUnionFailure(
                    "planned_repair_union_exact_request_missing");
                return std::nullopt;
            }
        }
        if(ComponentHasRepair)
        {
            Merged.Repair = std::move(Canonical);
            Merged.CanonicalUnion.reset();
        }
        else
        {
            Merged.Repair.reset();
            Merged.CanonicalUnion = Canonical;
            Merged.Address = Merged.ExpandedBegin;
            Merged.Size = Merged.ExpandedEnd
                - Merged.ExpandedBegin;
            std::optional<uint64_t> UnionOwner;
            bool MixedUnionOwners = false;
            for(const GeometryRequest &Request : Merged.Requests)
                if(Request.Owner)
                {
                    if(!MixedUnionOwners && UnionOwner
                       && *UnionOwner != *Request.Owner)
                    {
                        UnionOwner.reset();
                        MixedUnionOwners = true;
                    }
                    else if(!MixedUnionOwners && !UnionOwner)
                        UnionOwner = Request.Owner;
                }
            Merged.Owner = UnionOwner;
        }
        return Merged;
    };

    std::vector<const GeometryPlan *> InitialGeometryOrder;
    InitialGeometryOrder.reserve(GeometryPlans.size());
    for(const auto &[Address, Plan] : GeometryPlans)
    {
        (void)Address;
        InitialGeometryOrder.push_back(&Plan);
    }
    std::sort(
        InitialGeometryOrder.begin(), InitialGeometryOrder.end(),
        [](const GeometryPlan *Left, const GeometryPlan *Right) {
            return std::tie(
                       Left->Interval, Left->ExpandedBegin,
                       Left->ExpandedEnd, Left->Address)
                 < std::tie(
                       Right->Interval, Right->ExpandedBegin,
                       Right->ExpandedEnd, Right->Address);
        });
    // A repair domain is connected either geometrically or through an old
    // block that two plans would otherwise remove/repartition independently.
    // Build the transitive closure once so atomic recipes never duplicate a
    // removal or publish overlapping residual views of the same block.
    std::vector<size_t> ComponentParent(
        InitialGeometryOrder.size());
    std::vector<uint8_t> ComponentRank(
        InitialGeometryOrder.size(), 0);
    std::iota(ComponentParent.begin(), ComponentParent.end(), 0);
    auto FindComponent = [&](auto &&Self, size_t Index) -> size_t {
        if(ComponentParent[Index] != Index)
            ComponentParent[Index] =
                Self(Self, ComponentParent[Index]);
        return ComponentParent[Index];
    };
    auto MergeComponents = [&](size_t Left, size_t Right) {
        Left = FindComponent(FindComponent, Left);
        Right = FindComponent(FindComponent, Right);
        if(Left == Right)
            return;
        if(ComponentRank[Left] < ComponentRank[Right])
            std::swap(Left, Right);
        ComponentParent[Right] = Left;
        if(ComponentRank[Left] == ComponentRank[Right])
            ++ComponentRank[Left];
    };
    std::optional<size_t> ActiveGeometry;
    uint64_t ActiveGeometryEnd = 0;
    for(size_t Index = 0; Index < InitialGeometryOrder.size(); ++Index)
    {
        const GeometryPlan *Plan = InitialGeometryOrder[Index];
        if(!ActiveGeometry
           || InitialGeometryOrder[*ActiveGeometry]->Interval
                  != Plan->Interval
           || Plan->ExpandedBegin >= ActiveGeometryEnd)
        {
            ActiveGeometry = Index;
            ActiveGeometryEnd = Plan->ExpandedEnd;
            continue;
        }
        MergeComponents(*ActiveGeometry, Index);
        if(Plan->ExpandedEnd > ActiveGeometryEnd)
        {
            ActiveGeometry = Index;
            ActiveGeometryEnd = Plan->ExpandedEnd;
        }
    }
    std::vector<std::pair<gtirb::UUID, size_t>> BlockUsers;
    size_t BlockUserCount = 0;
    for(const GeometryPlan *Plan : InitialGeometryOrder)
        BlockUserCount += Plan->OldCodeBlocks.size()
            + Plan->OldDataBlocks.size();
    BlockUsers.reserve(BlockUserCount);
    for(size_t Index = 0; Index < InitialGeometryOrder.size(); ++Index)
    {
        const GeometryPlan *Plan = InitialGeometryOrder[Index];
        for(const gtirb::UUID &Block : Plan->OldCodeBlocks)
            BlockUsers.emplace_back(Block, Index);
        for(const gtirb::UUID &Block : Plan->OldDataBlocks)
            BlockUsers.emplace_back(Block, Index);
    }
    std::sort(
        BlockUsers.begin(), BlockUsers.end(),
        [](const auto &Left, const auto &Right) {
            return std::tie(Left.first, Left.second)
                 < std::tie(Right.first, Right.second);
        });
    for(size_t Index = 1; Index < BlockUsers.size(); ++Index)
        if(BlockUsers[Index - 1].first == BlockUsers[Index].first)
            MergeComponents(
                BlockUsers[Index - 1].second,
                BlockUsers[Index].second);
    std::vector<std::pair<size_t, size_t>> ComponentMembership;
    ComponentMembership.reserve(InitialGeometryOrder.size());
    for(size_t Index = 0; Index < InitialGeometryOrder.size(); ++Index)
        ComponentMembership.emplace_back(
            FindComponent(FindComponent, Index), Index);
    std::sort(ComponentMembership.begin(), ComponentMembership.end());
    std::vector<std::vector<const GeometryPlan *>> RepairComponents;
    std::optional<size_t> CurrentComponentRoot;
    for(const auto &[Root, Index] : ComponentMembership)
    {
        if(!CurrentComponentRoot || *CurrentComponentRoot != Root)
        {
            RepairComponents.push_back({});
            CurrentComponentRoot = Root;
        }
        RepairComponents.back().push_back(
            InitialGeometryOrder[Index]);
    }
    std::map<uint64_t, GeometryPlan> CanonicalGeometryPlans;
    size_t MergedRepairPlans = 0;
    for(const auto &Component : RepairComponents)
    {
        uint64_t ComponentBegin = std::numeric_limits<uint64_t>::max();
        uint64_t ComponentEnd = 0;
        std::set<gtirb::UUID> ComponentBlocks;
        for(const GeometryPlan *Plan : Component)
        {
            ComponentBegin = std::min(ComponentBegin, Plan->ExpandedBegin);
            ComponentEnd = std::max(ComponentEnd, Plan->ExpandedEnd);
            ComponentBlocks.insert(
                Plan->OldCodeBlocks.begin(), Plan->OldCodeBlocks.end());
            ComponentBlocks.insert(
                Plan->OldDataBlocks.begin(), Plan->OldDataBlocks.end());
        }
        bool NeedsOutsideSourceClosure = false;
        for(const gtirb::UUID &Block : ComponentBlocks)
            if(auto Sources = PcRelativeSourceSpansByBlock.find(Block);
               Sources != PcRelativeSourceSpansByBlock.end())
                for(const PcRelativeSourceSpanEvidence &Source :
                    Sources->second)
                    NeedsOutsideSourceClosure = NeedsOutsideSourceClosure
                        || Source.Begin < ComponentBegin
                        || ComponentEnd < Source.End;
        const bool Mergeable =
            Component.size() > 1 || NeedsOutsideSourceClosure;
        if(Mergeable)
        {
            if(auto Merged = MergeRepairComponent(Component))
            {
                MergedRepairPlans += Component.size() - 1;
                CanonicalGeometryPlans.emplace(
                    Merged->Address, std::move(*Merged));
                continue;
            }
            // The aggregate preflight failure already blocks publication.
            // Keep the failed connected domain as one diagnostic union so it
            // cannot fan back out into overlapping partitions/removals and
            // obscure the primary failure with atomic-plan cascades.
            GeometryPlan Rejected = *Component.front();
            Rejected.Requests.clear();
            Rejected.OldCodeBlocks.clear();
            Rejected.OldDataBlocks.clear();
            Rejected.ExpandedBegin =
                std::numeric_limits<uint64_t>::max();
            Rejected.ExpandedEnd = 0;
            const AnalyzerRepairSpanPlan *FirstRepair = nullptr;
            for(const GeometryPlan *Plan : Component)
            {
                Rejected.ExpandedBegin = std::min(
                    Rejected.ExpandedBegin, Plan->ExpandedBegin);
                Rejected.ExpandedEnd = std::max(
                    Rejected.ExpandedEnd, Plan->ExpandedEnd);
                Rejected.Requests.insert(
                    Rejected.Requests.end(), Plan->Requests.begin(),
                    Plan->Requests.end());
                if(!FirstRepair && Plan->Repair)
                    FirstRepair = &*Plan->Repair;
            }
            std::sort(
                Rejected.Requests.begin(), Rejected.Requests.end(),
                [](const GeometryRequest &Left,
                   const GeometryRequest &Right) {
                    return std::tie(
                               Left.Address, Left.Size,
                               Left.CandidateIndex, Left.Operand)
                         < std::tie(
                               Right.Address, Right.Size,
                               Right.CandidateIndex, Right.Operand);
                });
            Rejected.Requests.erase(
                std::unique(
                    Rejected.Requests.begin(), Rejected.Requests.end(),
                    [](const GeometryRequest &Left,
                       const GeometryRequest &Right) {
                        return Left.Address == Right.Address
                            && Left.Size == Right.Size
                            && Left.CandidateIndex
                                   == Right.CandidateIndex
                            && Left.Operand == Right.Operand;
                    }),
                Rejected.Requests.end());
            if(FirstRepair)
            {
                Rejected.Repair = *FirstRepair;
                Rejected.CanonicalUnion.reset();
            }
            else
            {
                Rejected.Repair.reset();
                Rejected.CanonicalUnion.reset();
                Rejected.Address = Rejected.ExpandedBegin;
                Rejected.Size = Rejected.ExpandedEnd
                    - Rejected.ExpandedBegin;
            }
            MergedRepairPlans += Component.size() - 1;
            CanonicalGeometryPlans.emplace(
                Rejected.Address, std::move(Rejected));
            continue;
        }
        for(const GeometryPlan *Plan : Component)
            CanonicalGeometryPlans.emplace(Plan->Address, *Plan);
    }
    GeometryPlans = std::move(CanonicalGeometryPlans);
    size_t GeometryRequestCountAfterMerge = 0;
    std::set<uint64_t> GeometryRequestAddressesAfterMerge;
    for(auto &[Address, Plan] : GeometryPlans)
    {
        (void)Address;
        GeometryRequestCountAfterMerge += Plan.Requests.size();
        for(const GeometryRequest &Request : Plan.Requests)
            GeometryRequestAddressesAfterMerge.insert(
                Request.Address);
        Plan.OldCodeBlocks.clear();
        Plan.OldDataBlocks.clear();
        auto *Interval = Plan.Interval
            ? gtirb::dyn_cast_or_null<gtirb::ByteInterval>(
                  gtirb::Node::getByUUID(Context, *Plan.Interval))
            : nullptr;
        if(!Interval)
            continue;
        VisitIndexedSpans(
            *Interval, Plan.ExpandedBegin, Plan.ExpandedEnd, true,
            [&](const IndexedBlockSpan &Span) {
                Plan.OldCodeBlocks.push_back(Span.Block);
            });
        VisitIndexedSpans(
            *Interval, Plan.ExpandedBegin, Plan.ExpandedEnd, false,
            [&](const IndexedBlockSpan &Span) {
                Plan.OldDataBlocks.push_back(Span.Block);
            });
        std::sort(
            Plan.OldCodeBlocks.begin(), Plan.OldCodeBlocks.end());
        std::sort(
            Plan.OldDataBlocks.begin(), Plan.OldDataBlocks.end());
    }
    if(GeometryRequestCountAfterMerge
       != GeometryRequestCountBeforeMerge)
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "planned_repair_union_request_count_mismatch");
    if(GeometryPlans.size() + MergedRepairPlans
           != GeometryPlanCountBeforeMerge)
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "planned_repair_union_plan_count_mismatch");
    if(GeometryRequestAddressesAfterMerge
       != GeometryRequestAddressesBeforeMerge)
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "planned_repair_union_request_address_mismatch");
    std::cerr << "INFO: Canonicalized "
              << GeometryRequestCountAfterMerge
              << " PC-relative geometry requests from "
              << GeometryPlanCountBeforeMerge << " plans into "
              << GeometryPlans.size() << " repair unions (merged "
              << MergedRepairPlans << ")\n";

    std::vector<const GeometryPlan *> OrderedGeometryPlans;
    OrderedGeometryPlans.reserve(GeometryPlans.size());
    for(const auto &[Address, Plan] : GeometryPlans)
    {
        (void)Address;
        OrderedGeometryPlans.push_back(&Plan);
    }
    std::sort(OrderedGeometryPlans.begin(), OrderedGeometryPlans.end(),
              [](const GeometryPlan *Left, const GeometryPlan *Right) {
                  return std::tie(
                             Left->Interval, Left->ExpandedBegin,
                             Left->ExpandedEnd, Left->Address)
                       < std::tie(
                             Right->Interval, Right->ExpandedBegin,
                             Right->ExpandedEnd, Right->Address);
              });
    const GeometryPlan *PreviousGeometry = nullptr;
    for(const GeometryPlan *Plan : OrderedGeometryPlans)
    {
        if(PreviousGeometry
           && PreviousGeometry->Interval == Plan->Interval
           && ddisasm::pcrel::spansOverlap(
               PreviousGeometry->ExpandedBegin,
               PreviousGeometry->ExpandedEnd
                   - PreviousGeometry->ExpandedBegin,
               Plan->ExpandedBegin,
               Plan->ExpandedEnd - Plan->ExpandedBegin))
            AddPreflightFailure(
                Plan->Instruction, Plan->InstructionSize, Plan->Operand,
                Plan->Width, Plan->Target, Plan->Owner,
                "planned_expanded_geometry_span_overlap");
        if(!PreviousGeometry
           || PreviousGeometry->Interval != Plan->Interval
           || Plan->ExpandedEnd > PreviousGeometry->ExpandedEnd)
            PreviousGeometry = Plan;
        auto AddExpectedOwner = [&](uint64_t BlockAddress,
                                    uint64_t Owner) {
            auto [It, Inserted] =
                ExpectedBlockOwners.emplace(BlockAddress, Owner);
            if(!Inserted && It->second != Owner)
                AddPreflightFailure(
                    Plan->Instruction, Plan->InstructionSize,
                    Plan->Operand, Plan->Width, Plan->Target,
                    Plan->Owner, "planned_fragment_owner_conflict");
        };
        for(const GeometryRequest &Request : Plan->Requests)
            if(Request.Owner)
                AddExpectedOwner(Request.Address, *Request.Owner);
        if(Plan->Repair)
        {
            for(size_t Index = 0;
                Index < Plan->Repair->CodeSpans.size(); ++Index)
            {
                const auto &Metadata =
                    Plan->Repair->CodeMetadata.at(Index);
                if(Metadata.Owner)
                    AddExpectedOwner(
                        Plan->Repair->CodeSpans[Index].Begin,
                        *Metadata.Owner);
            }
        }
    }
    if(PreflightFailures.empty()
       && PcRelativePlans.size() + SuppressedInlineRvaDataCandidates
                  + SuppressedFunctionEntryOverlapCandidates
                  + SuppressedImageRelativeDataCandidates
               != ValidatedPcRelative)
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "immutable_candidate_plan_count_mismatch");
    for(const PcRelativeCandidatePlan &Plan : PcRelativePlans)
    {
        auto *Interval = gtirb::dyn_cast_or_null<gtirb::ByteInterval>(
            gtirb::Node::getByUUID(Context, Plan.OperandInterval));
        if(!Interval || !Interval->getAddress()
           || !ddisasm::pcrel::plannedIdentityMatches(
               Plan.OperandInterval, Interval->getUUID())
           || Plan.Operand < static_cast<uint64_t>(*Interval->getAddress())
           || !ddisasm::pcrel::spanFits(
               Plan.Operand, Plan.Width,
               static_cast<uint64_t>(*Interval->getAddress())
                   + Interval->getSize()))
            AddPreflightFailure(
                Plan.Instruction, Plan.InstructionSize, Plan.Operand,
                Plan.Width, Plan.Target, Plan.SourceOwner,
                "planned_operand_interval_invalid_before_commit");
    }
    for(const auto &[Address, Plan] : GeometryPlans)
    {
        (void)Address;
        if(!Plan.Interval)
            continue;
        auto *Interval = gtirb::dyn_cast_or_null<gtirb::ByteInterval>(
            gtirb::Node::getByUUID(Context, *Plan.Interval));
        if(!Interval || !Interval->getAddress())
        {
            AddPreflightFailure(
                Plan.Instruction, Plan.InstructionSize, Plan.Operand,
                Plan.Width, Plan.Target, Plan.Owner,
                "planned_geometry_interval_snapshot_missing");
            continue;
        }
        std::vector<gtirb::UUID> CodeSnapshot, DataSnapshot;
        VisitIndexedSpans(
            *Interval, Plan.ExpandedBegin, Plan.ExpandedEnd, true,
            [&](const IndexedBlockSpan &Span) {
                CodeSnapshot.push_back(Span.Block);
            });
        VisitIndexedSpans(
            *Interval, Plan.ExpandedBegin, Plan.ExpandedEnd, false,
            [&](const IndexedBlockSpan &Span) {
                DataSnapshot.push_back(Span.Block);
            });
        std::sort(CodeSnapshot.begin(), CodeSnapshot.end());
        std::sort(DataSnapshot.begin(), DataSnapshot.end());
        if(CodeSnapshot != Plan.OldCodeBlocks
           || DataSnapshot != Plan.OldDataBlocks)
            AddPreflightFailure(
                Plan.Instruction, Plan.InstructionSize, Plan.Operand,
                Plan.Width, Plan.Target, Plan.Owner,
                "planned_geometry_block_snapshot_changed");
    }

    struct PreparedPcRelativeSymbol
    {
        gtirb::Symbol *Existing;
        gtirb::Node *ExistingBlock;
        uint64_t Target;
        uint64_t NamedAddress;
        size_t GeometryIndex;
        size_t GeometryPartitionIndex;
        std::string Name;
        bool RebindToGeometry;
        gtirb::Symbol *Published;
    };
    struct PreparedPcRelativeExpression
    {
        const PcRelativeCandidatePlan *Candidate;
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        size_t SymbolIndex;
        int64_t Addend;
        ddisasm::pcrel::ExpressionAction Action;
        uint32_t ExistingCount;
        bool Conditional;
        bool Jne;
        uint64_t InstructionOffset;
    };
    std::vector<PreparedPcRelativeSymbol> PreparedPcRelativeSymbols;
    std::map<std::tuple<uint64_t, uint64_t, std::string>, size_t>
        PreparedPcRelativeSymbolIndex;
    auto PreparePcRelativeSymbol =
        [&](const PcRelativeCandidatePlan &Candidate)
        -> std::optional<std::pair<size_t, int64_t>> {
        const uint64_t Target = Candidate.Target;
        if(Candidate.RequireExactCodeAnchor)
        {
            gtirb::Symbol *ExistingSymbol = nullptr;
            if(Candidate.Kind == "call")
            {
                auto Function = FunctionTargets.find(Target);
                if(Function != FunctionTargets.end())
                    ExistingSymbol = Function->second;
            }
            else
            {
                auto Local = LocalTargets.find(Target);
                if(Local != LocalTargets.end())
                    ExistingSymbol = Local->second;
            }
            std::ostringstream DefaultName;
            DefaultName << ".L_" << std::hex << Target;
            std::string Name = ExistingSymbol
                ? ExistingSymbol->getName() : DefaultName.str();
            if(!ExistingSymbol)
            {
                std::vector<gtirb::Symbol *> Named;
                for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
                {
                    if(!Symbol.getAddress()
                       || static_cast<uint64_t>(*Symbol.getAddress()) != Target)
                    {
                        AddPreflightFailure(
                            Candidate.Instruction, Candidate.InstructionSize,
                            Candidate.Operand, Candidate.Width, Target,
                            Candidate.TargetOwner,
                            "planned_target_symbol_name_collision");
                        return std::nullopt;
                    }
                    Named.push_back(&Symbol);
                }
                std::sort(Named.begin(), Named.end(),
                          [](const gtirb::Symbol *Left,
                             const gtirb::Symbol *Right) {
                              return Left->getUUID() < Right->getUUID();
                          });
                if(!Named.empty())
                    ExistingSymbol = Named.front();
            }
            const auto Key = std::make_tuple(Target, Target, Name);
            gtirb::Node *ExistingBlock = nullptr;
            if(ExistingSymbol)
            {
                if(auto *Code =
                       ExistingSymbol->getReferent<gtirb::CodeBlock>())
                    ExistingBlock = Code;
                else if(auto *Data =
                            ExistingSymbol->getReferent<gtirb::DataBlock>())
                    ExistingBlock = Data;
            }
            auto [It, Inserted] = PreparedPcRelativeSymbolIndex.emplace(
                Key, PreparedPcRelativeSymbols.size());
            if(Inserted)
                PreparedPcRelativeSymbols.push_back(
                    {ExistingSymbol, ExistingBlock, Target, Target,
                     std::numeric_limits<size_t>::max(),
                     std::numeric_limits<size_t>::max(),
                     std::move(Name), true, nullptr});
            return std::make_pair(It->second, int64_t{0});
        }

        if(Candidate.RequireExactDataAnchor)
        {
            std::vector<gtirb::DataBlock *> Blocks;
            for(gtirb::DataBlock &Block :
                Module.findDataBlocksAt(gtirb::Addr(Target)))
                if(Block.getSize() != 0)
                    Blocks.push_back(&Block);
            if(Blocks.size() != 1)
            {
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width, Target,
                    Candidate.TargetOwner,
                    "planned_exact_data_anchor_block_not_unique");
                return std::nullopt;
            }
            gtirb::DataBlock *TargetBlock = Blocks[0];
            std::vector<gtirb::Symbol *> ExactDataSymbols;
            if(auto Exact = ExactSymbols.find(Target);
               Exact != ExactSymbols.end())
                for(gtirb::Symbol *Symbol : Exact->second)
                    if(Symbol && !Symbol->getAtEnd()
                       && Symbol->getReferent<gtirb::DataBlock>()
                              == TargetBlock)
                        ExactDataSymbols.push_back(Symbol);
            std::sort(
                ExactDataSymbols.begin(), ExactDataSymbols.end(),
                [](const gtirb::Symbol *Left, const gtirb::Symbol *Right) {
                    return Left->getUUID() < Right->getUUID();
                });
            gtirb::Symbol *ExistingSymbol = ExactDataSymbols.empty()
                ? nullptr : ExactDataSymbols[0];
            std::ostringstream DefaultName;
            DefaultName << ".L_" << std::hex << Target;
            const std::string Name = ExistingSymbol
                ? ExistingSymbol->getName() : DefaultName.str();
            if(!ExistingSymbol)
                for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
                {
                    if(!Symbol.getAddress()
                       || static_cast<uint64_t>(*Symbol.getAddress()) != Target
                       || Symbol.getReferent<gtirb::CodeBlock>())
                    {
                        AddPreflightFailure(
                            Candidate.Instruction,
                            Candidate.InstructionSize, Candidate.Operand,
                            Candidate.Width, Target, Candidate.TargetOwner,
                            "planned_exact_data_anchor_name_collision");
                        return std::nullopt;
                    }
                    if(auto *Data = Symbol.getReferent<gtirb::DataBlock>();
                       Data && Data != TargetBlock)
                    {
                        AddPreflightFailure(
                            Candidate.Instruction,
                            Candidate.InstructionSize, Candidate.Operand,
                            Candidate.Width, Target, Candidate.TargetOwner,
                            "planned_exact_data_anchor_name_collision");
                        return std::nullopt;
                    }
                    if(!ExistingSymbol)
                        ExistingSymbol = &Symbol;
                    else if(ExistingSymbol != &Symbol)
                    {
                        AddPreflightFailure(
                            Candidate.Instruction,
                            Candidate.InstructionSize, Candidate.Operand,
                            Candidate.Width, Target, Candidate.TargetOwner,
                            "planned_exact_data_anchor_name_ambiguous");
                        return std::nullopt;
                    }
                }
            const auto Key = std::make_tuple(Target, Target, Name);
            auto [It, Inserted] = PreparedPcRelativeSymbolIndex.emplace(
                Key, PreparedPcRelativeSymbols.size());
            if(Inserted)
                PreparedPcRelativeSymbols.push_back(
                    {ExistingSymbol, TargetBlock, Target, Target,
                     std::numeric_limits<size_t>::max(),
                     std::numeric_limits<size_t>::max(), Name, false,
                     nullptr});
            return std::make_pair(It->second, int64_t{0});
        }

        gtirb::Symbol *ExistingSymbol = nullptr;
        uint64_t NamedAddress = 0;
        gtirb::Node *ExistingBlock = nullptr;
        if(auto Exact = ExactSymbols.find(Target); Exact != ExactSymbols.end())
            for(gtirb::Symbol *Symbol : Exact->second)
                if(Symbol && !Symbol->getAtEnd()
                   && (Symbol->getReferent<gtirb::CodeBlock>()
                       || Symbol->getReferent<gtirb::DataBlock>()
                       || (Target == PreferredImageBase
                           && Symbol->getName() == "__ImageBase")))
                {
                    ExistingSymbol = Symbol;
                    if(auto *Code =
                           Symbol->getReferent<gtirb::CodeBlock>())
                        ExistingBlock = Code;
                    else if(auto *Data =
                                Symbol->getReferent<gtirb::DataBlock>())
                        ExistingBlock = Data;
                    NamedAddress = Target;
                    break;
                }
        if(!ExistingSymbol && Target == PreferredImageBase
           && PreferredImageBaseSymbol)
        {
            ExistingSymbol = PreferredImageBaseSymbol;
            NamedAddress = PreferredImageBase;
        }
        if(!ExistingSymbol
           && ddisasm::pcrel::isHeaderProxyTarget(
               Target, PreferredImageBase, FirstMappedAddress,
               PreferredImageBaseSymbol != nullptr))
        {
            ExistingSymbol = PreferredImageBaseSymbol;
            NamedAddress = PreferredImageBase;
        }
        std::optional<Anchor> Best;
        auto InspectAnchors = [&](const auto &Blocks) {
            for(const auto &Block : Blocks)
            {
                auto Anchors = AnchorsByReferent.find(Block.getUUID());
                if(Anchors == AnchorsByReferent.end())
                    continue;
                for(const Anchor &CandidateAnchor : Anchors->second)
                    if(CandidateAnchor.Symbol
                       && !CandidateAnchor.Symbol->getAtEnd()
                       && CandidateAnchor.NamedAddress <= Target
                       && (!Best
                           || CandidateAnchor.NamedAddress
                                  > Best->NamedAddress))
                        Best = CandidateAnchor;
            }
        };
        if(!ExistingSymbol)
        {
            InspectAnchors(Module.findCodeBlocksOn(gtirb::Addr(Target)));
            InspectAnchors(Module.findDataBlocksOn(gtirb::Addr(Target)));
            if(Best)
            {
                ExistingSymbol = Best->Symbol;
                if(auto *Code =
                       ExistingSymbol->getReferent<gtirb::CodeBlock>())
                    ExistingBlock = Code;
                else if(auto *Data =
                            ExistingSymbol->getReferent<gtirb::DataBlock>())
                    ExistingBlock = Data;
                NamedAddress = Best->NamedAddress;
            }
        }
        if(!ExistingSymbol)
        {
            std::vector<gtirb::Node *> Blocks;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Target)))
                if(Block.getSize() != 0)
                    Blocks.push_back(&Block);
            for(gtirb::DataBlock &Block :
                Module.findDataBlocksOn(gtirb::Addr(Target)))
                if(Block.getSize() != 0)
                    Blocks.push_back(&Block);
            if(Blocks.size() != 1)
            {
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width, Target,
                    Candidate.TargetOwner,
                    "planned_data_anchor_ambiguous");
                return std::nullopt;
            }
            ExistingBlock = Blocks.front();
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(ExistingBlock))
                NamedAddress = static_cast<uint64_t>(*Code->getAddress());
            else
                NamedAddress = static_cast<uint64_t>(
                    *gtirb::dyn_cast<gtirb::DataBlock>(ExistingBlock)
                         ->getAddress());
        }
        if(ExistingSymbol && !ExistingBlock)
        {
            if(auto *Code =
                   ExistingSymbol->getReferent<gtirb::CodeBlock>())
                ExistingBlock = Code;
            else if(auto *Data =
                        ExistingSymbol->getReferent<gtirb::DataBlock>())
                ExistingBlock = Data;
        }
        std::ostringstream NameBuilder;
        if(ExistingSymbol)
            NameBuilder << ExistingSymbol->getName();
        else
            NameBuilder << ".L_" << std::hex << NamedAddress;
        const std::string Name = NameBuilder.str();
        const auto Key = std::make_tuple(Target, NamedAddress, Name);
        auto [It, Inserted] = PreparedPcRelativeSymbolIndex.emplace(
            Key, PreparedPcRelativeSymbols.size());
        if(Inserted)
            PreparedPcRelativeSymbols.push_back(
                {ExistingSymbol, ExistingBlock, Target, NamedAddress,
                 std::numeric_limits<size_t>::max(),
                 std::numeric_limits<size_t>::max(),
                 Name, false, nullptr});
        return std::make_pair(
            It->second,
            static_cast<int64_t>(Target - NamedAddress));
    };

    auto *PreparedExpressionSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    std::vector<PreparedPcRelativeExpression> PreparedPcRelativeExpressions;
    PreparedPcRelativeExpressions.reserve(PcRelativePlans.size());
    size_t PlannedCorrectExpressions = 0;
    size_t PlannedReplacedExpressions = 0;
    size_t PlannedCreatedExpressions = 0;
    size_t PlannedConditionalExpressions = 0;
    size_t PlannedJneExpressions = 0;
    for(const PcRelativeCandidatePlan &Candidate : PcRelativePlans)
    {
        auto *Interval = gtirb::dyn_cast_or_null<gtirb::ByteInterval>(
            gtirb::Node::getByUUID(Context, Candidate.OperandInterval));
        if(!Interval || !Interval->getAddress())
        {
            AddPreflightFailure(
                Candidate.Instruction, Candidate.InstructionSize,
                Candidate.Operand, Candidate.Width, Candidate.Target,
                Candidate.SourceOwner,
                "prepared_operand_interval_missing");
            continue;
        }
        auto Anchor = PreparePcRelativeSymbol(Candidate);
        if(!Anchor)
            continue;
        const uint64_t Offset = Candidate.Operand
            - static_cast<uint64_t>(*Interval->getAddress());
        const gtirb::Offset ExpressionKey(Interval->getUUID(), Offset);
        uint32_t ExpressionCount = 0;
        ddisasm::pcrel::ExistingExpressionEvidence Evidence;
        gtirb::Symbol *DesiredExisting =
            PreparedPcRelativeSymbols[Anchor->first].Existing;
        for(auto Expression :
            Interval->findSymbolicExpressionsAtOffset(Offset))
        {
            if(Expression.getOffset() != Offset)
                continue;
            ++ExpressionCount;
            const auto *Value = std::get_if<gtirb::SymAddrConst>(
                &Expression.getSymbolicExpression());
            Evidence.Exists = true;
            Evidence.SymAddrConst = Value != nullptr;
            if(!Value || !Value->Sym || !Value->Sym->getAddress())
                continue;
            const int64_t Resolved = static_cast<int64_t>(
                static_cast<uint64_t>(*Value->Sym->getAddress()))
                + Value->Offset;
            const bool RequireExactAnchor =
                Candidate.RequireExactCodeAnchor
                || Candidate.RequireExactDataAnchor;
            Evidence.ExactAnchor = Resolved >= 0
                && static_cast<uint64_t>(Resolved) == Candidate.Target
                && (!RequireExactAnchor
                    || (DesiredExisting
                        && Value->Sym == DesiredExisting));
            Evidence.ExpectedAddend = RequireExactAnchor
                ? Value->Offset == 0 : true;
            Evidence.OnlyPcRelAttribute =
                Value->Attributes.size() == 1
                && Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0;
            Evidence.ExpectedWidth = PreparedExpressionSizes
                && PreparedExpressionSizes->count(ExpressionKey) != 0
                && PreparedExpressionSizes->at(ExpressionKey)
                       == Candidate.Width;
            if(Candidate.RequireExactCodeAnchor)
            {
                const auto *TargetBlock =
                    Value->Sym->getReferent<gtirb::CodeBlock>();
                Evidence.ExactCodeReferent = Value->Offset == 0
                    && !Value->Sym->getAtEnd() && TargetBlock
                    && TargetBlock->getAddress()
                    && static_cast<uint64_t>(*TargetBlock->getAddress())
                           == Candidate.Target;
            }
            else if(Candidate.RequireExactDataAnchor)
            {
                const auto *TargetBlock =
                    Value->Sym->getReferent<gtirb::DataBlock>();
                Evidence.ExactCodeReferent = Value->Offset == 0
                    && !Value->Sym->getAtEnd() && TargetBlock
                    && TargetBlock->getAddress()
                    && static_cast<uint64_t>(*TargetBlock->getAddress())
                           == Candidate.Target;
            }
            else
                Evidence.ExactCodeReferent = true;
        }
        Evidence.Single = ExpressionCount == 1;
        const auto Action = ddisasm::pcrel::expressionAction(
            Evidence, Candidate.RequireExactCodeAnchor
                          || Candidate.RequireExactDataAnchor);
        PlannedCorrectExpressions +=
            Action == ddisasm::pcrel::ExpressionAction::Keep;
        PlannedReplacedExpressions +=
            Action == ddisasm::pcrel::ExpressionAction::Replace;
        PlannedCreatedExpressions +=
            Action == ddisasm::pcrel::ExpressionAction::Create;
        const bool Conditional = Candidate.Kind == "jcc8"
            || Candidate.Kind == "jcc32";
        const bool Jne = JneOperands.count(Candidate.Operand) != 0;
        PlannedConditionalExpressions += Conditional;
        PlannedJneExpressions += Jne;
        PreparedPcRelativeExpressions.push_back(
            {&Candidate, Interval, Offset, Anchor->first, Anchor->second,
             Action, ExpressionCount, Conditional, Jne,
             Candidate.Instruction
                 - static_cast<uint64_t>(*Interval->getAddress())});
    }
    if(PreparedPcRelativeExpressions.size() != PcRelativePlans.size())
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "prepared_expression_plan_count_mismatch");
    if(PlannedCorrectExpressions + PlannedReplacedExpressions
               + PlannedCreatedExpressions
           != PcRelativePlans.size()
       || PlannedConditionalExpressions
                  + SuppressedInlineRvaConditionalCandidates
                  + SuppressedFunctionEntryOverlapConditionalCandidates
                  + SuppressedImageRelativeDataConditionalCandidates
              != ConditionalOperandTargets.size()
       || PlannedJneExpressions + SuppressedInlineRvaJneCandidates
                  + SuppressedFunctionEntryOverlapJneCandidates
                  + SuppressedImageRelativeDataJneCandidates
              != JneOperands.size())
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "prepared_expression_class_count_mismatch");
    std::vector<const GeometryPlan *> PreparedGeometryPublishOrder;
    std::map<uint64_t, size_t> PreparedGeometryIndexByAddress;
    PreparedGeometryPublishOrder.reserve(GeometryPlans.size());
    for(const auto &[Address, Plan] : GeometryPlans)
    {
        (void)Address;
        const size_t GeometryIndex =
            PreparedGeometryPublishOrder.size();
        for(const GeometryRequest &Request : Plan.Requests)
        {
            auto [Existing, Inserted] =
                PreparedGeometryIndexByAddress.emplace(
                    Request.Address, GeometryIndex);
            if(!Inserted && Existing->second != GeometryIndex)
                AddPreflightFailure(
                    Request.Instruction, Request.InstructionSize,
                    Request.Operand, Request.Width, Request.Target,
                    Request.Owner,
                    "prepared_geometry_request_maps_to_multiple_unions");
        }
        PreparedGeometryPublishOrder.push_back(&Plan);
    }
    if(PreparedGeometryIndexByAddress.size()
       != GeometryRequestAddressesAfterMerge.size())
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "prepared_geometry_request_address_count_mismatch");
    enum class PreparedPcRelativePartitionKind : uint8_t
    {
        Code,
        Data,
    };
    struct PreparedPcRelativePartition
    {
        PreparedPcRelativePartitionKind Kind;
        uint64_t Begin;
        uint64_t End;
        gtirb::DecodeMode DecodeMode;
        std::optional<std::string> Encoding;
        std::optional<uint64_t> Alignment;
        std::optional<uint64_t> Owner;
        gtirb::Node *Reuse;
        gtirb::Node *Published;
        uint64_t ViewId{0};
        gtirb::Node *LineageSource{nullptr};
    };
    struct PreparedPcRelativeGeometryBinding
    {
        gtirb::Symbol *Symbol;
        size_t PartitionIndex;
        bool AtEnd;
        uint64_t EffectiveAddress;
        bool Integral;
    };
    struct PreparedPcRelativeGeometry
    {
        const GeometryPlan *Source;
        gtirb::ByteInterval *Interval;
        std::vector<gtirb::Node *> Remove;
        std::vector<PreparedPcRelativePartition> Partitions;
        std::vector<PreparedPcRelativeGeometryBinding> Bindings;
        size_t ExactPartitionIndex;
        std::map<uint64_t, size_t> ExactPartitionByAddress;
        std::vector<uint64_t> AtomicPartitionIds;
        size_t PublishedPartitions{0};
        bool RemovalsPublished{false};
    };
    auto *PreparedPcRelativeEncodings =
        Module.getAuxData<gtirb::schema::Encodings>();
    auto *PreparedPcRelativeAlignments =
        Module.getAuxData<gtirb::schema::Alignment>();
    auto EncodingOf = [&](gtirb::Node *Node) -> std::optional<std::string> {
        if(!PreparedPcRelativeEncodings)
            return std::nullopt;
        auto It = PreparedPcRelativeEncodings->find(Node->getUUID());
        return It == PreparedPcRelativeEncodings->end()
            ? std::nullopt : std::optional<std::string>(It->second);
    };
    auto AlignmentOf = [&](gtirb::Node *Node) -> std::optional<uint64_t> {
        if(!PreparedPcRelativeAlignments)
            return std::nullopt;
        auto It = PreparedPcRelativeAlignments->find(Node->getUUID());
        return It == PreparedPcRelativeAlignments->end()
            ? std::nullopt : std::optional<uint64_t>(It->second);
    };
    std::vector<PreparedPcRelativeGeometry> PreparedPcRelativeGeometryPlans;
    PreparedPcRelativeGeometryPlans.reserve(
        PreparedGeometryPublishOrder.size());
    size_t PreparedAtEndSymbols = 0;
    for(const GeometryPlan *SourcePlan : PreparedGeometryPublishOrder)
    {
        PreparedPcRelativeGeometry Prepared{
            SourcePlan, nullptr, {}, {}, {},
            std::numeric_limits<size_t>::max(), {}, {}, 0, false};
        Prepared.Interval = gtirb::dyn_cast_or_null<gtirb::ByteInterval>(
            gtirb::Node::getByUUID(Context, *SourcePlan->Interval));
        std::vector<gtirb::Node *> OldCode;
        std::vector<gtirb::Node *> OldData;
        for(const gtirb::UUID &Uuid : SourcePlan->OldCodeBlocks)
            if(gtirb::Node *Node = gtirb::Node::getByUUID(Context, Uuid))
                OldCode.push_back(Node);
        for(const gtirb::UUID &Uuid : SourcePlan->OldDataBlocks)
            if(gtirb::Node *Node = gtirb::Node::getByUUID(Context, Uuid))
                OldData.push_back(Node);
        gtirb::DecodeMode DecodeMode = gtirb::DecodeMode::Default;
        for(gtirb::Node *Node : OldCode)
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node);
               Code && Code->getSize() != 0)
            {
                DecodeMode = Code->getDecodeMode();
                break;
            }
        struct PreparedOldCodeSpan
        {
            uint64_t Begin;
            uint64_t End;
            gtirb::CodeBlock *Block;
        };
        std::vector<PreparedOldCodeSpan> IndexedOldCode;
        for(gtirb::Node *Node : OldCode)
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node);
               Code && Code->getAddress() && Code->getSize() != 0)
                IndexedOldCode.push_back(
                    {static_cast<uint64_t>(*Code->getAddress()),
                     static_cast<uint64_t>(*Code->getAddress())
                         + Code->getSize(),
                     Code});
        std::sort(
            IndexedOldCode.begin(), IndexedOldCode.end(),
            [](const PreparedOldCodeSpan &Left,
               const PreparedOldCodeSpan &Right) {
                return std::tie(Left.Begin, Left.End)
                    < std::tie(Right.Begin, Right.End);
            });
        std::vector<uint64_t> IndexedOldCodePrefixEnd;
        uint64_t IndexedMaximumEnd = 0;
        for(const PreparedOldCodeSpan &Span : IndexedOldCode)
        {
            IndexedMaximumEnd = std::max(IndexedMaximumEnd, Span.End);
            IndexedOldCodePrefixEnd.push_back(IndexedMaximumEnd);
        }
        const auto VisitOldCode = [&](uint64_t Begin, uint64_t End,
                                      const auto &Visitor) {
            const size_t High = static_cast<size_t>(std::lower_bound(
                IndexedOldCode.begin(), IndexedOldCode.end(), End,
                [](const PreparedOldCodeSpan &Span, uint64_t Address) {
                    return Span.Begin < Address;
                }) - IndexedOldCode.begin());
            const size_t Low = static_cast<size_t>(std::upper_bound(
                IndexedOldCodePrefixEnd.begin(),
                IndexedOldCodePrefixEnd.begin() + High, Begin)
                - IndexedOldCodePrefixEnd.begin());
            for(size_t Index = Low; Index < High; ++Index)
                if(IndexedOldCode[Index].Begin < End
                   && Begin < IndexedOldCode[Index].End)
                    Visitor(IndexedOldCode[Index]);
        };
        std::map<uint64_t, std::vector<const GeometryRequest *>>
            RequestsByAddress;
        for(const GeometryRequest &Request : SourcePlan->Requests)
            RequestsByAddress[Request.Address].push_back(&Request);
        auto AddPartition = [&](PreparedPcRelativePartitionKind Kind,
                                uint64_t Begin, uint64_t End,
                                gtirb::Node *Reuse,
                                std::optional<std::string> Encoding,
                                std::optional<uint64_t> Alignment,
                                std::optional<uint64_t> Owner) {
            const size_t Index = Prepared.Partitions.size();
            Prepared.Partitions.push_back(
                {Kind, Begin, End, DecodeMode, std::move(Encoding),
                 Alignment, Owner, Reuse, nullptr});
            if(Kind == PreparedPcRelativePartitionKind::Code)
                if(auto Requests = RequestsByAddress.find(Begin);
                   Requests != RequestsByAddress.end())
                for(const GeometryRequest *RequestPointer : Requests->second)
                {
                    const GeometryRequest &Request = *RequestPointer;
                    if(Begin == Request.Address
                       && Request.Address
                              <= std::numeric_limits<uint64_t>::max()
                                  - Request.Size
                       && Request.Address + Request.Size <= End)
                    {
                        auto [Existing, Inserted] =
                            Prepared.ExactPartitionByAddress.emplace(
                                Request.Address, Index);
                        if(!Inserted && Existing->second != Index)
                            AddPreflightFailure(
                                Request.Instruction,
                                Request.InstructionSize,
                                Request.Operand, Request.Width,
                                Request.Target, Request.Owner,
                                "prepared_geometry_request_partition_ambiguous");
                    }
                }
            return Index;
        };
        if(SourcePlan->Repair)
        {
            Prepared.Remove.insert(
                Prepared.Remove.end(), OldCode.begin(), OldCode.end());
            Prepared.Remove.insert(
                Prepared.Remove.end(), OldData.begin(), OldData.end());
            for(size_t Index = 0;
                Index < SourcePlan->Repair->CodeSpans.size(); ++Index)
            {
                const AnalyzerCodeSpan &Span =
                    SourcePlan->Repair->CodeSpans[Index];
                const AnalyzerCodeSpanMetadata &Metadata =
                    SourcePlan->Repair->CodeMetadata[Index];
                AddPartition(
                    PreparedPcRelativePartitionKind::Code,
                    Span.Begin, Span.End, nullptr, Metadata.Encoding,
                    Metadata.Alignment, Metadata.Owner);
            }
            for(const AnalyzerDataSpanPlan &Span :
                SourcePlan->Repair->DataSpans)
                AddPartition(
                    PreparedPcRelativePartitionKind::Data,
                    Span.Begin, Span.End, nullptr, Span.Encoding,
                    Span.Alignment, std::nullopt);
        }
        else
        {
            const bool CanonicalNonRepairUnion =
                SourcePlan->CanonicalUnion.has_value();
            std::set<uint64_t> AllAnchorCuts;
            std::vector<gtirb::Node *> AllAnchorSources = OldCode;
            AllAnchorSources.insert(
                AllAnchorSources.end(), OldData.begin(), OldData.end());
            for(gtirb::Node *Node : AllAnchorSources)
                if(auto Anchors = AnchorsByReferent.find(Node->getUUID());
                   Anchors != AnchorsByReferent.end())
                    for(const Anchor &Anchor : Anchors->second)
                        if(Anchor.Symbol)
                            AllAnchorCuts.insert(Anchor.NamedAddress);
            if(CanonicalNonRepairUnion)
            {
                Prepared.Remove.insert(
                    Prepared.Remove.end(), OldCode.begin(),
                    OldCode.end());
                for(gtirb::Node *Node : OldCode)
                    if(auto *Code =
                           gtirb::dyn_cast<gtirb::CodeBlock>(Node);
                       Code && Code->getSize() != 0
                       && Code->getDecodeMode() != DecodeMode)
                        AddPreflightFailure(
                            SourcePlan->Instruction,
                            SourcePlan->InstructionSize,
                            SourcePlan->Operand, SourcePlan->Width,
                            SourcePlan->Target, SourcePlan->Owner,
                            "prepared_geometry_union_decode_mode_conflict");
                std::set<uint64_t> SafeSymbolCuts;
                for(uint64_t Address : AllAnchorCuts)
                    if(SourcePlan->ExpandedBegin < Address
                       && Address < SourcePlan->ExpandedEnd
                       && AnalyzerInstructionBoundaries.count(Address) != 0)
                        SafeSymbolCuts.insert(Address);
                const AnalyzerRepairSpanPlan &Union =
                    *SourcePlan->CanonicalUnion;
                for(size_t SpanIndex = 0;
                    SpanIndex < Union.CodeSpans.size(); ++SpanIndex)
                {
                    const AnalyzerCodeSpan &Span =
                        Union.CodeSpans[SpanIndex];
                    const AnalyzerCodeSpanMetadata &Metadata =
                        Union.CodeMetadata[SpanIndex];
                    std::optional<std::string> SegmentEncoding =
                        Metadata.Encoding;
                    std::optional<uint64_t> SegmentAlignment =
                        Metadata.Alignment;
                    VisitOldCode(
                        Span.Begin, Span.End,
                        [&](const PreparedOldCodeSpan &Old) {
                        gtirb::CodeBlock *Code = Old.Block;
                        const uint64_t Begin = Old.Begin;
                        if(auto Encoding = EncodingOf(Code))
                        {
                            if(SegmentEncoding
                               && *SegmentEncoding != *Encoding)
                                AddPreflightFailure(
                                    SourcePlan->Instruction,
                                    SourcePlan->InstructionSize,
                                    SourcePlan->Operand,
                                    SourcePlan->Width,
                                    SourcePlan->Target,
                                    SourcePlan->Owner,
                                    "prepared_geometry_union_encoding_conflict");
                            else
                                SegmentEncoding = Encoding;
                        }
                        if(Begin == Span.Begin)
                            if(auto Alignment = AlignmentOf(Code))
                            {
                                if(SegmentAlignment
                                   && *SegmentAlignment != *Alignment)
                                    AddPreflightFailure(
                                        SourcePlan->Instruction,
                                        SourcePlan->InstructionSize,
                                        SourcePlan->Operand,
                                        SourcePlan->Width,
                                        SourcePlan->Target,
                                        SourcePlan->Owner,
                                        "prepared_geometry_union_alignment_conflict");
                                else
                                    SegmentAlignment = Alignment;
                            }
                    });
                    std::set<uint64_t> Cuts{Span.Begin, Span.End};
                    for(auto Cut = SafeSymbolCuts.upper_bound(
                            Span.Begin);
                        Cut != SafeSymbolCuts.end()
                            && *Cut < Span.End;
                        ++Cut)
                        Cuts.insert(*Cut);
                    bool FirstSegment = true;
                    for(auto Begin = Cuts.begin(), End = std::next(Begin);
                        End != Cuts.end(); ++Begin, ++End)
                    {
                        AddPartition(
                            PreparedPcRelativePartitionKind::Code,
                            *Begin, *End, nullptr,
                            SegmentEncoding,
                            FirstSegment ? SegmentAlignment
                                         : std::nullopt,
                            Metadata.Owner);
                        FirstSegment = false;
                    }
                }
                for(gtirb::Node *Node : OldCode)
                {
                    auto *Code =
                        gtirb::dyn_cast<gtirb::CodeBlock>(Node);
                    if(!Code || !Code->getAddress()
                       || Code->getSize() == 0)
                        continue;
                    const uint64_t Begin = static_cast<uint64_t>(
                        *Code->getAddress());
                    const uint64_t End = Begin + Code->getSize();
                    const std::optional<std::string> Encoding =
                        EncodingOf(Code);
                    if(Begin < SourcePlan->ExpandedBegin
                       && AnalyzerInstructionBoundaries.count(Begin) != 0
                       && AnalyzerInstructionBoundaries.count(
                              SourcePlan->ExpandedBegin) != 0)
                    {
                        const size_t Partition = AddPartition(
                            PreparedPcRelativePartitionKind::Code,
                            Begin, SourcePlan->ExpandedBegin, nullptr,
                            Encoding, AlignmentOf(Code),
                            ResolveAnalyzerBlockOwner(Begin));
                        Prepared.Partitions[Partition].LineageSource =
                            Code;
                    }
                    if(SourcePlan->ExpandedEnd < End
                       && AnalyzerInstructionBoundaries.count(
                              SourcePlan->ExpandedEnd) != 0
                       && AnalyzerInstructionBoundaries.count(End) != 0)
                    {
                        const size_t Partition = AddPartition(
                            PreparedPcRelativePartitionKind::Code,
                            SourcePlan->ExpandedEnd, End, nullptr,
                            Encoding, std::nullopt,
                            ResolveAnalyzerBlockOwner(
                                SourcePlan->ExpandedEnd));
                        Prepared.Partitions[Partition].LineageSource =
                            Code;
                    }
                }
            }
            else
            {
                gtirb::CodeBlock *Exact = nullptr;
                gtirb::CodeBlock *Containing = nullptr;
                for(gtirb::Node *Node : OldCode)
                {
                    auto *Code =
                        gtirb::dyn_cast<gtirb::CodeBlock>(Node);
                    if(!Code || !Code->getAddress()
                       || Code->getSize() == 0)
                        continue;
                    const uint64_t Begin =
                        static_cast<uint64_t>(*Code->getAddress());
                    const uint64_t End = Begin + Code->getSize();
                    if(Begin == SourcePlan->Address
                       && SourcePlan->Address + SourcePlan->Size
                              <= End)
                        Exact = Code;
                    else if(Begin < SourcePlan->Address
                            && SourcePlan->Address < End
                            && SourcePlan->Address
                                       + SourcePlan->Size
                                   <= End)
                        Containing = Code;
                }
                if(Exact)
                    AddPartition(
                        PreparedPcRelativePartitionKind::Code,
                        static_cast<uint64_t>(*Exact->getAddress()),
                        static_cast<uint64_t>(*Exact->getAddress())
                            + Exact->getSize(), Exact,
                        EncodingOf(Exact), AlignmentOf(Exact),
                        SourcePlan->Owner);
                else if(Containing)
                {
                    const uint64_t Begin =
                        static_cast<uint64_t>(
                            *Containing->getAddress());
                    const uint64_t End =
                        Begin + Containing->getSize();
                    AddPartition(
                        PreparedPcRelativePartitionKind::Code,
                        Begin, SourcePlan->Address, Containing,
                        EncodingOf(Containing),
                        AlignmentOf(Containing), std::nullopt);
                    const size_t RightPartition = AddPartition(
                        PreparedPcRelativePartitionKind::Code,
                        SourcePlan->Address, End, nullptr,
                        EncodingOf(Containing), std::nullopt,
                        SourcePlan->Owner);
                    Prepared.Partitions[RightPartition].LineageSource =
                        Containing;
                }
                else
                {
                    for(gtirb::Node *Node : OldCode)
                        Prepared.Remove.push_back(Node);
                    AddPartition(
                        PreparedPcRelativePartitionKind::Code,
                        SourcePlan->Address,
                        SourcePlan->Address + SourcePlan->Size,
                        nullptr, std::nullopt, std::nullopt,
                        SourcePlan->Owner);
                }
            }
            std::vector<std::pair<uint64_t, uint64_t>> DataCarves;
            if(SourcePlan->CanonicalUnion)
                for(const AnalyzerCodeSpan &Span :
                    SourcePlan->CanonicalUnion->CodeSpans)
                    DataCarves.emplace_back(Span.Begin, Span.End);
            else
                DataCarves.emplace_back(
                    SourcePlan->Address,
                    SourcePlan->Address + SourcePlan->Size);
            std::sort(DataCarves.begin(), DataCarves.end());
            std::vector<std::pair<uint64_t, uint64_t>> MergedDataCarves;
            for(const auto &[Begin, End] : DataCarves)
            {
                if(Begin >= End)
                    continue;
                if(MergedDataCarves.empty()
                   || MergedDataCarves.back().second < Begin)
                    MergedDataCarves.emplace_back(Begin, End);
                else if(End > MergedDataCarves.back().second)
                    MergedDataCarves.back().second = End;
            }
            uint64_t DataViewId = 1;
            for(gtirb::Node *Node : OldData)
            {
                auto *Data = gtirb::dyn_cast<gtirb::DataBlock>(Node);
                if(!Data || !Data->getAddress() || Data->getSize() == 0)
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Data->getAddress());
                const uint64_t End = Begin + Data->getSize();
                Prepared.Remove.push_back(Data);
                uint64_t ResidualBegin = Begin;
                auto Carve = std::lower_bound(
                    MergedDataCarves.begin(), MergedDataCarves.end(),
                    Begin,
                    [](const auto &Span, uint64_t Address) {
                        return Span.second <= Address;
                    });
                auto AddDataResidual = [&](uint64_t ResidualEnd) {
                    if(ResidualBegin >= ResidualEnd)
                        return;
                    uint64_t PieceBegin = ResidualBegin;
                    auto Cut = AllAnchorCuts.upper_bound(PieceBegin);
                    while(Cut != AllAnchorCuts.end()
                          && *Cut < ResidualEnd)
                    {
                        const size_t PartitionIndex = AddPartition(
                            PreparedPcRelativePartitionKind::Data,
                            PieceBegin, *Cut, nullptr, EncodingOf(Data),
                            PieceBegin == Begin ? AlignmentOf(Data)
                                                : std::nullopt,
                            std::nullopt);
                        Prepared.Partitions[PartitionIndex].ViewId =
                            DataViewId;
                        Prepared.Partitions[PartitionIndex].LineageSource =
                            Data;
                        PieceBegin = *Cut++;
                    }
                    const size_t PartitionIndex = AddPartition(
                        PreparedPcRelativePartitionKind::Data,
                        PieceBegin, ResidualEnd, nullptr,
                        EncodingOf(Data),
                        PieceBegin == Begin ? AlignmentOf(Data)
                                            : std::nullopt,
                        std::nullopt);
                    Prepared.Partitions[PartitionIndex].ViewId = DataViewId;
                    Prepared.Partitions[PartitionIndex].LineageSource = Data;
                };
                for(; Carve != MergedDataCarves.end()
                      && Carve->first < End;
                    ++Carve)
                {
                    const uint64_t CarveBegin =
                        std::max(Begin, Carve->first);
                    const uint64_t CarveEnd =
                        std::min(End, Carve->second);
                    AddDataResidual(CarveBegin);
                    if(CarveEnd > ResidualBegin)
                        ResidualBegin = CarveEnd;
                }
                AddDataResidual(End);
                ++DataViewId;
            }
        }
        for(gtirb::Node *Node : OldCode)
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node);
               Code && Code->getSize() == 0)
                Prepared.Remove.push_back(Node);
        std::sort(
            Prepared.Remove.begin(), Prepared.Remove.end(),
            [](const gtirb::Node *Left, const gtirb::Node *Right) {
                return Left->getUUID() < Right->getUUID();
            });
        Prepared.Remove.erase(
            std::unique(
                Prepared.Remove.begin(), Prepared.Remove.end(),
                [](const gtirb::Node *Left, const gtirb::Node *Right) {
                    return Left->getUUID() == Right->getUUID();
                }),
            Prepared.Remove.end());
        std::set<gtirb::Node *> Reused;
        for(const PreparedPcRelativePartition &Partition :
            Prepared.Partitions)
            if(Partition.Reuse)
                Reused.insert(Partition.Reuse);
        Prepared.Remove.erase(
            std::remove_if(
                Prepared.Remove.begin(), Prepared.Remove.end(),
                [&](gtirb::Node *Node) { return Reused.count(Node) != 0; }),
            Prepared.Remove.end());
        std::vector<gtirb::Node *> BindingSources(
            Prepared.Remove.begin(), Prepared.Remove.end());
        BindingSources.insert(
            BindingSources.end(), Reused.begin(), Reused.end());
        std::sort(
            BindingSources.begin(), BindingSources.end(),
            [](const gtirb::Node *Left, const gtirb::Node *Right) {
                return Left->getUUID() < Right->getUUID();
            });
        BindingSources.erase(
            std::unique(
                BindingSources.begin(), BindingSources.end(),
                [](const gtirb::Node *Left, const gtirb::Node *Right) {
                    return Left->getUUID() == Right->getUUID();
                }),
            BindingSources.end());
        std::map<uint64_t, std::vector<size_t>> PartitionsByBegin;
        std::map<uint64_t, std::vector<size_t>> PartitionsByEnd;
        for(size_t Index = 0; Index < Prepared.Partitions.size(); ++Index)
        {
            PartitionsByBegin[Prepared.Partitions[Index].Begin]
                .push_back(Index);
            PartitionsByEnd[Prepared.Partitions[Index].End]
                .push_back(Index);
        }
        for(gtirb::Node *Node : BindingSources)
        {
            const PreparedPcRelativePartitionKind SourceKind =
                gtirb::dyn_cast<gtirb::CodeBlock>(Node)
                ? PreparedPcRelativePartitionKind::Code
                : PreparedPcRelativePartitionKind::Data;
            auto Anchors = AnchorsByReferent.find(Node->getUUID());
            if(Anchors == AnchorsByReferent.end())
                continue;
            for(const Anchor &Anchor : Anchors->second)
            {
                if(!Anchor.Symbol)
                    continue;
                const bool AtEnd = Anchor.Symbol->getAtEnd();
                PreparedAtEndSymbols += AtEnd;
                std::optional<size_t> Destination;
                size_t DestinationCount = 0;
                std::optional<size_t> AnyDestination;
                size_t AnyDestinationCount = 0;
                std::optional<size_t> LineageDestination;
                size_t LineageDestinationCount = 0;
                static const std::vector<size_t> NoPartitions;
                const auto Boundary = AtEnd
                    ? PartitionsByEnd.find(Anchor.NamedAddress)
                    : PartitionsByBegin.find(Anchor.NamedAddress);
                const std::vector<size_t> &BoundaryPartitions =
                    Boundary != (AtEnd ? PartitionsByEnd.end()
                                       : PartitionsByBegin.end())
                    ? Boundary->second : NoPartitions;
                for(size_t Index : BoundaryPartitions)
                {
                    const PreparedPcRelativePartition &Partition =
                        Prepared.Partitions[Index];
                    ++AnyDestinationCount;
                    if(AnyDestinationCount == 1)
                        AnyDestination = Index;
                    if(Partition.Reuse == Node
                       || Partition.LineageSource == Node)
                    {
                        ++LineageDestinationCount;
                        if(LineageDestinationCount == 1)
                            LineageDestination = Index;
                    }
                    if(Partition.Kind == SourceKind)
                    {
                        ++DestinationCount;
                        if(DestinationCount == 1)
                            Destination = Index;
                    }
                }
                if(LineageDestinationCount == 1)
                {
                    Destination = LineageDestination;
                    DestinationCount = 1;
                }
                else if(DestinationCount == 0
                        && AnyDestinationCount == 1)
                {
                    Destination = AnyDestination;
                    DestinationCount = 1;
                }
                if(DestinationCount != 1)
                {
                    Destination = std::nullopt;
                    std::ostringstream FailureClass;
                    FailureClass
                        << (AtEnd
                                ? "prepared_geometry_at_end_destination_missing"
                                : "prepared_geometry_symbol_destination_missing")
                        << ":anchor=0x" << std::hex
                        << Anchor.NamedAddress << std::dec
                        << ":symbol=" << Anchor.Symbol->getName()
                        << ":referent=" << Node->getUUID();
                    AddPreflightFailure(
                        SourcePlan->Instruction,
                        SourcePlan->InstructionSize, SourcePlan->Operand,
                        SourcePlan->Width, SourcePlan->Target,
                        SourcePlan->Owner, FailureClass.str());
                }
                Prepared.Bindings.push_back(
                    {Anchor.Symbol,
                     Destination.value_or(
                         std::numeric_limits<size_t>::max()),
                     AtEnd, Anchor.NamedAddress, false});
            }
        }
        for(const GeometryRequest &Request : SourcePlan->Requests)
            if(Prepared.ExactPartitionByAddress.count(
                   Request.Address) != 1)
                AddPreflightFailure(
                    Request.Instruction, Request.InstructionSize,
                    Request.Operand, Request.Width, Request.Target,
                    Request.Owner,
                    "prepared_geometry_exact_partition_missing");
        if(auto Primary = Prepared.ExactPartitionByAddress.find(
               SourcePlan->Address);
           Primary != Prepared.ExactPartitionByAddress.end())
            Prepared.ExactPartitionIndex = Primary->second;
        else
            AddPreflightFailure(
                SourcePlan->Instruction, SourcePlan->InstructionSize,
                SourcePlan->Operand, SourcePlan->Width,
                SourcePlan->Target, SourcePlan->Owner,
                "prepared_geometry_primary_partition_missing");
        if(Prepared.ExactPartitionIndex >= Prepared.Partitions.size())
            AddPreflightFailure(
                SourcePlan->Instruction, SourcePlan->InstructionSize,
                SourcePlan->Operand, SourcePlan->Width,
                SourcePlan->Target, SourcePlan->Owner,
                "prepared_geometry_exact_partition_index_invalid");
        for(const auto &[Address, PartitionIndex] :
            Prepared.ExactPartitionByAddress)
            if(PartitionIndex >= Prepared.Partitions.size()
               || Prepared.Partitions[PartitionIndex].Kind
                      != PreparedPcRelativePartitionKind::Code
               || Prepared.Partitions[PartitionIndex].Begin != Address)
                AddPreflightFailure(
                    SourcePlan->Instruction,
                    SourcePlan->InstructionSize,
                    SourcePlan->Operand, SourcePlan->Width,
                    SourcePlan->Target, SourcePlan->Owner,
                    "prepared_geometry_request_partition_index_invalid");
        for(const PreparedPcRelativeGeometryBinding &Binding :
            Prepared.Bindings)
            if(Binding.PartitionIndex >= Prepared.Partitions.size())
                AddPreflightFailure(
                    SourcePlan->Instruction,
                    SourcePlan->InstructionSize,
                    SourcePlan->Operand, SourcePlan->Width,
                    SourcePlan->Target, SourcePlan->Owner,
                    Binding.AtEnd
                        ? "prepared_geometry_at_end_partition_index_invalid"
                        : "prepared_geometry_symbol_partition_index_invalid");
        PreparedPcRelativeGeometryPlans.push_back(std::move(Prepared));
    }
    for(PreparedPcRelativeSymbol &Symbol : PreparedPcRelativeSymbols)
    {
        if(!Symbol.RebindToGeometry)
            continue;
        auto Geometry = PreparedGeometryIndexByAddress.find(Symbol.Target);
        if(Geometry == PreparedGeometryIndexByAddress.end())
            AddPreflightFailure(
                0, 0, 0, 0, Symbol.Target, std::nullopt,
                "prepared_target_geometry_missing");
        else
        {
            Symbol.GeometryIndex = Geometry->second;
            const PreparedPcRelativeGeometry &PreparedGeometry =
                PreparedPcRelativeGeometryPlans[Geometry->second];
            if(auto Partition =
                   PreparedGeometry.ExactPartitionByAddress.find(
                       Symbol.Target);
               Partition
                   != PreparedGeometry.ExactPartitionByAddress.end())
                Symbol.GeometryPartitionIndex = Partition->second;
            else
                AddPreflightFailure(
                    0, 0, 0, 0, Symbol.Target, std::nullopt,
                    "prepared_target_geometry_partition_missing");
        }
    }

    auto *PublishedMasmBranches =
        Module.getAuxData<gtirb::schema::MasmPCRelativeBranches>();
    auto *PublishedExpressionSizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    namespace PcAtomic = ddisasm::pcrel::atomic;
    PcAtomic::ImmutableMutationPlan PcRelativeMutationPlan;
    PcRelativeMutationPlan.PlanId = 1;
    PcRelativeMutationPlan.ExpectedCandidateCount = PcRelativePlans.size();
    PcRelativeMutationPlan.ExpectedAtEndCount = 0;
    uint64_t NextPcAtomicId = 1;
    std::map<gtirb::UUID, PcAtomic::StableId> PcAtomicIntervalIds;
    std::map<gtirb::UUID, PcAtomic::StableId> PcAtomicBlockIds;
    std::map<PcAtomic::StableId, gtirb::ByteInterval *>
        PcAtomicIntervalPointers;
    std::map<PcAtomic::StableId, gtirb::Node *> PcAtomicBlockPointers;
    std::map<const PcRelativeCandidatePlan *, PcAtomic::StableId>
        PcAtomicCandidateIds;
    auto EnsurePcAtomicInterval = [&](gtirb::ByteInterval *Interval) {
        auto [It, Inserted] = PcAtomicIntervalIds.emplace(
            Interval->getUUID(), NextPcAtomicId);
        if(Inserted)
        {
            ++NextPcAtomicId;
            PcRelativeMutationPlan.Intervals.push_back(
                {It->second,
                 static_cast<uint64_t>(*Interval->getAddress()),
                 Interval->getSize(), It->second, true});
            PcAtomicIntervalPointers.emplace(It->second, Interval);
        }
        return It->second;
    };
    auto EnsurePcAtomicBlock = [&](gtirb::Node *Node) {
        auto [It, Inserted] = PcAtomicBlockIds.emplace(
            Node->getUUID(), NextPcAtomicId);
        if(Inserted)
        {
            ++NextPcAtomicId;
            auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node);
            auto *Data = gtirb::dyn_cast<gtirb::DataBlock>(Node);
            gtirb::ByteInterval *Interval = Code
                ? Code->getByteInterval() : Data->getByteInterval();
            const uint64_t Address = Code
                ? static_cast<uint64_t>(*Code->getAddress())
                : static_cast<uint64_t>(*Data->getAddress());
            const uint64_t Size = Code ? Code->getSize() : Data->getSize();
            PcRelativeMutationPlan.Blocks.push_back(
                {It->second, EnsurePcAtomicInterval(Interval), Address, Size,
                 It->second, 0, 0,
                 Code ? PcAtomic::BlockKind::Code
                      : PcAtomic::BlockKind::Data,
                 true, true});
            PcAtomicBlockPointers.emplace(It->second, Node);
        }
        return It->second;
    };
    for(const PcRelativeCandidatePlan &Candidate : PcRelativePlans)
        PcAtomicCandidateIds.emplace(&Candidate, NextPcAtomicId++);
    std::map<PcAtomic::StableId, const PcRelativeCandidatePlan *>
        PcAtomicCandidateById;
    for(const auto &[Candidate, CandidateId] : PcAtomicCandidateIds)
        PcAtomicCandidateById.emplace(CandidateId, Candidate);
    std::map<uint64_t, PcAtomic::StableId> PcAtomicGeometryBlockIds;
    std::map<PcAtomic::StableId, std::pair<size_t, size_t>>
        PcAtomicGeometryByResultId;
    std::map<PcAtomic::StableId, std::pair<size_t, gtirb::Node *>>
        PcAtomicRemovalByBlockId;
    std::map<PcAtomic::StableId, std::pair<size_t, size_t>>
        PcAtomicSymbolBindingById;
    for(size_t Index = 0;
        Index < PreparedPcRelativeGeometryPlans.size(); ++Index)
    {
        PreparedPcRelativeGeometry &PreparedGeometry =
            PreparedPcRelativeGeometryPlans[Index];
        const GeometryPlan &Geometry = *PreparedGeometry.Source;
        if(Geometry.CandidateIndex >= PcRelativePlans.size()
           || PcRelativePlans[Geometry.CandidateIndex].Operand
                  != Geometry.Operand)
        {
            AddPreflightFailure(
                Geometry.Instruction, Geometry.InstructionSize,
                Geometry.Operand, Geometry.Width, Geometry.Target,
                Geometry.Owner, "atomic_geometry_candidate_missing");
            continue;
        }
        const PcRelativeCandidatePlan &Candidate =
            PcRelativePlans[Geometry.CandidateIndex];
        gtirb::Node *DefaultSource =
            PreparedGeometry.Remove.empty()
            ? nullptr : PreparedGeometry.Remove.front();
        if(!DefaultSource)
            for(const PreparedPcRelativePartition &Partition :
                PreparedGeometry.Partitions)
                if(Partition.Reuse)
                {
                    DefaultSource = Partition.Reuse;
                    break;
                }
        if(!DefaultSource)
        {
            AddPreflightFailure(
                Geometry.Instruction, Geometry.InstructionSize,
                Geometry.Operand, Geometry.Width, Geometry.Target,
                Geometry.Owner, "atomic_geometry_source_missing");
            continue;
        }
        for(gtirb::Node *Removed : PreparedGeometry.Remove)
            (void)EnsurePcAtomicBlock(Removed);
        PreparedGeometry.AtomicPartitionIds.resize(
            PreparedGeometry.Partitions.size(), 0);
        for(size_t PartitionIndex = 0;
            PartitionIndex < PreparedGeometry.Partitions.size();
            ++PartitionIndex)
        {
            const PreparedPcRelativePartition &Partition =
                PreparedGeometry.Partitions[PartitionIndex];
            gtirb::Node *Source = Partition.Reuse
                ? Partition.Reuse : DefaultSource;
            // A reused GTIRB node keeps one stable identity in the immutable
            // model. New partitions reserve a new identity. This makes the
            // modeled final set a true set union rather than two overlapping
            // aliases for the same physical CodeBlock/DataBlock.
            const PcAtomic::StableId ResultBlockId = Partition.Reuse
                ? EnsurePcAtomicBlock(Partition.Reuse)
                : NextPcAtomicId++;
            PreparedGeometry.AtomicPartitionIds[PartitionIndex] =
                ResultBlockId;
            PcAtomicGeometryByResultId.emplace(
                ResultBlockId,
                std::make_pair(Index, PartitionIndex));
            for(const auto &[RequestAddress, ExactPartition] :
                PreparedGeometry.ExactPartitionByAddress)
                if(ExactPartition == PartitionIndex)
                {
                    auto [Existing, Inserted] =
                        PcAtomicGeometryBlockIds.emplace(
                            RequestAddress, ResultBlockId);
                    if(!Inserted && Existing->second != ResultBlockId)
                        AddPreflightFailure(
                            Geometry.Instruction,
                            Geometry.InstructionSize,
                            Geometry.Operand, Geometry.Width,
                            Geometry.Target, Geometry.Owner,
                            "atomic_geometry_request_block_conflict");
                }
            PcRelativeMutationPlan.Geometry.push_back(
                {PcAtomicCandidateIds[&Candidate],
                 EnsurePcAtomicInterval(PreparedGeometry.Interval),
                 EnsurePcAtomicBlock(Source), ResultBlockId,
                 Partition.Begin, Partition.End - Partition.Begin,
                 Partition.Kind
                         == PreparedPcRelativePartitionKind::Code
                     ? PcAtomic::BlockKind::Code
                     : PcAtomic::BlockKind::Data,
                 0, 0, true, true, true});
            PcRelativeMutationPlan.Geometry.back().ViewId =
                Partition.Kind == PreparedPcRelativePartitionKind::Code
                ? 0 : Partition.ViewId;
        }
        for(gtirb::Node *Removed : PreparedGeometry.Remove)
        {
            const PcAtomic::StableId BlockId =
                EnsurePcAtomicBlock(Removed);
            auto [Existing, Inserted] =
                PcAtomicRemovalByBlockId.emplace(
                    BlockId, std::make_pair(Index, Removed));
            if(Inserted)
                PcRelativeMutationPlan.Removals.push_back(
                    {PcAtomicCandidateIds[&Candidate],
                     EnsurePcAtomicInterval(
                         PreparedGeometry.Interval),
                     BlockId, true});
            else if(Existing->second.first != Index)
                AddPreflightFailure(
                    Geometry.Instruction,
                    Geometry.InstructionSize, Geometry.Operand,
                    Geometry.Width, Geometry.Target, Geometry.Owner,
                    "atomic_geometry_shared_removal_not_merged");
        }
        for(size_t BindingIndex = 0;
            BindingIndex < PreparedGeometry.Bindings.size(); ++BindingIndex)
        {
            const PreparedPcRelativeGeometryBinding &Binding =
                PreparedGeometry.Bindings[BindingIndex];
            if(Binding.AtEnd)
                continue;
            if(Binding.PartitionIndex
               >= PreparedGeometry.AtomicPartitionIds.size())
            {
                AddPreflightFailure(
                    Geometry.Instruction, Geometry.InstructionSize,
                    Geometry.Operand, Geometry.Width, Geometry.Target,
                    Geometry.Owner,
                    "atomic_geometry_symbol_partition_index_invalid");
                continue;
            }
            gtirb::Node *OldReferent = nullptr;
            if(auto *Code = Binding.Symbol->getReferent<gtirb::CodeBlock>())
                OldReferent = Code;
            else if(auto *Data =
                        Binding.Symbol->getReferent<gtirb::DataBlock>())
                OldReferent = Data;
            const PcAtomic::StableId SymbolId = NextPcAtomicId++;
            const PcAtomic::StableId OldBlockId = OldReferent
                ? EnsurePcAtomicBlock(OldReferent) : 0;
            const PcAtomic::StableId DestinationBlockId =
                PreparedGeometry.AtomicPartitionIds[
                    Binding.PartitionIndex];
            PcRelativeMutationPlan.SymbolBindings.push_back(
                {PcAtomicCandidateIds[&Candidate], SymbolId, OldBlockId,
                 DestinationBlockId, Binding.EffectiveAddress, false,
                 OldReferent != nullptr, OldReferent != nullptr, true, true});
            PcAtomicSymbolBindingById.emplace(
                SymbolId, std::make_pair(Index, BindingIndex));
        }
    }
    for(const auto &[Address, Geometry] : GeometryPlans)
    {
        (void)Address;
        for(const GeometryRequest &Request : Geometry.Requests)
            if(PcAtomicGeometryBlockIds.count(Request.Address) != 1)
                AddPreflightFailure(
                    Request.Instruction, Request.InstructionSize,
                    Request.Operand, Request.Width, Request.Target,
                    Request.Owner,
                    "atomic_geometry_request_block_missing");
    }
    if(PcAtomicGeometryBlockIds.size()
       != GeometryRequestAddressesAfterMerge.size())
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "atomic_geometry_request_address_count_mismatch");

    // Resolve every source/target span that intersects a geometry domain
    // against the complete prepared final Code partition, not merely the map
    // of request start addresses. This prevents a candidate from retaining a
    // BlockId that is scheduled for removal by another request in the union.
    struct PcAtomicFinalCodeSpan
    {
        uint64_t Begin;
        uint64_t End;
        PcAtomic::StableId BlockId;
    };
    struct PcAtomicAffectedDomain
    {
        uint64_t Begin;
        uint64_t End;
    };
    std::map<gtirb::ByteInterval *, std::vector<PcAtomicFinalCodeSpan>>
        PcAtomicFinalCodeByInterval;
    std::map<gtirb::ByteInterval *, std::vector<PcAtomicAffectedDomain>>
        PcAtomicAffectedDomainsByInterval;
    std::set<gtirb::UUID> PcAtomicRemovedBlockUuids;
    for(size_t GeometryIndex = 0;
        GeometryIndex < PreparedPcRelativeGeometryPlans.size();
        ++GeometryIndex)
    {
        const PreparedPcRelativeGeometry &Geometry =
            PreparedPcRelativeGeometryPlans[GeometryIndex];
        if(!Geometry.Interval)
            continue;
        PcAtomicAffectedDomainsByInterval[Geometry.Interval].push_back(
            {Geometry.Source->ExpandedBegin,
             Geometry.Source->ExpandedEnd});
        for(gtirb::Node *Removed : Geometry.Remove)
            PcAtomicRemovedBlockUuids.insert(Removed->getUUID());
        for(size_t PartitionIndex = 0;
            PartitionIndex < Geometry.Partitions.size(); ++PartitionIndex)
        {
            const PreparedPcRelativePartition &Partition =
                Geometry.Partitions[PartitionIndex];
            if(Partition.Kind
                   != PreparedPcRelativePartitionKind::Code
               || Partition.Begin >= Partition.End
               || PartitionIndex
                      >= Geometry.AtomicPartitionIds.size())
                continue;
            PcAtomicFinalCodeByInterval[Geometry.Interval].push_back(
                {Partition.Begin, Partition.End,
                 Geometry.AtomicPartitionIds[PartitionIndex]});
        }
    }
    for(auto &[Interval, Domains] : PcAtomicAffectedDomainsByInterval)
    {
        (void)Interval;
        std::sort(
            Domains.begin(), Domains.end(),
            [](const PcAtomicAffectedDomain &Left,
               const PcAtomicAffectedDomain &Right) {
                return std::tie(Left.Begin, Left.End)
                    < std::tie(Right.Begin, Right.End);
            });
        std::vector<PcAtomicAffectedDomain> Merged;
        for(const PcAtomicAffectedDomain &Domain : Domains)
        {
            if(Domain.Begin >= Domain.End)
                continue;
            if(Merged.empty()
               || Merged.back().End < Domain.Begin)
                Merged.push_back(Domain);
            else if(Domain.End > Merged.back().End)
                Merged.back().End = Domain.End;
        }
        Domains = std::move(Merged);
    }
    for(auto &[Interval, Spans] : PcAtomicFinalCodeByInterval)
    {
        std::sort(
            Spans.begin(), Spans.end(),
            [](const PcAtomicFinalCodeSpan &Left,
               const PcAtomicFinalCodeSpan &Right) {
                return std::tie(Left.Begin, Left.End, Left.BlockId)
                    < std::tie(Right.Begin, Right.End, Right.BlockId);
            });
        const PcAtomicFinalCodeSpan *Previous = nullptr;
        for(const PcAtomicFinalCodeSpan &Span : Spans)
        {
            if(Previous && Span.Begin < Previous->End)
                AddPreflightFailure(
                    0, 0, 0, 0, Span.Begin, std::nullopt,
                    "prepared_final_code_partition_overlap");
            if(!Previous || Span.End > Previous->End)
                Previous = &Span;
        }
        (void)Interval;
    }
    auto ResolvePcAtomicFinalCodeSpan =
        [&](gtirb::ByteInterval *Interval, uint64_t Begin,
            uint64_t Size, const PcRelativeCandidatePlan &Candidate,
            const char *MissingClass)
        -> std::optional<PcAtomic::StableId> {
        if(!Interval || Size == 0
           || Begin > std::numeric_limits<uint64_t>::max() - Size)
            return std::nullopt;
        const uint64_t End = Begin + Size;
        const auto DomainsIt =
            PcAtomicAffectedDomainsByInterval.find(Interval);
        if(DomainsIt == PcAtomicAffectedDomainsByInterval.end())
            return std::nullopt;
        const auto &Domains = DomainsIt->second;
        auto NextDomain = std::upper_bound(
            Domains.begin(), Domains.end(), Begin,
            [](uint64_t Address,
               const PcAtomicAffectedDomain &Value) {
                return Address < Value.Begin;
            });
        const PcAtomicAffectedDomain *Domain = nullptr;
        if(NextDomain != Domains.begin())
        {
            const auto Previous = std::prev(NextDomain);
            if(Begin < Previous->End && Previous->Begin < End)
                Domain = &*Previous;
        }
        if(!Domain && NextDomain != Domains.end()
           && Begin < NextDomain->End && NextDomain->Begin < End)
            Domain = &*NextDomain;
        if(!Domain)
            return std::nullopt;

        const auto SpansIt = PcAtomicFinalCodeByInterval.find(Interval);
        const PcAtomicFinalCodeSpan *Match = nullptr;
        size_t MatchCount = 0;
        if(SpansIt != PcAtomicFinalCodeByInterval.end())
        {
            const auto &Spans = SpansIt->second;
            auto Span = std::upper_bound(
                Spans.begin(), Spans.end(), Begin,
                [](uint64_t Address,
                   const PcAtomicFinalCodeSpan &Value) {
                    return Address < Value.Begin;
                });
            if(Span != Spans.begin())
                --Span;
            for(; Span != Spans.end() && Span->Begin <= Begin; ++Span)
                if(Span->Begin <= Begin && End <= Span->End)
                {
                    Match = &*Span;
                    ++MatchCount;
                }
        }
        if(MatchCount != 1)
        {
            AddPreflightFailure(
                Candidate.Instruction, Candidate.InstructionSize,
                Candidate.Operand, Candidate.Width, Candidate.Target,
                Candidate.SourceOwner, MissingClass);
            return PcAtomic::StableId{0};
        }
        return Match->BlockId;
    };
    std::map<uint64_t, size_t> MissingFunctionOwnerCandidates;
    const auto RecordMissingFunctionOwner =
        [&](const std::optional<uint64_t> &Owner, size_t CandidateIndex) {
            if(!Owner || InferredFunctionEntries.count(*Owner) != 0
               || PlannedAnalyzerFunctionByEntry.count(*Owner) != 0)
                return;
            MissingFunctionOwnerCandidates.emplace(*Owner, CandidateIndex);
        };
    for(size_t CandidateIndex = 0;
        CandidateIndex < PcRelativePlans.size(); ++CandidateIndex)
    {
        RecordMissingFunctionOwner(
            PcRelativePlans[CandidateIndex].SourceOwner, CandidateIndex);
        RecordMissingFunctionOwner(
            PcRelativePlans[CandidateIndex].TargetOwner, CandidateIndex);
    }
    for(const PreparedPcRelativeGeometry &Geometry :
        PreparedPcRelativeGeometryPlans)
        for(const PreparedPcRelativePartition &Partition :
            Geometry.Partitions)
            if(Partition.Owner)
                RecordMissingFunctionOwner(
                    Partition.Owner, Geometry.Source->CandidateIndex);

    std::map<uint64_t, std::vector<std::pair<size_t, size_t>>>
        PlannedCodePartitionsByBegin;
    for(size_t GeometryIndex = 0;
        GeometryIndex < PreparedPcRelativeGeometryPlans.size(); ++GeometryIndex)
    {
        const PreparedPcRelativeGeometry &Geometry =
            PreparedPcRelativeGeometryPlans[GeometryIndex];
        for(size_t PartitionIndex = 0;
            PartitionIndex < Geometry.Partitions.size(); ++PartitionIndex)
            if(Geometry.Partitions[PartitionIndex].Kind
                   == PreparedPcRelativePartitionKind::Code
               && Geometry.Partitions[PartitionIndex].Begin
                      < Geometry.Partitions[PartitionIndex].End)
                PlannedCodePartitionsByBegin[
                    Geometry.Partitions[PartitionIndex].Begin]
                    .push_back({GeometryIndex, PartitionIndex});
    }
    ddisasm::exact_target::StableId NextSharedFunctionId = 1;
    for(const ddisasm::exact_target::PlannedFunctionEntry &Function :
        PlannedAnalyzerFunctions)
    {
        NextSharedFunctionId = std::max(
            NextSharedFunctionId,
            std::max(Function.PlanId, Function.ExistingSymbolId) + 1);
    }
    for(const auto &[SymbolId, Symbol] : PlannedAnalyzerFunctionSymbols)
    {
        (void)Symbol;
        NextSharedFunctionId = std::max(
            NextSharedFunctionId, SymbolId + 1);
    }
    std::map<size_t, ddisasm::exact_target::StableId>
        SharedFunctionSymbolByPreparedIndex;
    std::map<size_t, PcAtomic::StableId>
        FunctionCandidateByPreparedSymbolIndex;
    size_t PlannedMissingFunctions = 0;
    size_t RejectedMissingFunctions = 0;
    for(const auto &[Entry, CandidateIndex] :
        MissingFunctionOwnerCandidates)
    {
        if(CandidateIndex >= PcRelativePlans.size())
        {
            ++RejectedMissingFunctions;
            AddPreflightFailure(
                0, 0, 0, 0, Entry, Entry,
                "pcrel_planned_function_candidate_missing");
            continue;
        }
        const PcRelativeCandidatePlan &EvidenceCandidate =
            PcRelativePlans[CandidateIndex];
        const auto AnalyzerBlockSize = AnalyzerSelfBlockSizes.find(Entry);
        const auto AnalyzerInstructionSize =
            AnalyzerSelfInstructionSizes.find(Entry);
        const bool AnalyzerFunctionEvidence =
            AnalyzerFunctionEntries.count(Entry) != 0
            && AnalyzerBlockSize != AnalyzerSelfBlockSizes.end()
            && AnalyzerInstructionSize
                   != AnalyzerSelfInstructionSizes.end()
            && AnalyzerInstructionSize->second != 0
            && AnalyzerInstructionSize->second
                   <= AnalyzerBlockSize->second;
        if(!AnalyzerFunctionEvidence)
        {
            ++RejectedMissingFunctions;
            AddPreflightFailure(
                EvidenceCandidate.Instruction,
                EvidenceCandidate.InstructionSize,
                EvidenceCandidate.Operand, EvidenceCandidate.Width,
                EvidenceCandidate.Target, Entry,
                "pcrel_planned_function_self_owner_evidence_missing");
            continue;
        }
        const uint64_t EntryBlockSize = AnalyzerBlockSize->second;
        const uint64_t EntryInstructionSize = AnalyzerInstructionSize->second;

        gtirb::CodeBlock *ExistingEntryBlock = nullptr;
        size_t ExistingPositiveBlocks = 0;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Entry)))
            if(Block.getSize() != 0
               && PcAtomicRemovedBlockUuids.count(Block.getUUID()) == 0)
            {
                ++ExistingPositiveBlocks;
                ExistingEntryBlock = &Block;
            }
        const std::optional<PcAtomic::StableId> FinalEntryBlockId =
            ResolvePcAtomicFinalCodeSpan(
                ExistingEntryBlock ? ExistingEntryBlock->getByteInterval()
                                   : FindExecutableInterval(
                                         Entry, EntryInstructionSize),
                Entry, EntryInstructionSize, EvidenceCandidate,
                "pcrel_planned_function_entry_final_block_missing");
        std::optional<std::pair<size_t, size_t>> FinalEntryPartition;
        if(FinalEntryBlockId && *FinalEntryBlockId != 0)
        {
            auto Concrete = PcAtomicGeometryByResultId.find(
                *FinalEntryBlockId);
            if(Concrete != PcAtomicGeometryByResultId.end())
                FinalEntryPartition = Concrete->second;
        }
        const bool EntryInAffectedDomain = FinalEntryBlockId.has_value();
        const bool UsePlannedEntry = FinalEntryPartition.has_value();
        const bool EntryCoversInstruction = UsePlannedEntry
            ? (PreparedPcRelativeGeometryPlans[
                   FinalEntryPartition->first]
                   .Partitions[FinalEntryPartition->second].End
               - Entry >= EntryInstructionSize)
            : ExistingEntryBlock
                && ExistingEntryBlock->getSize()
                       >= EntryInstructionSize;
        if((EntryInAffectedDomain && !UsePlannedEntry)
           || (!EntryInAffectedDomain && ExistingPositiveBlocks != 1)
           || !EntryCoversInstruction)
        {
            ++RejectedMissingFunctions;
            AddPreflightFailure(
                EvidenceCandidate.Instruction,
                EvidenceCandidate.InstructionSize,
                EvidenceCandidate.Operand, EvidenceCandidate.Width,
                EvidenceCandidate.Target, Entry,
                "pcrel_planned_function_entry_block_not_unique");
            continue;
        }

        std::ostringstream NameBuilder;
        NameBuilder << "FUN_" << std::hex << Entry;
        const std::string Name = NameBuilder.str();
        std::vector<gtirb::Symbol *> ExactNames;
        bool ConflictingName = false;
        for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
        {
            const std::optional<uint64_t> Address =
                effectiveSymbolAddress(Module, Symbol);
            if(Address && *Address == Entry)
                ExactNames.push_back(&Symbol);
            else
                ConflictingName = true;
        }
        if(ConflictingName || ExactNames.size() > 1)
        {
            ++RejectedMissingFunctions;
            AddPreflightFailure(
                EvidenceCandidate.Instruction,
                EvidenceCandidate.InstructionSize,
                EvidenceCandidate.Operand, EvidenceCandidate.Width,
                EvidenceCandidate.Target, Entry,
                "pcrel_planned_function_name_conflict");
            continue;
        }
        gtirb::Symbol *ExistingName =
            ExactNames.empty() ? nullptr : ExactNames.front();
        const auto Key = std::make_tuple(Entry, Entry, Name);
        size_t PreparedSymbolIndex = 0;
        if(auto Existing = PreparedPcRelativeSymbolIndex.find(Key);
           Existing != PreparedPcRelativeSymbolIndex.end())
            PreparedSymbolIndex = Existing->second;
        else
        {
            PreparedSymbolIndex = PreparedPcRelativeSymbols.size();
            size_t GeometryIndex = std::numeric_limits<size_t>::max();
            size_t GeometryPartitionIndex =
                std::numeric_limits<size_t>::max();
            if(UsePlannedEntry)
            {
                GeometryIndex = FinalEntryPartition->first;
                GeometryPartitionIndex = FinalEntryPartition->second;
            }
            PreparedPcRelativeSymbols.push_back(
                {ExistingName, UsePlannedEntry ? nullptr : ExistingEntryBlock,
                 Entry, Entry, GeometryIndex, GeometryPartitionIndex, Name,
                 UsePlannedEntry, nullptr});
            PreparedPcRelativeSymbolIndex.emplace(Key, PreparedSymbolIndex);
        }

        const auto SharedSymbolId = NextSharedFunctionId++;
        const auto FunctionPlanId = NextSharedFunctionId++;
        SharedFunctionSymbolByPreparedIndex.emplace(
            PreparedSymbolIndex, SharedSymbolId);
        FunctionCandidateByPreparedSymbolIndex.emplace(
            PreparedSymbolIndex,
            PcAtomicCandidateIds[&EvidenceCandidate]);
        PlannedAnalyzerFunctions.push_back(
            {FunctionPlanId, Entry, 0, FunctionPlanId, SharedSymbolId,
             ExistingName == nullptr, Entry, EntryBlockSize,
             EntryInstructionSize});
        if(ExistingName)
            PlannedAnalyzerFunctionSymbols.emplace(
                SharedSymbolId, ExistingName);
        ++PlannedMissingFunctions;
    }
    PlannedAnalyzerFunctionByEntry.clear();
    for(const ddisasm::exact_target::PlannedFunctionEntry &Function :
        PlannedAnalyzerFunctions)
        PlannedAnalyzerFunctionByEntry.emplace(Function.Entry, &Function);
    if(PlannedMissingFunctions + RejectedMissingFunctions
              != MissingFunctionOwnerCandidates.size()
       || SharedFunctionSymbolByPreparedIndex.size()
              != PlannedMissingFunctions)
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "pcrel_planned_function_count_mismatch");

    std::vector<PcAtomic::StableId> PcAtomicSymbolIds(
        PreparedPcRelativeSymbols.size(), 0);
    std::vector<PcAtomic::StableId> PcAtomicSymbolBlockIds(
        PreparedPcRelativeSymbols.size(), 0);
    std::vector<PcAtomic::StableId> FirstCandidateBySymbolIndex(
        PreparedPcRelativeSymbols.size(), 0);
    for(const PreparedPcRelativeExpression &Expression :
        PreparedPcRelativeExpressions)
    {
        if(Expression.SymbolIndex >= FirstCandidateBySymbolIndex.size())
            continue;
        PcAtomic::StableId &CandidateId =
            FirstCandidateBySymbolIndex[Expression.SymbolIndex];
        if(CandidateId == 0)
            CandidateId = PcAtomicCandidateIds[Expression.Candidate];
    }
    for(const auto &[SymbolIndex, CandidateId] :
        FunctionCandidateByPreparedSymbolIndex)
        if(SymbolIndex < FirstCandidateBySymbolIndex.size())
            FirstCandidateBySymbolIndex[SymbolIndex] = CandidateId;
    for(size_t Index = 0; Index < PreparedPcRelativeSymbols.size(); ++Index)
    {
        const PreparedPcRelativeSymbol &Symbol =
            PreparedPcRelativeSymbols[Index];
        const PcAtomic::StableId CandidateId =
            FirstCandidateBySymbolIndex[Index];
        PcAtomic::StableId BlockId = 0;
        if(Symbol.RebindToGeometry)
        {
            if(Symbol.GeometryIndex < PreparedPcRelativeGeometryPlans.size())
            {
                const PreparedPcRelativeGeometry &Geometry =
                    PreparedPcRelativeGeometryPlans[Symbol.GeometryIndex];
                if(Symbol.GeometryPartitionIndex
                   < Geometry.AtomicPartitionIds.size())
                    BlockId = Geometry.AtomicPartitionIds[
                        Symbol.GeometryPartitionIndex];
            }
        }
        if(BlockId == 0 && Symbol.ExistingBlock)
            BlockId = EnsurePcAtomicBlock(Symbol.ExistingBlock);
        const PcAtomic::StableId SymbolId = NextPcAtomicId++;
        PcAtomicSymbolIds[Index] = SymbolId;
        PcAtomicSymbolBlockIds[Index] = BlockId;
        const bool ImageBaseProxy =
            Symbol.Existing == PreferredImageBaseSymbol
            && Symbol.NamedAddress == PreferredImageBase
            && Symbol.Target < FirstMappedAddress;
        const bool ExistingExact = Symbol.Existing
            && !Symbol.Existing->getAtEnd()
            && Symbol.NamedAddress == Symbol.Target;
        PcRelativeMutationPlan.Symbols.push_back(
            {CandidateId, SymbolId, NextPcAtomicId++,
             ImageBaseProxy ? PcAtomic::SymbolAction::ImageBaseProxy
             : !Symbol.Existing ? PcAtomic::SymbolAction::CreateExact
             : ExistingExact && !Symbol.RebindToGeometry
                 ? PcAtomic::SymbolAction::ReuseExact
                 : PcAtomic::SymbolAction::RebindExisting,
             BlockId, Symbol.NamedAddress, false,
             Symbol.Existing != nullptr,
             ExistingExact, true, true});
    }
    std::map<PcAtomic::StableId, size_t> PcAtomicPreparedSymbolById;
    for(size_t Index = 0; Index < PcAtomicSymbolIds.size(); ++Index)
        PcAtomicPreparedSymbolById.emplace(PcAtomicSymbolIds[Index], Index);
    std::map<PcAtomic::StableId,
             std::pair<size_t, size_t>> PcAtomicAtEndBindingById;
    for(size_t GeometryIndex = 0;
        GeometryIndex < PreparedPcRelativeGeometryPlans.size();
        ++GeometryIndex)
    {
        PreparedPcRelativeGeometry &Geometry =
            PreparedPcRelativeGeometryPlans[GeometryIndex];
        const GeometryPlan &SourceGeometry = *Geometry.Source;
        const PcRelativeCandidatePlan *Candidate =
            SourceGeometry.CandidateIndex < PcRelativePlans.size()
                && PcRelativePlans[SourceGeometry.CandidateIndex].Operand
                       == SourceGeometry.Operand
            ? &PcRelativePlans[SourceGeometry.CandidateIndex] : nullptr;
        const PcAtomic::StableId CandidateId =
            Candidate ? PcAtomicCandidateIds[Candidate] : 0;
        for(size_t BindingIndex = 0;
            BindingIndex < Geometry.Bindings.size(); ++BindingIndex)
        {
            const PreparedPcRelativeGeometryBinding &Binding =
                Geometry.Bindings[BindingIndex];
            if(!Binding.AtEnd || Binding.Integral)
                continue;
            if(Binding.PartitionIndex
               >= Geometry.AtomicPartitionIds.size())
            {
                AddPreflightFailure(
                    SourceGeometry.Instruction,
                    SourceGeometry.InstructionSize,
                    SourceGeometry.Operand, SourceGeometry.Width,
                    SourceGeometry.Target, SourceGeometry.Owner,
                    "atomic_geometry_at_end_partition_index_invalid");
                continue;
            }
            gtirb::Node *OldReferent = nullptr;
            if(auto *Code =
                   Binding.Symbol->getReferent<gtirb::CodeBlock>())
                OldReferent = Code;
            else if(auto *Data =
                        Binding.Symbol->getReferent<gtirb::DataBlock>())
                OldReferent = Data;
            const PcAtomic::StableId SymbolId = NextPcAtomicId++;
            const PcAtomic::StableId OldBlockId = OldReferent
                ? EnsurePcAtomicBlock(OldReferent) : 0;
            const PcAtomic::StableId ReplacementBlockId =
                Geometry.AtomicPartitionIds[Binding.PartitionIndex];
            PcRelativeMutationPlan.AtEndSymbols.push_back(
                {CandidateId, SymbolId, OldBlockId,
                 Binding.EffectiveAddress, OldReferent != nullptr, true,
                 OldReferent != nullptr});
            PcRelativeMutationPlan.AtEndReplacements.push_back(
                {CandidateId, SymbolId, OldBlockId, ReplacementBlockId,
                 Binding.EffectiveAddress, true, true, true});
            PcAtomicAtEndBindingById.emplace(
                SymbolId,
                std::make_pair(GeometryIndex, BindingIndex));
        }
    }
    PcRelativeMutationPlan.ExpectedAtEndCount =
        PcRelativeMutationPlan.AtEndSymbols.size();
    std::map<PcAtomic::StableId, PcAtomic::OwnerHandoffRecipe>
        PcAtomicOwnerHandoffsByBlock;
    std::set<PcAtomic::StableId> SourceOwnerlessBlockIds;
    std::set<PcAtomic::StableId> TargetOwnerlessBlockIds;
    std::map<PcAtomic::StableId, size_t>
        PcAtomicPreparedExpressionByCandidateId;
    for(const PreparedPcRelativeExpression &Prepared :
        PreparedPcRelativeExpressions)
    {
        const PcRelativeCandidatePlan &Candidate = *Prepared.Candidate;
        const PcAtomic::StableId CandidateId =
            PcAtomicCandidateIds[&Candidate];
        PcAtomicPreparedExpressionByCandidateId.emplace(
            CandidateId,
            static_cast<size_t>(
                &Prepared - PreparedPcRelativeExpressions.data()));
        gtirb::CodeBlock *SourceBlock = nullptr;
        bool AmbiguousSourceBlock = false;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Candidate.Instruction)))
            if(Block.getAddress() && Block.getSize() != 0
               && static_cast<uint64_t>(*Block.getAddress())
                        <= Candidate.Instruction
               && Candidate.Instruction + Candidate.InstructionSize
                      <= static_cast<uint64_t>(*Block.getAddress())
                            + Block.getSize())
            {
                if(SourceBlock && SourceBlock != &Block)
                    AmbiguousSourceBlock = true;
                else if(!SourceBlock)
                    SourceBlock = &Block;
            }
        PcAtomic::StableId SourceBlockId = 0;
        const std::optional<PcAtomic::StableId> FinalSourceBlock =
            ResolvePcAtomicFinalCodeSpan(
                Prepared.Interval, Candidate.Instruction,
                Candidate.InstructionSize, Candidate,
                "pcrel_source_final_partition_not_unique");
        if(FinalSourceBlock)
            SourceBlockId = *FinalSourceBlock;
        else if(SourceBlock && !AmbiguousSourceBlock
                && PcAtomicRemovedBlockUuids.count(
                       SourceBlock->getUUID()) == 0)
            SourceBlockId = EnsurePcAtomicBlock(SourceBlock);
        PcAtomic::StableId TargetBlockId =
            PcAtomicSymbolBlockIds[Prepared.SymbolIndex];
        if(Candidate.RequireExactCodeAnchor)
        {
            const std::optional<uint64_t> TargetSize =
                ResolveCodeTargetInstructionSize(Candidate.Target);
            gtirb::ByteInterval *TargetInterval = TargetSize
                ? FindExecutableInterval(Candidate.Target, *TargetSize)
                : nullptr;
            const std::optional<PcAtomic::StableId> FinalTargetBlock =
                TargetSize
                ? ResolvePcAtomicFinalCodeSpan(
                      TargetInterval, Candidate.Target, *TargetSize,
                      Candidate,
                      "pcrel_target_final_partition_not_unique")
                : std::nullopt;
            if(FinalTargetBlock)
                TargetBlockId = *FinalTargetBlock;
            else if(auto Geometry = PcAtomicGeometryBlockIds.find(
                        Candidate.Target);
                    Geometry != PcAtomicGeometryBlockIds.end())
                TargetBlockId = Geometry->second;
        }
        const auto Kind = Candidate.Kind == "jcc8"
            ? PcAtomic::OperandKind::Jcc8
            : Candidate.Kind == "jcc32"
                ? PcAtomic::OperandKind::Jcc32
                : Candidate.Kind == "call"
                    ? PcAtomic::OperandKind::CallRel32
                    : Candidate.Kind == "jump"
                        ? PcAtomic::OperandKind::JumpRel32
                        : PcAtomic::OperandKind::RipRelativeData;
        const bool SourceOwnerValidated = Candidate.SourceOwnerlessComponent
            || (Candidate.SourceOwner
                && (InferredFunctionEntries.count(*Candidate.SourceOwner) != 0
                    || PlannedAnalyzerFunctionByEntry.count(
                           *Candidate.SourceOwner) != 0));
        const bool TargetOwnerValidated =
            !Candidate.RequireExactCodeAnchor
            || Candidate.OwnerlessComponent
            || (Candidate.TargetOwner
                && (InferredFunctionEntries.count(*Candidate.TargetOwner) != 0
                    || PlannedAnalyzerFunctionByEntry.count(
                           *Candidate.TargetOwner) != 0));
        if(!SourceOwnerValidated || !TargetOwnerValidated)
            AddPreflightFailure(
                Candidate.Instruction, Candidate.InstructionSize,
                Candidate.Operand, Candidate.Width, Candidate.Target,
                !SourceOwnerValidated ? Candidate.SourceOwner
                                      : Candidate.TargetOwner,
                !SourceOwnerValidated
                    ? "pcrel_source_owner_function_missing"
                    : "pcrel_target_owner_function_missing");
        PcRelativeMutationPlan.Candidates.push_back(
            {CandidateId, Kind,
             EnsurePcAtomicInterval(Prepared.Interval), SourceBlockId,
             Candidate.Instruction
                 - static_cast<uint64_t>(*Prepared.Interval->getAddress()),
             Candidate.Instruction, Candidate.InstructionSize,
              Prepared.Offset, Candidate.Width, Candidate.Target,
              TargetBlockId, PcAtomicSymbolIds[Prepared.SymbolIndex],
              Candidate.RequireExactCodeAnchor,
              Candidate.RequireExactDataAnchor, true, true, true,
              SourceOwnerValidated, TargetOwnerValidated});
        const auto AtomicExpressionAction =
            Prepared.Action == ddisasm::pcrel::ExpressionAction::Keep
            ? PcAtomic::ExpressionAction::Keep
            : Prepared.Action == ddisasm::pcrel::ExpressionAction::Replace
                ? PcAtomic::ExpressionAction::Replace
                : PcAtomic::ExpressionAction::Create;
        PcRelativeMutationPlan.Expressions.push_back(
            {CandidateId, AtomicExpressionAction,
             EnsurePcAtomicInterval(Prepared.Interval), Prepared.Offset,
             Candidate.Width, PcAtomic::PcRelativeAttribute,
             PcAtomicSymbolIds[Prepared.SymbolIndex], Prepared.Addend,
             Candidate.Target, Prepared.ExistingCount,
             Prepared.Action == ddisasm::pcrel::ExpressionAction::Keep,
             true, false, false});
        PcRelativeMutationPlan.ExpressionSizes.push_back(
            {CandidateId, EnsurePcAtomicInterval(Prepared.Interval),
             Prepared.Offset, Candidate.Width});
        if(Prepared.Conditional)
            PcRelativeMutationPlan.JccMarkers.push_back(
                {CandidateId, EnsurePcAtomicInterval(Prepared.Interval),
                 Prepared.InstructionOffset, Candidate.InstructionSize,
                 Prepared.Offset, Candidate.Width,
                 PcAtomicSymbolIds[Prepared.SymbolIndex]});
        auto AddFunction = [&](PcAtomic::StableId BlockId,
                               std::optional<uint64_t> Owner,
                               bool Ownerless) {
            if(BlockId == 0)
                return;
            if(!Ownerless && !Owner)
            {
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width, Candidate.Target,
                    Owner, "pcrel_owner_handoff_missing_owner");
                return;
            }
            const PcAtomic::OwnerHandoffRecipe Handoff{
                CandidateId, BlockId, Owner.value_or(0), true, Ownerless};
            auto [It, Inserted] =
                PcAtomicOwnerHandoffsByBlock.emplace(BlockId, Handoff);
            if(!Inserted
               && (It->second.OwnerAddress != Handoff.OwnerAddress
                   || It->second.ProvenOwnerless
                          != Handoff.ProvenOwnerless))
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width, Candidate.Target,
                    Owner, "pcrel_owner_handoff_conflict");
        };
        if(Candidate.SourceOwnerlessComponent)
        {
            if(SourceBlockId == 0)
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width, Candidate.Target,
                    std::nullopt,
                    "pcrel_ownerless_source_block_missing");
            else
                SourceOwnerlessBlockIds.insert(SourceBlockId);
            AddFunction(SourceBlockId, std::nullopt, true);
        }
        else if(PcAtomicGeometryBlockIds.count(Candidate.Instruction) != 0
                || (Candidate.SourceOwner
                    && MissingFunctionOwnerCandidates.count(
                           *Candidate.SourceOwner) != 0))
            AddFunction(SourceBlockId, Candidate.SourceOwner, false);
        if(Candidate.RequireExactCodeAnchor)
        {
            bool NeedsTargetHandoff = false;
            if(auto GeometryIndex = PreparedGeometryIndexByAddress.find(
                   Candidate.Target);
               GeometryIndex != PreparedGeometryIndexByAddress.end())
            {
                const PreparedPcRelativeGeometry &Geometry =
                    PreparedPcRelativeGeometryPlans[GeometryIndex->second];
                auto ExactIndex =
                    Geometry.ExactPartitionByAddress.find(
                        Candidate.Target);
                if(ExactIndex
                   != Geometry.ExactPartitionByAddress.end())
                {
                    if(ExactIndex->second
                       >= Geometry.Partitions.size())
                        AddPreflightFailure(
                            Candidate.Instruction,
                            Candidate.InstructionSize,
                            Candidate.Operand, Candidate.Width,
                            Candidate.Target,
                            Candidate.TargetOwner,
                            "pcrel_target_exact_partition_index_invalid");
                    else
                    {
                        const PreparedPcRelativePartition &Exact =
                            Geometry.Partitions[ExactIndex->second];
                        NeedsTargetHandoff = !Exact.Reuse
                            || !Geometry.Remove.empty()
                            || Geometry.Partitions.size() != 1
                            || Geometry.Source->Repair.has_value();
                    }
                }
            }
            if(Candidate.OwnerlessComponent)
            {
                if(TargetBlockId == 0)
                    AddPreflightFailure(
                        Candidate.Instruction, Candidate.InstructionSize,
                        Candidate.Operand, Candidate.Width,
                        Candidate.Target, std::nullopt,
                        "pcrel_ownerless_target_block_missing");
                else
                    TargetOwnerlessBlockIds.insert(TargetBlockId);
                AddFunction(TargetBlockId, std::nullopt, true);
            }
            else if(NeedsTargetHandoff)
                AddFunction(TargetBlockId, Candidate.TargetOwner,
                            false);
            else if(Candidate.TargetOwner
                    && MissingFunctionOwnerCandidates.count(
                           *Candidate.TargetOwner) != 0)
                AddFunction(TargetBlockId, Candidate.TargetOwner, false);
        }
    }
    for(size_t GeometryIndex = 0;
        GeometryIndex < PreparedPcRelativeGeometryPlans.size();
        ++GeometryIndex)
    {
        const PreparedPcRelativeGeometry &Geometry =
            PreparedPcRelativeGeometryPlans[GeometryIndex];
        const GeometryPlan &SourceGeometry = *Geometry.Source;
        if(SourceGeometry.CandidateIndex >= PcRelativePlans.size()
           || PcRelativePlans[SourceGeometry.CandidateIndex].Operand
                  != SourceGeometry.Operand)
            continue;
        const PcRelativeCandidatePlan &Candidate =
            PcRelativePlans[SourceGeometry.CandidateIndex];
        const PcAtomic::StableId CandidateId =
            PcAtomicCandidateIds[&Candidate];
        if(Geometry.ExactPartitionIndex >= Geometry.Partitions.size())
        {
            AddPreflightFailure(
                Candidate.Instruction, Candidate.InstructionSize,
                Candidate.Operand, Candidate.Width, Candidate.Target,
                Candidate.TargetOwner,
                "pcrel_owner_exact_partition_index_invalid");
            continue;
        }
        const PreparedPcRelativePartition &ExactPartition =
            Geometry.Partitions[Geometry.ExactPartitionIndex];
        const bool GeometryNeedsHandoff = !ExactPartition.Reuse
            || !Geometry.Remove.empty() || Geometry.Partitions.size() != 1
            || Geometry.Source->Repair.has_value();
        const bool GeometryHasNewOwner = std::any_of(
            Geometry.Partitions.begin(), Geometry.Partitions.end(),
            [&](const PreparedPcRelativePartition &Partition) {
                return Partition.Owner
                    && MissingFunctionOwnerCandidates.count(
                           *Partition.Owner) != 0;
            });
        if(!GeometryNeedsHandoff && !GeometryHasNewOwner)
            continue;
        for(size_t PartitionIndex = 0;
            PartitionIndex < Geometry.Partitions.size(); ++PartitionIndex)
        {
            const PreparedPcRelativePartition &Partition =
                Geometry.Partitions[PartitionIndex];
            if(Partition.Kind != PreparedPcRelativePartitionKind::Code
               || !Partition.Owner)
                continue;
            if(InferredFunctionEntries.count(*Partition.Owner) == 0
               && PlannedAnalyzerFunctionByEntry.count(*Partition.Owner) == 0)
            {
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width,
                    Candidate.Target, Partition.Owner,
                    "pcrel_fragment_owner_function_missing");
                continue;
            }
            const PcAtomic::StableId BlockId =
                Geometry.AtomicPartitionIds[PartitionIndex];
            const PcAtomic::OwnerHandoffRecipe Handoff{
                CandidateId, BlockId, *Partition.Owner, true, false};
            auto [It, Inserted] =
                PcAtomicOwnerHandoffsByBlock.emplace(BlockId, Handoff);
            if(!Inserted && It->second.OwnerAddress != *Partition.Owner)
                AddPreflightFailure(
                    Candidate.Instruction, Candidate.InstructionSize,
                    Candidate.Operand, Candidate.Width,
                    Candidate.Target, Partition.Owner,
                    "pcrel_fragment_owner_handoff_conflict");
        }
    }
    for(const auto &[Block, Handoff] : PcAtomicOwnerHandoffsByBlock)
    {
        (void)Block;
        PcRelativeMutationPlan.OwnerHandoffs.push_back(Handoff);
    }
    PcRelativeMutationPlan.AuxData.push_back(
        {NextPcAtomicId++, PcAtomic::AuxDataKind::SymbolicExpressionSizes,
         PublishedExpressionSizes ? PcAtomic::AuxDataAction::Reuse
                                  : PcAtomic::AuxDataAction::Create,
         PublishedExpressionSizes != nullptr, true});
    if(!PcRelativeMutationPlan.JccMarkers.empty())
        PcRelativeMutationPlan.AuxData.push_back(
            {NextPcAtomicId++, PcAtomic::AuxDataKind::MasmPcRelativeBranches,
             PublishedMasmBranches ? PcAtomic::AuxDataAction::Reuse
                                   : PcAtomic::AuxDataAction::Create,
             PublishedMasmBranches != nullptr, true});
    if(!PcRelativeMutationPlan.Geometry.empty())
    {
        const bool HasEncodings = PreparedPcRelativeEncodings != nullptr;
        const bool HasAlignments = PreparedPcRelativeAlignments != nullptr;
        PcRelativeMutationPlan.AuxData.push_back(
            {NextPcAtomicId++, PcAtomic::AuxDataKind::Encodings,
             HasEncodings ? PcAtomic::AuxDataAction::Reuse
                          : PcAtomic::AuxDataAction::Create,
             HasEncodings, true});
        PcRelativeMutationPlan.AuxData.push_back(
            {NextPcAtomicId++, PcAtomic::AuxDataKind::Alignments,
             HasAlignments ? PcAtomic::AuxDataAction::Reuse
                           : PcAtomic::AuxDataAction::Create,
             HasAlignments, true});
    }
    size_t ConcreteGeometryPartitions = 0;
    size_t ConcreteGeometryRemovals = 0;
    size_t ConcreteGeometryBindings = 0;
    size_t ConcreteNonAtEndBindings = 0;
    for(const PreparedPcRelativeGeometry &Geometry :
        PreparedPcRelativeGeometryPlans)
    {
        ConcreteGeometryPartitions += Geometry.Partitions.size();
        ConcreteGeometryRemovals += Geometry.Remove.size();
        ConcreteGeometryBindings += Geometry.Bindings.size();
        ConcreteNonAtEndBindings += static_cast<size_t>(std::count_if(
            Geometry.Bindings.begin(), Geometry.Bindings.end(),
            [](const PreparedPcRelativeGeometryBinding &Binding) {
                return !Binding.AtEnd;
            }));
    }
    size_t PlannedSourceOwnerlessHandoffs = 0;
    for(PcAtomic::StableId BlockId : SourceOwnerlessBlockIds)
    {
        auto Handoff = PcAtomicOwnerHandoffsByBlock.find(BlockId);
        if(Handoff != PcAtomicOwnerHandoffsByBlock.end()
           && Handoff->second.OwnerAddress == 0
           && Handoff->second.ProvenOwnerless)
            ++PlannedSourceOwnerlessHandoffs;
    }
    size_t PlannedTargetOwnerlessHandoffs = 0;
    for(PcAtomic::StableId BlockId : TargetOwnerlessBlockIds)
    {
        auto Handoff = PcAtomicOwnerHandoffsByBlock.find(BlockId);
        if(Handoff != PcAtomicOwnerHandoffsByBlock.end()
           && Handoff->second.OwnerAddress == 0
           && Handoff->second.ProvenOwnerless)
            ++PlannedTargetOwnerlessHandoffs;
    }
    const bool PcRelativeRecipeCountsMatch =
        PcRelativeMutationPlan.Candidates.size()
                == PreparedPcRelativeExpressions.size()
        && PcRelativeMutationPlan.Geometry.size()
                == ConcreteGeometryPartitions
        && PcRelativeMutationPlan.Removals.size()
                == ConcreteGeometryRemovals
        && PcRelativeMutationPlan.Symbols.size()
                == PreparedPcRelativeSymbols.size()
        && PcRelativeMutationPlan.SymbolBindings.size()
                == ConcreteNonAtEndBindings
        && PcRelativeMutationPlan.AtEndSymbols.size()
                == PreparedAtEndSymbols
        && PcRelativeMutationPlan.AtEndReplacements.size()
                == PreparedAtEndSymbols
        && PcRelativeMutationPlan.Expressions.size()
                == PreparedPcRelativeExpressions.size()
        && PcRelativeMutationPlan.ExpressionSizes.size()
                == PreparedPcRelativeExpressions.size()
        && PcRelativeMutationPlan.JccMarkers.size()
                == PlannedConditionalExpressions
        && PcRelativeMutationPlan.OwnerHandoffs.size()
                == PcAtomicOwnerHandoffsByBlock.size()
        && PlannedSourceOwnerlessHandoffs
                == SourceOwnerlessBlockIds.size()
        && PlannedTargetOwnerlessHandoffs
                == TargetOwnerlessBlockIds.size();
    if(!PcRelativeRecipeCountsMatch)
        AddPreflightFailure(
            0, 0, 0, 0, 0, std::nullopt,
            "atomic_concrete_recipe_count_mismatch");
    (void)ConcreteGeometryBindings;
    auto MixPcRelativeFingerprint = [](uint64_t Hash, uint64_t Value) {
        Hash ^= Value + 0x9e3779b97f4a7c15ULL + (Hash << 6) + (Hash >> 2);
        return Hash;
    };
    auto ComputePcRelativeSourceFingerprint = [&]() {
        uint64_t Fingerprint = 1469598103934665603ULL;
        Fingerprint = MixPcRelativeFingerprint(
            Fingerprint, PcRelativePlans.size());
        for(const PcAtomic::IntervalSnapshot &Snapshot :
            PcRelativeMutationPlan.Intervals)
        {
            auto Current = PcAtomicIntervalPointers.find(
                Snapshot.IntervalUuidId);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Snapshot.IntervalUuidId);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint,
                Current == PcAtomicIntervalPointers.end()
                    || !Current->second->getAddress()
                ? 0 : static_cast<uint64_t>(
                          *Current->second->getAddress()));
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint,
                Current == PcAtomicIntervalPointers.end()
                ? 0 : Current->second->getSize());
        }
        for(const PcAtomic::BlockSnapshot &Snapshot :
            PcRelativeMutationPlan.Blocks)
        {
            auto Current = PcAtomicBlockPointers.find(Snapshot.BlockId);
            gtirb::Node *Node = Current == PcAtomicBlockPointers.end()
                ? nullptr : Current->second;
            auto *Code = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(Node);
            auto *Data = gtirb::dyn_cast_or_null<gtirb::DataBlock>(Node);
            const uint64_t Address = Code && Code->getAddress()
                ? static_cast<uint64_t>(*Code->getAddress())
                : Data && Data->getAddress()
                    ? static_cast<uint64_t>(*Data->getAddress()) : 0;
            const uint64_t Size = Code ? Code->getSize()
                                : Data ? Data->getSize() : 0;
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Snapshot.BlockId);
            Fingerprint = MixPcRelativeFingerprint(Fingerprint, Address);
            Fingerprint = MixPcRelativeFingerprint(Fingerprint, Size);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Code ? 1u : Data ? 2u : 0u);
            if(Node && PreparedPcRelativeEncodings)
                if(auto Encoding = PreparedPcRelativeEncodings->find(
                       Node->getUUID());
                   Encoding != PreparedPcRelativeEncodings->end())
                    Fingerprint = MixPcRelativeFingerprint(
                        Fingerprint,
                        std::hash<std::string>{}(Encoding->second));
            if(Node && PreparedPcRelativeAlignments)
                if(auto Alignment = PreparedPcRelativeAlignments->find(
                       Node->getUUID());
                   Alignment != PreparedPcRelativeAlignments->end())
                    Fingerprint = MixPcRelativeFingerprint(
                        Fingerprint, Alignment->second);
        }
        for(const PreparedPcRelativeSymbol &Symbol :
            PreparedPcRelativeSymbols)
        {
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Symbol.Target);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Symbol.NamedAddress);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Symbol.Existing ? 1u : 0u);
            if(Symbol.Existing)
            {
                Fingerprint = MixPcRelativeFingerprint(
                    Fingerprint, Symbol.Existing->getAtEnd());
                Fingerprint = MixPcRelativeFingerprint(
                    Fingerprint,
                    std::hash<std::string>{}(
                        Symbol.Existing->getName()));
                if(Symbol.Existing->getAddress())
                    Fingerprint = MixPcRelativeFingerprint(
                        Fingerprint, static_cast<uint64_t>(
                            *Symbol.Existing->getAddress()));
            }
        }
        for(const PreparedPcRelativeGeometry &Geometry :
            PreparedPcRelativeGeometryPlans)
            for(const PreparedPcRelativeGeometryBinding &Binding :
                Geometry.Bindings)
            {
                Fingerprint = MixPcRelativeFingerprint(
                    Fingerprint, Binding.EffectiveAddress);
                Fingerprint = MixPcRelativeFingerprint(
                    Fingerprint, Binding.Symbol->getAtEnd());
                Fingerprint = MixPcRelativeFingerprint(
                    Fingerprint, std::hash<std::string>{}(
                        Binding.Symbol->getName()));
                if(Binding.Symbol->getAddress())
                    Fingerprint = MixPcRelativeFingerprint(
                        Fingerprint, static_cast<uint64_t>(
                            *Binding.Symbol->getAddress()));
            }
        for(const PreparedPcRelativeExpression &Expression :
            PreparedPcRelativeExpressions)
        {
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Expression.Candidate->Operand);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Expression.Candidate->Target);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, Expression.ExistingCount);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint, static_cast<uint64_t>(Expression.Action));
            for(auto Current :
                Expression.Interval->findSymbolicExpressionsAtOffset(
                    Expression.Offset))
            {
                if(Current.getOffset() != Expression.Offset)
                    continue;
                if(const auto *Value = std::get_if<gtirb::SymAddrConst>(
                       &Current.getSymbolicExpression()))
                {
                    Fingerprint = MixPcRelativeFingerprint(
                        Fingerprint, 1);
                    Fingerprint = MixPcRelativeFingerprint(
                        Fingerprint, static_cast<uint64_t>(Value->Offset));
                    Fingerprint = MixPcRelativeFingerprint(
                        Fingerprint, Value->Attributes.size());
                    if(Value->Sym && Value->Sym->getAddress())
                        Fingerprint = MixPcRelativeFingerprint(
                            Fingerprint, static_cast<uint64_t>(
                                *Value->Sym->getAddress()));
                }
                else
                    Fingerprint = MixPcRelativeFingerprint(
                        Fingerprint, 2);
            }
            const gtirb::Offset Key(
                Expression.Interval->getUUID(), Expression.Offset);
            Fingerprint = MixPcRelativeFingerprint(
                Fingerprint,
                PublishedExpressionSizes
                    && PublishedExpressionSizes->count(Key) != 0
                ? PublishedExpressionSizes->at(Key) : 0);
            if(Expression.Conditional)
            {
                const gtirb::Offset MarkerKey(
                    Expression.Interval->getUUID(),
                    Expression.InstructionOffset);
                Fingerprint = MixPcRelativeFingerprint(
                    Fingerprint,
                    PublishedMasmBranches
                        && PublishedMasmBranches->count(MarkerKey) != 0
                    ? PublishedMasmBranches->at(MarkerKey) : 0);
            }
        }
        Fingerprint = MixPcRelativeFingerprint(
            Fingerprint, PublishedExpressionSizes ? 1u : 0u);
        Fingerprint = MixPcRelativeFingerprint(
            Fingerprint, PublishedMasmBranches ? 1u : 0u);
        return Fingerprint;
    };
    const uint64_t PcRelativeSourceFingerprint =
        ComputePcRelativeSourceFingerprint();
    PcRelativeMutationPlan.SourceFingerprint = PcRelativeSourceFingerprint;
    struct PcRelativePreparedState
    {
        uint64_t Fingerprint;
        uint64_t PublishedRecipes{0};
        bool ConcretePublished{false};
    } PcRelativeState{PcRelativeMutationPlan.SourceFingerprint};
    uint64_t PcRelativePrepareFaultIndex = 0;
    if(const char *Fault = std::getenv(
           "DDISASM_PCREL_PREPARE_FAULT_INDEX"))
    {
        char *End = nullptr;
        PcRelativePrepareFaultIndex = std::strtoull(Fault, &End, 0);
        if(End == Fault || (End && *End != '\0'))
            PcRelativePrepareFaultIndex = 0;
        if(PcRelativePrepareFaultIndex
           == std::numeric_limits<uint64_t>::max())
        {
            const PcAtomic::PlanCounts Counts =
                PcAtomic::countPlan(PcRelativeMutationPlan);
            PcRelativePrepareFaultIndex = Counts.AuxDataOps
                + Counts.RemovalOps + Counts.GeometryOps
                + Counts.SymbolOps + Counts.SymbolBindingOps
                + Counts.OwnerHandoffOps + Counts.AtEndOps
                + Counts.ExpressionOps + Counts.SizeOps
                + Counts.MarkerOps;
        }
    }
    std::optional<std::string> PcRelativeFaultSnapshotBefore;
    if(PcRelativePrepareFaultIndex != 0)
    {
        std::ostringstream Snapshot(std::ios::binary);
        Module.getIR()->save(Snapshot);
        PcRelativeFaultSnapshotBefore = Snapshot.str();
    }
    const auto PcRelativePreparation =
        PcAtomic::prepareMutationPlan(
            PcRelativeState, PcRelativeMutationPlan,
            [](const PcRelativePreparedState &State) {
                return State.Fingerprint;
            },
            [&](const PcRelativePreparedState &, const auto &Recipe,
                uint64_t RecipeIndex, PcAtomic::Failure &Failure) {
                using RecipeType = std::decay_t<decltype(Recipe)>;
                bool Valid = false;
                if constexpr(std::is_same_v<
                                 RecipeType,
                                 PcAtomic::AuxDataRequirement>)
                {
                    bool Exists = false;
                    switch(Recipe.Kind)
                    {
                    case PcAtomic::AuxDataKind::SymbolicExpressionSizes:
                        Exists = PublishedExpressionSizes != nullptr;
                        break;
                    case PcAtomic::AuxDataKind::MasmPcRelativeBranches:
                        Exists = PublishedMasmBranches != nullptr;
                        break;
                    case PcAtomic::AuxDataKind::Encodings:
                        Exists = PreparedPcRelativeEncodings != nullptr;
                        break;
                    case PcAtomic::AuxDataKind::Alignments:
                        Exists = PreparedPcRelativeAlignments != nullptr;
                        break;
                    }
                    Valid = Recipe.Action == PcAtomic::AuxDataAction::Create
                        || (Recipe.Action == PcAtomic::AuxDataAction::Reuse
                            && Exists);
                }
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::BlockRemovalRecipe>)
                {
                    auto Concrete = PcAtomicRemovalByBlockId.find(
                        Recipe.BlockId);
                    Valid = Concrete != PcAtomicRemovalByBlockId.end()
                        && Concrete->second.second != nullptr;
                }
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::GeometryPartitionRecipe>)
                {
                    auto Concrete = PcAtomicGeometryByResultId.find(
                        Recipe.ResultBlockId);
                    if(Concrete != PcAtomicGeometryByResultId.end())
                    {
                        const auto &[GeometryIndex, PartitionIndex] =
                            Concrete->second;
                        const PreparedPcRelativePartition &Partition =
                            PreparedPcRelativeGeometryPlans[GeometryIndex]
                                .Partitions[PartitionIndex];
                        Valid = Partition.Begin == Recipe.Address
                            && Partition.End - Partition.Begin == Recipe.Size;
                    }
                }
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::ExactSymbolRecipe>)
                    Valid = PcAtomicPreparedSymbolById.count(
                        Recipe.SymbolId) != 0;
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::SymbolBindingRecipe>)
                    Valid = PcAtomicSymbolBindingById.count(
                        Recipe.SymbolId) != 0;
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::OwnerHandoffRecipe>)
                {
                    const auto Concrete = PcAtomicOwnerHandoffsByBlock.find(
                        Recipe.BlockId);
                    Valid = Concrete != PcAtomicOwnerHandoffsByBlock.end()
                        && Concrete->second.OwnerAddress
                               == Recipe.OwnerAddress
                        && Concrete->second.ProvenOwnerless
                               == Recipe.ProvenOwnerless;
                }
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::AtEndReplacementRecipe>)
                    Valid = PcAtomicAtEndBindingById.count(
                        Recipe.SymbolId) != 0;
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::ExpressionRecipe>)
                    Valid = PcAtomicPreparedExpressionByCandidateId.count(
                        Recipe.CandidateId) != 0;
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::ExpressionSizeRecipe>)
                    Valid = PcAtomicPreparedExpressionByCandidateId.count(
                        Recipe.CandidateId) != 0;
                else if constexpr(std::is_same_v<
                                      RecipeType,
                                      PcAtomic::JccMarkerRecipe>)
                {
                    auto Concrete =
                        PcAtomicPreparedExpressionByCandidateId.find(
                            Recipe.CandidateId);
                    Valid = Concrete
                            != PcAtomicPreparedExpressionByCandidateId.end()
                        && PreparedPcRelativeExpressions[Concrete->second]
                               .Conditional;
                }
                if(Valid && PcRelativePrepareFaultIndex != 0
                   && RecipeIndex == PcRelativePrepareFaultIndex)
                    Valid = false;
                if(!Valid)
                {
                    Failure.Stage = PcAtomic::FailureStage::Preparation;
                    Failure.Class =
                        PcAtomic::FailureClass::PreparationFailure;
                    Failure.Detail = RecipeIndex;
                }
                return Valid;
            });
    for(const PcAtomic::Failure &Failure : PcRelativePreparation.Failures)
    {
        const PcRelativeCandidatePlan *Evidence = nullptr;
        if(auto Candidate = PcAtomicCandidateById.find(
               Failure.CandidateId);
           Candidate != PcAtomicCandidateById.end())
            Evidence = Candidate->second;
        auto FindGeometryEvidence = [&](PcAtomic::StableId Id) {
            auto Concrete = PcAtomicGeometryByResultId.find(Id);
            if(Concrete == PcAtomicGeometryByResultId.end())
                return;
            const GeometryPlan &Geometry =
                *PreparedPcRelativeGeometryPlans[
                    Concrete->second.first].Source;
            if(Geometry.CandidateIndex < PcRelativePlans.size())
                Evidence = &PcRelativePlans[Geometry.CandidateIndex];
        };
        if(!Evidence)
            FindGeometryEvidence(Failure.ItemId);
        if(!Evidence)
            FindGeometryEvidence(Failure.OtherId);
        AddPreflightFailure(
            Evidence ? Evidence->Instruction : Failure.Source,
            Evidence ? Evidence->InstructionSize : 0,
            Evidence ? Evidence->Operand : Failure.Offset,
            Evidence ? Evidence->Width : Failure.Width,
            Evidence ? Evidence->Target : Failure.Target,
            Evidence ? Evidence->SourceOwner
                     : std::optional<uint64_t>{},
            "atomic_plan_failure:" +
                std::to_string(
                    static_cast<unsigned>(Failure.Class)));
    }
    if(PcRelativeFaultSnapshotBefore)
    {
        std::ostringstream Snapshot(std::ios::binary);
        Module.getIR()->save(Snapshot);
        const bool Unchanged = Snapshot.str() == *PcRelativeFaultSnapshotBefore;
        std::cerr << "INFO: PC-relative injected prepare failure index="
                  << PcRelativePrepareFaultIndex
                  << " serialized_bytes="
                  << PcRelativeFaultSnapshotBefore->size()
                  << " unchanged=" << Unchanged << '\n';
        if(!Unchanged)
            AddPreflightFailure(
                0, 0, 0, 0, 0, std::nullopt,
                "atomic_prepare_fault_changed_module");
    }

    const char *LedgerVariable = std::getenv("DDISASM_PCREL_PREFLIGHT_LEDGER");
    const uint64_t LedgerNonce = static_cast<uint64_t>(
        std::chrono::system_clock::now().time_since_epoch().count());
    std::filesystem::path LedgerPath;
    if(LedgerVariable && *LedgerVariable)
    {
        LedgerPath = std::filesystem::path(LedgerVariable);
        if(std::filesystem::exists(LedgerPath))
            LedgerPath += "." + std::to_string(LedgerNonce);
    }
    else
    {
        const std::filesystem::path RunDirectory =
            std::filesystem::temp_directory_path()
            / ("ddisasm-pcrel-" + std::to_string(LedgerNonce) + "-"
               + std::to_string(reinterpret_cast<uintptr_t>(&Module)));
        std::filesystem::create_directories(RunDirectory);
        LedgerPath = RunDirectory / "pcrel_preflight_failures.tsv";
    }
    if(!LedgerPath.parent_path().empty())
        std::filesystem::create_directories(LedgerPath.parent_path());
    {
        std::ofstream Ledger(LedgerPath, std::ios::binary | std::ios::app);
        if(!Ledger)
            throw std::runtime_error("cannot open PC-relative preflight ledger");
        Ledger << "source\tinstruction_bytes\toperand\twidth\ttarget\towner"
                  "\tblocks\texpressions\tfailure_class\n";
        for(const PreflightFailure &Failure : PreflightFailures)
        {
            Ledger << "0x" << std::hex << Failure.Instruction << '\t'
                   << Failure.Bytes << "\t0x" << Failure.Operand << std::dec
                   << '\t' << Failure.Width << "\t0x" << std::hex
                   << Failure.Target << std::dec << '\t' << Failure.Owner
                   << '\t' << Failure.Blocks << '\t' << Failure.Expressions
                   << '\t' << Failure.FailureClass << '\n';
        }
    }
    std::cerr << "INFO: PC-relative preflight validated "
              << ValidatedPcRelative << " candidates; failures "
               << PreflightFailures.size() << "; ledger "
               << LedgerPath.string() << "; suppressed inline RVA data "
               << SuppressedInlineRvaDataCandidates << " (conditional "
               << SuppressedInlineRvaConditionalCandidates << ", JNE "
               << SuppressedInlineRvaJneCandidates
               << "); suppressed overlapping material code starts "
               << SuppressedFunctionEntryOverlapCandidates
               << " (conditional "
               << SuppressedFunctionEntryOverlapConditionalCandidates
               << ", JNE " << SuppressedFunctionEntryOverlapJneCandidates
               << "); suppressed image-relative data expressions "
               << SuppressedImageRelativeDataCandidates
               << " (conditional "
               << SuppressedImageRelativeDataConditionalCandidates
               << ", JNE " << SuppressedImageRelativeDataJneCandidates
               << ")\n";
    if(!PreflightFailures.empty())
    {
        std::ostringstream Message;
        Message << "PC-relative preflight failures=" << PreflightFailures.size();
        for(const auto &[FailureClass, Count] : PreflightFailureCounts)
            Message << " " << FailureClass << "=" << Count;
        throw std::runtime_error(Message.str());
    }

    size_t PublishedGeometryPlanCount = 0;
    std::vector<std::pair<size_t, size_t>> PcAtomicGeometryLookup(
        NextPcAtomicId,
        {std::numeric_limits<size_t>::max(),
         std::numeric_limits<size_t>::max()});
    for(const auto &[ResultId, Concrete] : PcAtomicGeometryByResultId)
        PcAtomicGeometryLookup[ResultId] = Concrete;
    std::vector<std::pair<size_t, gtirb::Node *>> PcAtomicRemovalLookup(
        NextPcAtomicId,
        {std::numeric_limits<size_t>::max(), nullptr});
    for(const auto &[BlockId, Concrete] : PcAtomicRemovalByBlockId)
        PcAtomicRemovalLookup[BlockId] = Concrete;
    std::vector<size_t> PcAtomicSymbolLookup(
        NextPcAtomicId, std::numeric_limits<size_t>::max());
    for(const auto &[SymbolId, Concrete] : PcAtomicPreparedSymbolById)
        PcAtomicSymbolLookup[SymbolId] = Concrete;
    std::vector<ddisasm::exact_target::StableId>
        SharedFunctionSymbolIds(
            PreparedPcRelativeSymbols.size(), 0);
    for(const auto &[PreparedIndex, SharedSymbolId] :
        SharedFunctionSymbolByPreparedIndex)
        if(PreparedIndex < SharedFunctionSymbolIds.size())
            SharedFunctionSymbolIds[PreparedIndex] = SharedSymbolId;
    std::vector<size_t> PcAtomicExpressionLookup(
        NextPcAtomicId, std::numeric_limits<size_t>::max());
    for(const auto &[CandidateId, Concrete] :
        PcAtomicPreparedExpressionByCandidateId)
        PcAtomicExpressionLookup[CandidateId] = Concrete;
    std::vector<std::pair<size_t, size_t>> PcAtomicAtEndLookup(
        NextPcAtomicId,
        {std::numeric_limits<size_t>::max(),
         std::numeric_limits<size_t>::max()});
    for(const auto &[SymbolId, Concrete] : PcAtomicAtEndBindingById)
        PcAtomicAtEndLookup[SymbolId] = Concrete;
    std::vector<std::pair<size_t, size_t>> PcAtomicSymbolBindingLookup(
        NextPcAtomicId,
        {std::numeric_limits<size_t>::max(),
         std::numeric_limits<size_t>::max()});
    for(const auto &[SymbolId, Concrete] : PcAtomicSymbolBindingById)
        PcAtomicSymbolBindingLookup[SymbolId] = Concrete;
    std::vector<uint64_t> PcAtomicBlockAddresses(NextPcAtomicId, 0);
    for(const PcAtomic::BlockSnapshot &Block : PcRelativeMutationPlan.Blocks)
        PcAtomicBlockAddresses[Block.BlockId] = Block.Address;
    for(const PcAtomic::GeometryPartitionRecipe &Partition :
        PcRelativeMutationPlan.Geometry)
        PcAtomicBlockAddresses[Partition.ResultBlockId] = Partition.Address;
    auto PublishPcRelativeRecipe =
        [&](PcRelativePreparedState &State, const auto &Recipe) {
        using RecipeType = std::decay_t<decltype(Recipe)>;
        if constexpr(std::is_same_v<
                         RecipeType, PcAtomic::AuxDataRequirement>)
        {
            if(Recipe.Kind
                   == PcAtomic::AuxDataKind::SymbolicExpressionSizes
               && !PublishedExpressionSizes)
            {
                Module.addAuxData<gtirb::schema::SymbolicExpressionSizes>(
                    gtirb::schema::SymbolicExpressionSizes::Type{});
                PublishedExpressionSizes = Module.getAuxData<
                    gtirb::schema::SymbolicExpressionSizes>();
            }
            else if(Recipe.Kind
                        == PcAtomic::AuxDataKind::MasmPcRelativeBranches
                    && !PublishedMasmBranches)
            {
                Module.addAuxData<gtirb::schema::MasmPCRelativeBranches>(
                    gtirb::schema::MasmPCRelativeBranches::Type{});
                PublishedMasmBranches = Module.getAuxData<
                    gtirb::schema::MasmPCRelativeBranches>();
            }
            else if(Recipe.Kind == PcAtomic::AuxDataKind::Encodings
                    && !PreparedPcRelativeEncodings)
            {
                Module.addAuxData<gtirb::schema::Encodings>(
                    gtirb::schema::Encodings::Type{});
                PreparedPcRelativeEncodings =
                    Module.getAuxData<gtirb::schema::Encodings>();
            }
            else if(Recipe.Kind == PcAtomic::AuxDataKind::Alignments
                    && !PreparedPcRelativeAlignments)
            {
                Module.addAuxData<gtirb::schema::Alignment>(
                    gtirb::schema::Alignment::Type{});
                PreparedPcRelativeAlignments =
                    Module.getAuxData<gtirb::schema::Alignment>();
            }
        }
        else if constexpr(std::is_same_v<
                              RecipeType,
                              PcAtomic::BlockRemovalRecipe>)
        {
            const auto [GeometryIndex, Node] =
                PcAtomicRemovalLookup[Recipe.BlockId];
            PreparedPcRelativeGeometry &Geometry =
                PreparedPcRelativeGeometryPlans[GeometryIndex];
            if(PreparedPcRelativeEncodings)
                PreparedPcRelativeEncodings->erase(Node->getUUID());
            if(PreparedPcRelativeAlignments)
                PreparedPcRelativeAlignments->erase(Node->getUUID());
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node))
                Geometry.Interval->removeBlock(Code);
            else
                Geometry.Interval->removeBlock(
                    gtirb::dyn_cast<gtirb::DataBlock>(Node));
        }
        else if constexpr(std::is_same_v<
                              RecipeType,
                              PcAtomic::GeometryPartitionRecipe>)
        {
            const auto [GeometryIndex, PartitionIndex] =
                PcAtomicGeometryLookup[Recipe.ResultBlockId];
            PreparedPcRelativeGeometry &Geometry =
                PreparedPcRelativeGeometryPlans[GeometryIndex];
            PreparedPcRelativePartition &Partition =
                Geometry.Partitions[PartitionIndex];
            gtirb::Node *Node = Partition.Reuse;
            if(Node)
            {
                if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node))
                    Code->setSize(Partition.End - Partition.Begin);
                else
                    gtirb::dyn_cast<gtirb::DataBlock>(Node)->setSize(
                        Partition.End - Partition.Begin);
            }
            else if(Partition.Kind
                    == PreparedPcRelativePartitionKind::Code)
                Node = Geometry.Interval->addBlock<gtirb::CodeBlock>(
                    Context,
                    Partition.Begin - static_cast<uint64_t>(
                        *Geometry.Interval->getAddress()),
                    Partition.End - Partition.Begin,
                    Partition.DecodeMode);
            else
                Node = Geometry.Interval->addBlock<gtirb::DataBlock>(
                    Context,
                    Partition.Begin - static_cast<uint64_t>(
                        *Geometry.Interval->getAddress()),
                    Partition.End - Partition.Begin);
            Partition.Published = Node;
            if(!Partition.Reuse)
            {
                if(Partition.Encoding && PreparedPcRelativeEncodings)
                    (*PreparedPcRelativeEncodings)[Node->getUUID()] =
                        *Partition.Encoding;
                if(Partition.Alignment && PreparedPcRelativeAlignments)
                    (*PreparedPcRelativeAlignments)[Node->getUUID()] =
                        *Partition.Alignment;
            }
            ++Geometry.PublishedPartitions;
            if(Geometry.PublishedPartitions == Geometry.Partitions.size())
            {
                std::set<size_t> CountedExactPartitions;
                for(const auto &[RequestAddress, ExactIndex] :
                    Geometry.ExactPartitionByAddress)
                {
                    (void)RequestAddress;
                    if(!CountedExactPartitions.insert(
                           ExactIndex).second)
                        continue;
                    const PreparedPcRelativePartition &ExactPartition =
                        Geometry.Partitions[ExactIndex];
                    for(const PreparedPcRelativePartition &Other :
                        Geometry.Partitions)
                        if(Other.Reuse
                           && Other.Kind
                                  == PreparedPcRelativePartitionKind::Code
                           && Other.Begin < ExactPartition.Begin
                           && Other.End == ExactPartition.Begin)
                            ++SplitConditionalTargetBlocks;
                }
                ++PublishedGeometryPlanCount;
            }
        }
        else if constexpr(std::is_same_v<
                              RecipeType, PcAtomic::ExactSymbolRecipe>)
        {
            const size_t PreparedSymbolIndex =
                PcAtomicSymbolLookup[Recipe.SymbolId];
            PreparedPcRelativeSymbol &Symbol =
                PreparedPcRelativeSymbols[PreparedSymbolIndex];
            Symbol.Published = Symbol.Existing
                ? Symbol.Existing
                : Module.addSymbol(
                      Context, gtirb::Addr(Symbol.NamedAddress), Symbol.Name);
            if(Symbol.RebindToGeometry)
                Symbol.Published->setReferent(
                    gtirb::dyn_cast<gtirb::CodeBlock>(
                        PreparedPcRelativeGeometryPlans[
                            Symbol.GeometryIndex]
                            .Partitions[
                                Symbol.GeometryPartitionIndex]
                            .Published));
            else if(Symbol.ExistingBlock)
            {
                if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(
                       Symbol.ExistingBlock))
                    Symbol.Published->setReferent(Code);
                else
                    Symbol.Published->setReferent(
                        gtirb::dyn_cast<gtirb::DataBlock>(
                            Symbol.ExistingBlock));
            }
            Symbol.Published->setAtEnd(false);
            if(PreparedSymbolIndex < SharedFunctionSymbolIds.size()
               && SharedFunctionSymbolIds[PreparedSymbolIndex] != 0)
                PlannedAnalyzerFunctionSymbols.insert_or_assign(
                    SharedFunctionSymbolIds[PreparedSymbolIndex],
                    Symbol.Published);
        }
        else if constexpr(std::is_same_v<
                              RecipeType,
                              PcAtomic::SymbolBindingRecipe>)
        {
            const auto [GeometryIndex, BindingIndex] =
                PcAtomicSymbolBindingLookup[Recipe.SymbolId];
            PreparedPcRelativeGeometry &Geometry =
                PreparedPcRelativeGeometryPlans[GeometryIndex];
            const PreparedPcRelativeGeometryBinding &Binding =
                Geometry.Bindings[BindingIndex];
            gtirb::Node *Destination = Geometry.Partitions[
                Binding.PartitionIndex].Published;
            if(auto *Code =
                   gtirb::dyn_cast<gtirb::CodeBlock>(Destination))
                Binding.Symbol->setReferent(Code);
            else
                Binding.Symbol->setReferent(
                    gtirb::dyn_cast<gtirb::DataBlock>(Destination));
            Binding.Symbol->setAtEnd(false);
        }
        else if constexpr(std::is_same_v<
                              RecipeType,
                              PcAtomic::OwnerHandoffRecipe>)
        {
            if(!Recipe.ProvenOwnerless)
                AnalyzerOwnedBlocks.emplace_back(
                    gtirb::Addr(PcAtomicBlockAddresses[Recipe.BlockId]),
                    gtirb::Addr(Recipe.OwnerAddress));
            else
                AnalyzerOwnerlessBlocks.emplace_back(
                    PcAtomicBlockAddresses[Recipe.BlockId]);
        }
        else if constexpr(std::is_same_v<
                              RecipeType,
                              PcAtomic::AtEndReplacementRecipe>)
        {
            const auto [GeometryIndex, BindingIndex] =
                PcAtomicAtEndLookup[Recipe.SymbolId];
            PreparedPcRelativeGeometry &Geometry =
                PreparedPcRelativeGeometryPlans[GeometryIndex];
            const PreparedPcRelativeGeometryBinding &Binding =
                Geometry.Bindings[BindingIndex];
            gtirb::Node *Destination = Geometry.Partitions[
                Binding.PartitionIndex].Published;
            if(auto *Code =
                   gtirb::dyn_cast<gtirb::CodeBlock>(Destination))
                Binding.Symbol->setReferent(Code);
            else
                Binding.Symbol->setReferent(
                    gtirb::dyn_cast<gtirb::DataBlock>(Destination));
            Binding.Symbol->setAtEnd(true);
        }
        else if constexpr(std::is_same_v<
                              RecipeType, PcAtomic::ExpressionRecipe>)
        {
            const PreparedPcRelativeExpression &Prepared =
                PreparedPcRelativeExpressions[
                    PcAtomicExpressionLookup[Recipe.CandidateId]];
            if(Prepared.Action
               != ddisasm::pcrel::ExpressionAction::Keep)
            {
                if(Prepared.Action
                   == ddisasm::pcrel::ExpressionAction::Replace)
                    Prepared.Interval->removeSymbolicExpression(
                        Prepared.Offset);
                Prepared.Interval->addSymbolicExpression<
                    gtirb::SymAddrConst>(
                    Prepared.Offset, Prepared.Addend,
                    PreparedPcRelativeSymbols[
                        Prepared.SymbolIndex].Published,
                    gtirb::SymAttributeSet{
                        gtirb::SymAttribute::PCREL});
            }
        }
        else if constexpr(std::is_same_v<
                              RecipeType,
                              PcAtomic::ExpressionSizeRecipe>)
        {
            const PreparedPcRelativeExpression &Prepared =
                PreparedPcRelativeExpressions[
                    PcAtomicExpressionLookup[Recipe.CandidateId]];
            (*PublishedExpressionSizes)[gtirb::Offset(
                Prepared.Interval->getUUID(), Prepared.Offset)] =
                Prepared.Candidate->Width;
        }
        else if constexpr(std::is_same_v<
                              RecipeType, PcAtomic::JccMarkerRecipe>)
        {
            const PreparedPcRelativeExpression &Prepared =
                PreparedPcRelativeExpressions[
                    PcAtomicExpressionLookup[Recipe.CandidateId]];
            (*PublishedMasmBranches)[gtirb::Offset(
                Prepared.Interval->getUUID(),
                Prepared.InstructionOffset)] =
                Prepared.Candidate->Width;
        }
        ++State.PublishedRecipes;
        State.ConcretePublished = true;
    };
    auto executePcRelativePlan =
        [&](const PcAtomic::ImmutableMutationPlan &Plan,
            const PcAtomic::PreparationTicket &Ticket) {
        return PcAtomic::publishMutationPlan(
            PcRelativeState, Plan, Ticket,
            [](const PcRelativePreparedState &State) noexcept {
                return State.Fingerprint;
            },
            PublishPcRelativeRecipe);
    };
    const uint64_t PcRelativePrePublishFingerprint =
        ComputePcRelativeSourceFingerprint();
    if(PcRelativePrePublishFingerprint
       != PcRelativeMutationPlan.SourceFingerprint)
        throw std::runtime_error(
            "PC-relative source snapshot changed before publish");
    PcRelativeState.Fingerprint = PcRelativePrePublishFingerprint;
    const PcAtomic::PublishResult PcRelativeExecution =
        executePcRelativePlan(
            PcRelativeMutationPlan, *PcRelativePreparation.Ticket);
    if(!PcRelativeExecution.Published
       || !PcRelativeState.ConcretePublished
       || PcRelativeExecution.PublishedOps
              != PcRelativePreparation.Ticket->MutationRecipes)
        throw std::runtime_error(
            "prepared PC-relative transaction was not published");
    size_t CommittedGeometryPlans = 0;
    CommittedGeometryPlans = PublishedGeometryPlanCount;
    CorrectExistingPcRelative = PlannedCorrectExpressions;
    ReplacedPcRelative = PlannedReplacedExpressions;
    CreatedPcRelative = PlannedCreatedExpressions;
    ProcessedPcRelative = PreparedPcRelativeExpressions.size();
    MaterializedConditionalExpressions = PlannedConditionalExpressions;
    MaterializedJneExpressions = PlannedJneExpressions;
    MarkedBranches = PlannedConditionalExpressions;
    Recovered = ReplacedPcRelative + CreatedPcRelative;
    const size_t OwnerlessComponents = static_cast<size_t>(std::count_if(
        PcRelativePlans.begin(), PcRelativePlans.end(),
        [](const PcRelativeCandidatePlan &Plan) {
            return Plan.OwnerlessComponent;
        }));
    std::cerr << "INFO: Published prepared PC-relative transaction: "
              << ProcessedPcRelative << " candidates ("
              << MaterializedConditionalExpressions << " conditional, "
              << MaterializedJneExpressions << " JNE), "
              << MarkedBranches << " width markers, "
              << CommittedGeometryPlans << " geometry recipes, "
              << PlannedBlockOwners.size() << " owned blocks, "
              << OwnerlessComponents << " target-ownerless components, "
              << SourceOwnerlessBlockIds.size()
              << " source-ownerless blocks, " << PlannedMissingFunctions
              << " analyzer functions planned; correct="
              << CorrectExistingPcRelative << " replaced="
              << ReplacedPcRelative << " created="
              << CreatedPcRelative << '\n';
}

void recoverAnalyzerX64PcRelativeOperandsForTest(
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program,
    std::vector<std::pair<gtirb::Addr, gtirb::Addr>> &AnalyzerOwnedBlocks)
{
    std::vector<gtirb::Addr> NoOwnerlessBlocks;
    std::vector<ddisasm::exact_target::PlannedFunctionEntry>
        NoPlannedFunctions;
    std::map<ddisasm::exact_target::StableId, gtirb::Symbol *>
        NoPlannedFunctionSymbols;
    recoverAnalyzerX64PcRelativeOperands(
        Context, Module, Program, AnalyzerOwnedBlocks, NoOwnerlessBlocks,
        NoPlannedFunctions, NoPlannedFunctionSymbols);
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

    const uint64_t PreferredImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    size_t NamedImageBaseSymbols = 0;
    size_t MatchingImageBaseSymbols = 0;
    for(gtirb::Symbol &Symbol : Module.findSymbols(
            ddisasm::pcrel::imageBaseSymbolName(true)))
    {
        ++NamedImageBaseSymbols;
        const std::optional<uint64_t> Address =
            effectiveSymbolAddress(Module, Symbol);
        MatchingImageBaseSymbols +=
            Address && *Address == PreferredImageBase;
    }
    const auto ImageBaseStatus =
        ddisasm::pcrel::classifyImageBaseSymbol(
            NamedImageBaseSymbols, MatchingImageBaseSymbols);
    if(ImageBaseStatus != ddisasm::pcrel::ImageBaseSymbolStatus::Valid)
    {
        std::ostringstream Message;
        Message << "IA32 PC-relative preflight invalid "
                << ddisasm::pcrel::imageBaseSymbolName(true)
                << " status=" << static_cast<unsigned>(ImageBaseStatus)
                << " named=" << NamedImageBaseSymbols
                << " matching=" << MatchingImageBaseSymbols;
        throw std::runtime_error(Message.str());
    }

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
                                        souffle::SouffleProgram &Program,
                                        bool RecoverValidatedTables,
                                        bool RecoverScalarCells)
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
    if(!RecoverValidatedTables)
        RawSpans.clear();
    struct ScalarSpan
    {
        uint64_t Begin;
        uint64_t End;
        uint64_t Target;
    };
    std::vector<ScalarSpan> ScalarSpans;
    size_t ScalarCandidates = 0;
    size_t ScalarAccepted = 0;
    size_t RejectedInstructionOperand = 0;
    size_t RejectedNotDword = 0;
    size_t RejectedTargetMismatch = 0;
    size_t RejectedUnmappedTarget = 0;
    size_t RejectedMissingExpression = 0;
    size_t RejectedAddressOverflow = 0;
    struct InstructionOperandSpan
    {
        uint64_t Begin;
        uint64_t End;
    };
    std::vector<InstructionOperandSpan> InstructionOperandSpans;
    if(auto *Relation = Program.getRelation(
           "analyzer_instruction_operand_byte_span"))
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr Begin, End;
            Tuple >> Begin >> End;
            const uint64_t BeginValue = static_cast<uint64_t>(Begin);
            const uint64_t EndValue = static_cast<uint64_t>(End);
            if(BeginValue < EndValue)
                InstructionOperandSpans.push_back(
                    {BeginValue, EndValue});
        }
    std::sort(InstructionOperandSpans.begin(),
              InstructionOperandSpans.end(),
              [](const InstructionOperandSpan &Left,
                 const InstructionOperandSpan &Right) {
                  return std::tie(Left.Begin, Left.End)
                       < std::tie(Right.Begin, Right.End);
              });
    const auto OperandStartsAt = [&](uint64_t Address) {
        const auto It = std::lower_bound(
            InstructionOperandSpans.begin(),
            InstructionOperandSpans.end(), Address,
            [](const InstructionOperandSpan &Span, uint64_t Address) {
                return Span.Begin < Address;
            });
        return It != InstructionOperandSpans.end()
            && It->Begin == Address;
    };
    const uint64_t ImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    const ModuleByteReader Reader(Module);
    struct ScalarInput
    {
        uint64_t EA;
        uint64_t Target;
        uint64_t Size;
    };
    std::vector<ScalarInput> ScalarInputs;
    if(auto *Relation = Program.getRelation("analyzer_image_base_offset"))
        for(auto &Tuple : *Relation)
        {
            gtirb::Addr EAValue, TargetValue;
            uint64_t Size;
            Tuple >> EAValue >> TargetValue >> Size;
            ScalarInputs.push_back(
                {static_cast<uint64_t>(EAValue),
                 static_cast<uint64_t>(TargetValue), Size});
        }
    if(auto *ExpressionSizes =
           Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>())
        for(gtirb::ByteInterval &Interval : Module.byte_intervals())
        {
            if(!Interval.getAddress())
                continue;
            const uint64_t IntervalBase =
                static_cast<uint64_t>(*Interval.getAddress());
            for(const auto Element : Interval.symbolic_expressions())
            {
                const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                    &Element.getSymbolicExpression());
                const gtirb::Offset Key(
                    Interval.getUUID(), Element.getOffset());
                const auto Size = ExpressionSizes->find(Key);
                if(!Value || Value->Scale != 1 || Value->Offset != 0
                   || !Value->Sym1 || !Value->Sym1->getAddress()
                   || !Value->Sym2
                   || Value->Sym2->getName() != "__ImageBase"
                   || Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0
                   || Size == ExpressionSizes->end() || Size->second != 4
                   || IntervalBase
                          > std::numeric_limits<uint64_t>::max()
                                - Element.getOffset())
                    continue;
                ScalarInputs.push_back(
                    {IntervalBase + Element.getOffset(),
                     static_cast<uint64_t>(*Value->Sym1->getAddress()), 4});
            }
        }
    std::sort(ScalarInputs.begin(), ScalarInputs.end(),
              [](const ScalarInput &Left, const ScalarInput &Right) {
                  return std::tie(Left.EA, Left.Target, Left.Size)
                       < std::tie(Right.EA, Right.Target, Right.Size);
              });
    ScalarInputs.erase(
        std::unique(ScalarInputs.begin(), ScalarInputs.end(),
                    [](const ScalarInput &Left, const ScalarInput &Right) {
                        return Left.EA == Right.EA
                            && Left.Target == Right.Target
                            && Left.Size == Right.Size;
                    }),
        ScalarInputs.end());
    if(!RecoverScalarCells)
        ScalarInputs.clear();
    for(const ScalarInput &Input : ScalarInputs)
        {
            ++ScalarCandidates;
            const uint64_t EA = Input.EA;
            const uint64_t Target = Input.Target;
            const uint64_t Size = Input.Size;
            if(Size != 4)
            {
                ++RejectedNotDword;
                continue;
            }
            if(EA > std::numeric_limits<uint64_t>::max() - 4)
            {
                ++RejectedAddressOverflow;
                continue;
            }
            if(OperandStartsAt(EA))
            {
                ++RejectedInstructionOperand;
                continue;
            }
            gtirb::ByteInterval *Interval = nullptr;
            for(gtirb::ByteInterval &Candidate :
                Module.findByteIntervalsOn(gtirb::Addr(EA)))
            {
                auto *Section = Candidate.getSection();
                if(!Candidate.getAddress() || !Section
                   || !Section->isFlagSet(
                          gtirb::SectionFlag::Executable)
                   || EA + 4
                          > static_cast<uint64_t>(*Candidate.getAddress())
                                + Candidate.getSize())
                    continue;
                if(Interval && Interval != &Candidate)
                {
                    Interval = nullptr;
                    break;
                }
                Interval = &Candidate;
            }
            const auto Raw = Reader.read(EA, 4);
            if(!Interval || !Raw || *Raw > UINT32_MAX
               || ImageBase > std::numeric_limits<uint64_t>::max() - *Raw
               || ImageBase + *Raw != Target)
            {
                ++RejectedTargetMismatch;
                continue;
            }
            const uint64_t ExpressionOffset =
                EA - static_cast<uint64_t>(*Interval->getAddress());
            bool HasExactExpression = false;
            for(const auto Element :
                Interval->findSymbolicExpressionsAtOffset(ExpressionOffset))
            {
                if(Element.getOffset() != ExpressionOffset)
                    continue;
                const auto *Value = std::get_if<gtirb::SymAddrAddr>(
                    &Element.getSymbolicExpression());
                HasExactExpression = HasExactExpression
                    || (Value && Value->Scale == 1 && Value->Offset == 0
                        && Value->Sym1 && Value->Sym1->getAddress()
                        && static_cast<uint64_t>(*Value->Sym1->getAddress())
                               == Target
                        && Value->Sym2
                        && Value->Sym2->getName() == "__ImageBase"
                        && Value->Attributes.count(
                               gtirb::SymAttribute::PCREL) == 0);
            }
            if(!HasExactExpression)
            {
                ++RejectedMissingExpression;
                continue;
            }
            bool HasCodeOverlap = false;
            for(uint64_t Address = EA;
                Address < EA + 4 && !HasCodeOverlap; ++Address)
                for(const gtirb::CodeBlock &Block :
                    Module.findCodeBlocksOn(gtirb::Addr(Address)))
                {
                    if(!Block.getAddress() || Block.getSize() == 0)
                        continue;
                    const uint64_t Begin =
                        static_cast<uint64_t>(*Block.getAddress());
                    const uint64_t End = Begin + Block.getSize();
                    if(Begin < EA + 4 && EA < End)
                    {
                        HasCodeOverlap = true;
                        break;
                    }
                }
            size_t TargetIntervals = 0;
            for(const gtirb::ByteInterval &TargetInterval :
                Module.findByteIntervalsOn(gtirb::Addr(Target)))
            {
                (void)TargetInterval;
                ++TargetIntervals;
            }
            size_t TargetPositiveBlocks = 0;
            for(const gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Target)))
                TargetPositiveBlocks += Block.getSize() != 0;
            for(const gtirb::DataBlock &Block :
                Module.findDataBlocksOn(gtirb::Addr(Target)))
                TargetPositiveBlocks += Block.getSize() != 0;
            bool TargetSymbol = false;
            for(const gtirb::Symbol &Symbol :
                Module.findSymbols(gtirb::Addr(Target)))
                TargetSymbol = TargetSymbol
                    || (Symbol.getAddress() && !Symbol.getAtEnd()
                        && static_cast<uint64_t>(*Symbol.getAddress())
                               == Target);
            if(!HasCodeOverlap || TargetIntervals != 1
               || TargetPositiveBlocks != 1 || !TargetSymbol)
            {
                ++RejectedUnmappedTarget;
                continue;
            }
            ScalarSpans.push_back({EA, EA + 4, Target});
            ++ScalarAccepted;
        }
    std::sort(ScalarSpans.begin(), ScalarSpans.end(),
              [](const ScalarSpan &Left, const ScalarSpan &Right) {
                  return std::tie(Left.Begin, Left.End, Left.Target)
                       < std::tie(Right.Begin, Right.End, Right.Target);
              });
    ScalarSpans.erase(
        std::unique(ScalarSpans.begin(), ScalarSpans.end(),
                    [](const ScalarSpan &Left, const ScalarSpan &Right) {
                        return Left.Begin == Right.Begin
                            && Left.End == Right.End
                            && Left.Target == Right.Target;
                    }),
        ScalarSpans.end());
    ScalarAccepted = ScalarSpans.size();
    if(RawSpans.empty() && ScalarSpans.empty())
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
    std::filesystem::path ScalarLedgerPath =
        "accepted_scalar_rva_cells.tsv";
    if(const char *ExactLedger =
           std::getenv("DDISASM_EXACT_TARGET_PREFLIGHT_LEDGER");
       ExactLedger && *ExactLedger)
        ScalarLedgerPath =
            std::filesystem::path(ExactLedger).parent_path()
            / "accepted_scalar_rva_cells.tsv";
    {
        std::ofstream Ledger(
            ScalarLedgerPath, std::ios::binary | std::ios::trunc);
        if(!Ledger)
            throw std::runtime_error(
                "cannot open accepted scalar RVA cell ledger");
        Ledger << "source\tend\ttarget\tsize\n";
        for(const ScalarSpan &Span : ScalarSpans)
            Ledger << "0x" << std::hex << Span.Begin << "\t0x"
                   << Span.End << "\t0x" << Span.Target << std::dec
                   << "\t4\n";
        if(!Ledger)
            throw std::runtime_error(
                "failed writing accepted scalar RVA cell ledger");
    }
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
    std::map<gtirb::UUID, std::vector<gtirb::Symbol *> > SymbolsByReferent;
    for(gtirb::Symbol &Symbol : Module.symbols())
        if(auto *Code = Symbol.getReferent<gtirb::CodeBlock>())
            SymbolsByReferent[Code->getUUID()].push_back(&Symbol);
        else if(auto *Data = Symbol.getReferent<gtirb::DataBlock>())
            SymbolsByReferent[Data->getUUID()].push_back(&Symbol);
    size_t ScalarApplied = 0;
    for(const ScalarSpan &Span : ScalarSpans)
    {
        gtirb::ByteInterval *Interval = nullptr;
        for(gtirb::ByteInterval &Candidate :
            Module.findByteIntervalsOn(gtirb::Addr(Span.Begin)))
        {
            if(!Candidate.getAddress()
               || Span.End
                      > static_cast<uint64_t>(*Candidate.getAddress())
                            + Candidate.getSize())
                continue;
            if(Interval && Interval != &Candidate)
            {
                Interval = nullptr;
                break;
            }
            Interval = &Candidate;
        }
        if(!Interval)
            continue;
        std::set<gtirb::CodeBlock *> CodeBlocks;
        std::set<gtirb::DataBlock *> DataBlocks;
        for(uint64_t Address = Span.Begin; Address < Span.End; ++Address)
        {
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(gtirb::Addr(Address)))
                if(Block.getAddress() && Block.getSize() != 0
                   && static_cast<uint64_t>(*Block.getAddress()) < Span.End
                   && Span.Begin
                          < static_cast<uint64_t>(*Block.getAddress())
                                + Block.getSize())
                    CodeBlocks.insert(&Block);
            for(gtirb::DataBlock &Block :
                Module.findDataBlocksOn(gtirb::Addr(Address)))
                if(Block.getAddress() && Block.getSize() != 0
                   && static_cast<uint64_t>(*Block.getAddress()) < Span.End
                   && Span.Begin
                          < static_cast<uint64_t>(*Block.getAddress())
                                + Block.getSize())
                    DataBlocks.insert(&Block);
        }
        if(CodeBlocks.empty())
        {
            bool AlreadyData = false;
            for(const gtirb::DataBlock *Block : DataBlocks)
                AlreadyData = AlreadyData
                    || (Block->getAddress()
                        && static_cast<uint64_t>(*Block->getAddress())
                               <= Span.Begin
                        && Span.End
                               <= static_cast<uint64_t>(*Block->getAddress())
                                      + Block->getSize());
            ScalarApplied += AlreadyData;
            continue;
        }
        struct ScalarFragment
        {
            gtirb::UUID SourceId;
            uint64_t Begin;
            uint64_t End;
            bool Code;
            gtirb::DecodeMode DecodeMode;
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
        };
        std::vector<ScalarFragment> Fragments;
        struct PendingScalarSymbol
        {
            gtirb::Symbol *Symbol;
            gtirb::UUID SourceId;
            uint64_t Address;
            bool AtEnd;
        };
        std::vector<PendingScalarSymbol> PendingSymbols;
        std::optional<uint64_t> DataAlignment;
        const auto RemoveBlock = [&](auto *Block, bool IsCode) {
            const uint64_t Begin =
                static_cast<uint64_t>(*Block->getAddress());
            const uint64_t End = Begin + Block->getSize();
            std::optional<std::string> Encoding;
            std::optional<uint64_t> Alignment;
            gtirb::DecodeMode DecodeMode = gtirb::DecodeMode::Default;
            if constexpr(std::is_same_v<
                             std::decay_t<decltype(*Block)>,
                             gtirb::DataBlock>)
                if(Encodings)
                    if(auto It = Encodings->find(Block->getUUID());
                       It != Encodings->end())
                        Encoding = It->second;
            if constexpr(std::is_same_v<
                             std::decay_t<decltype(*Block)>,
                             gtirb::CodeBlock>)
                DecodeMode = Block->getDecodeMode();
            if(Alignments)
                if(auto It = Alignments->find(Block->getUUID());
                   It != Alignments->end())
                    Alignment = It->second;
            if(Begin < Span.Begin)
                Fragments.push_back(
                    {Block->getUUID(), Begin, Span.Begin, IsCode, DecodeMode, Encoding,
                     Alignment});
            else if(Begin == Span.Begin && Alignment)
                DataAlignment = Alignment;
            if(Span.End < End)
                Fragments.push_back(
                    {Block->getUUID(), Span.End, End, IsCode, DecodeMode, Encoding,
                     std::nullopt});
            if(auto Symbols = SymbolsByReferent.find(Block->getUUID());
               Symbols != SymbolsByReferent.end())
            {
                for(gtirb::Symbol *Symbol : Symbols->second)
                    if(Symbol->getAddress())
                        PendingSymbols.push_back(
                            {Symbol, Block->getUUID(),
                             static_cast<uint64_t>(*Symbol->getAddress()),
                             Symbol->getAtEnd()});
                SymbolsByReferent.erase(Symbols);
            }
            if(Encodings)
                Encodings->erase(Block->getUUID());
            if(Alignments)
                Alignments->erase(Block->getUUID());
            Interval->removeBlock(Block);
        };
        for(gtirb::CodeBlock *Block : CodeBlocks)
            RemoveBlock(Block, true);
        for(gtirb::DataBlock *Block : DataBlocks)
            RemoveBlock(Block, false);
        const uint64_t IntervalBase =
            static_cast<uint64_t>(*Interval->getAddress());
        auto *Data = Interval->addBlock<gtirb::DataBlock>(
            Context, Span.Begin - IntervalBase, Span.End - Span.Begin);
        if(DataAlignment && Alignments)
            (*Alignments)[Data->getUUID()] = *DataAlignment;
        struct PublishedScalarFragment
        {
            gtirb::UUID SourceId;
            uint64_t Begin;
            uint64_t End;
            gtirb::Node *Node;
        };
        std::vector<PublishedScalarFragment> PublishedFragments;
        for(const ScalarFragment &Fragment : Fragments)
        {
            if(Fragment.Begin == Fragment.End)
                continue;
            if(Fragment.Code)
            {
                auto *Residual = Interval->addBlock<gtirb::CodeBlock>(
                    Context, Fragment.Begin - IntervalBase,
                    Fragment.End - Fragment.Begin, Fragment.DecodeMode);
                PublishedFragments.push_back(
                    {Fragment.SourceId, Fragment.Begin, Fragment.End,
                     Residual});
            }
            else
            {
                auto *Residual = Interval->addBlock<gtirb::DataBlock>(
                    Context, Fragment.Begin - IntervalBase,
                    Fragment.End - Fragment.Begin);
                if(Fragment.Encoding && Encodings)
                    (*Encodings)[Residual->getUUID()] = *Fragment.Encoding;
                if(Fragment.Alignment && Alignments)
                    (*Alignments)[Residual->getUUID()] = *Fragment.Alignment;
                PublishedFragments.push_back(
                    {Fragment.SourceId, Fragment.Begin, Fragment.End,
                     Residual});
            }
        }
        for(const PendingScalarSymbol &PendingSymbol : PendingSymbols)
        {
            gtirb::Node *Destination = nullptr;
            if(PendingSymbol.AtEnd
               && Span.Begin < PendingSymbol.Address
               && PendingSymbol.Address <= Span.End)
                Destination = Data;
            else if(!PendingSymbol.AtEnd
                    && Span.Begin <= PendingSymbol.Address
                    && PendingSymbol.Address < Span.End)
                Destination = Data;
            else
                for(const PublishedScalarFragment &Fragment :
                    PublishedFragments)
                {
                    if(Fragment.SourceId != PendingSymbol.SourceId)
                        continue;
                    const bool Matches = PendingSymbol.AtEnd
                        ? Fragment.End == PendingSymbol.Address
                        : Fragment.Begin <= PendingSymbol.Address
                              && PendingSymbol.Address < Fragment.End;
                    if(Matches)
                    {
                        Destination = Fragment.Node;
                        break;
                    }
                }
            if(auto *Code =
                   gtirb::dyn_cast_or_null<gtirb::CodeBlock>(Destination))
            {
                PendingSymbol.Symbol->setReferent(Code);
                SymbolsByReferent[Code->getUUID()].push_back(
                    PendingSymbol.Symbol);
            }
            else if(auto *ResidualData =
                        gtirb::dyn_cast_or_null<gtirb::DataBlock>(Destination))
            {
                PendingSymbol.Symbol->setReferent(ResidualData);
                SymbolsByReferent[ResidualData->getUUID()].push_back(
                    PendingSymbol.Symbol);
            }
            else
                throw std::runtime_error(
                    "scalar RVA symbol destination missing");
            PendingSymbol.Symbol->setAtEnd(PendingSymbol.AtEnd);
        }
        ++ScalarApplied;
    }
    if(!Plans.empty())
        std::cerr << "INFO: Retyped " << Plans.size()
                  << " validated inline RVA/index table spans as data; removed "
                  << RemovedCode << " code blocks and " << RemovedData
                  << " data blocks\n";
    std::cerr << "INFO: scalar RVA cells candidates=" << ScalarCandidates
              << " accepted=" << ScalarAccepted
              << " unique=" << ScalarSpans.size()
              << " applied=" << ScalarApplied
              << " rejected_instruction_operand="
              << RejectedInstructionOperand
              << " rejected_not_dword=" << RejectedNotDword
              << " rejected_target_mismatch=" << RejectedTargetMismatch
              << " rejected_unmapped_target=" << RejectedUnmappedTarget
              << " rejected_missing_expression="
              << RejectedMissingExpression
              << " rejected_address_overflow="
              << RejectedAddressOverflow
              << " ledger=" << ScalarLedgerPath.string() << "\n";
    if(ScalarAccepted != ScalarApplied)
        throw std::runtime_error(
            "scalar RVA accepted/applied count mismatch");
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

    std::set<gtirb::Addr> FunctionEntries;
    if(auto *Entries =
           Program.getRelation("function_inference.function_entry"))
        for(auto &Tuple : *Entries)
        {
            gtirb::Addr Entry;
            Tuple >> Entry;
            FunctionEntries.insert(Entry);
        }

    auto *Alignment = Module.getAuxData<gtirb::schema::Alignment>();

    struct PlannedAlignment
    {
        gtirb::Node *Block;
        uint64_t Value;
    };
    std::vector<PlannedAlignment> Plan;
    std::vector<std::string> Failures;
    for(auto &AlignInfo : Alignments)
    {
        const bool IntendedCode = FunctionEntries.count(AlignInfo.EA) != 0;
        std::vector<gtirb::Node *> Candidates;
        std::vector<gtirb::Node *> PositiveBlocks;
        std::vector<gtirb::Node *> PositiveDataBlocks;
        size_t BlocksAtAddress = 0;
        for(gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(AlignInfo.EA))
        {
            ++BlocksAtAddress;
            if(Block.getSize() != 0)
            {
                PositiveBlocks.push_back(&Block);
                if(IntendedCode)
                    Candidates.push_back(&Block);
            }
        }
        for(gtirb::DataBlock &Block :
            Module.findDataBlocksAt(AlignInfo.EA))
        {
            ++BlocksAtAddress;
            if(Block.getSize() != 0)
            {
                PositiveBlocks.push_back(&Block);
                PositiveDataBlocks.push_back(&Block);
            }
        }
        if(!IntendedCode)
        {
            if(PositiveDataBlocks.size() == 1)
                Candidates = PositiveDataBlocks;
            else if(PositiveDataBlocks.empty()
                    && PositiveBlocks.size() == 1)
                Candidates = PositiveBlocks;
        }
        if(Candidates.size() == 1)
            Plan.push_back({Candidates[0], AlignInfo.Num});
        else if(BlocksAtAddress != 0)
        {
            std::ostringstream Failure;
            Failure << "alignment block selection at 0x" << std::hex
                    << static_cast<uint64_t>(AlignInfo.EA) << std::dec
                    << " intended=" << (IntendedCode ? "code" : "data")
                    << " positive_candidates=" << Candidates.size()
                    << " all_views=" << BlocksAtAddress;
            Failures.push_back(Failure.str());
        }
    }
    if(!Failures.empty())
    {
        std::ostringstream Message;
        Message << "alignment block selection failures=" << Failures.size();
        for(size_t Index = 0; Index < std::min<size_t>(Failures.size(), 5);
            ++Index)
            Message << " [" << Failures[Index] << ']';
        throw std::runtime_error(Message.str());
    }
    if(!Alignment)
    {
        std::map<gtirb::UUID, uint64_t> Tmp;
        Module.addAuxData<gtirb::schema::Alignment>(std::move(Tmp));
        Alignment = Module.getAuxData<gtirb::schema::Alignment>();
    }
    for(const PlannedAlignment &Item : Plan)
        (*Alignment)[Item.Block->getUUID()] = Item.Value;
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
    std::vector<std::string> ConnectionFailures;
    auto IntendedCodeView = [&](const gtirb::Symbol &Symbol)
        -> std::optional<bool> {
        if(Symbol.getReferent<gtirb::CodeBlock>())
            return true;
        if(Symbol.getReferent<gtirb::DataBlock>())
            return false;
        if(SymbolInfo)
            if(auto Info = SymbolInfo->find(Symbol.getUUID());
               Info != SymbolInfo->end())
            {
                const std::string &Type = std::get<1>(Info->second);
                if(Type == "FUNC" || Type == "GNU_IFUNC")
                    return true;
                if(Type == "OBJECT" || Type == "TLS")
                    return false;
            }
        return std::nullopt;
    };
    auto SelectUniqueBlock = [&](gtirb::Symbol &Symbol,
                                 std::vector<gtirb::Node *> Candidates,
                                 gtirb::Addr Address,
                                 const char *Mode) -> gtirb::Node * {
        std::sort(
            Candidates.begin(), Candidates.end(),
            [](const gtirb::Node *Left, const gtirb::Node *Right) {
                return Left->getUUID() < Right->getUUID();
            });
        Candidates.erase(
            std::unique(Candidates.begin(), Candidates.end()),
            Candidates.end());
        if(Candidates.empty())
            return nullptr;

        gtirb::Node *Current = nullptr;
        if(auto *Code = Symbol.getReferent<gtirb::CodeBlock>())
            Current = Code;
        else if(auto *Data = Symbol.getReferent<gtirb::DataBlock>())
            Current = Data;
        if(Current
           && std::find(Candidates.begin(), Candidates.end(), Current)
                  != Candidates.end())
            return Current;

        const std::optional<bool> IntendedCode = IntendedCodeView(Symbol);
        if(IntendedCode)
            Candidates.erase(
                std::remove_if(
                    Candidates.begin(), Candidates.end(),
                    [&](gtirb::Node *Node) {
                        return *IntendedCode
                            != (gtirb::dyn_cast<gtirb::CodeBlock>(Node)
                                != nullptr);
                    }),
                Candidates.end());

        const bool HasPositive = std::any_of(
            Candidates.begin(), Candidates.end(), [](gtirb::Node *Node) {
                if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node))
                    return Code->getSize() != 0;
                return gtirb::dyn_cast<gtirb::DataBlock>(Node)->getSize() != 0;
            });
        if(HasPositive)
            Candidates.erase(
                std::remove_if(
                    Candidates.begin(), Candidates.end(),
                    [](gtirb::Node *Node) {
                        if(auto *Code =
                               gtirb::dyn_cast<gtirb::CodeBlock>(Node))
                            return Code->getSize() == 0;
                        return gtirb::dyn_cast<gtirb::DataBlock>(Node)
                                   ->getSize()
                            == 0;
                    }),
                Candidates.end());
        if(Candidates.size() == 1)
            return Candidates[0];

        std::ostringstream Failure;
        Failure << "symbol block selection " << Mode << " at 0x" << std::hex
                << static_cast<uint64_t>(Address) << std::dec << " symbol="
                << Symbol.getName() << " candidates=" << Candidates.size();
        if(IntendedCode)
            Failure << " intended=" << (*IntendedCode ? "code" : "data");
        ConnectionFailures.push_back(Failure.str());
        return nullptr;
    };
    auto ExactCandidates = [&](gtirb::Addr Address) {
        std::vector<gtirb::Node *> Candidates;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(Address))
            Candidates.push_back(&Block);
        for(gtirb::DataBlock &Block : Module.findDataBlocksAt(Address))
            Candidates.push_back(&Block);
        return Candidates;
    };
    auto EndCandidates = [&](gtirb::Addr Address) {
        std::vector<gtirb::Node *> Candidates;
        if(static_cast<uint64_t>(Address) != 0)
        {
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(Address - 1))
                if(Block.getAddress() && Block.getSize() != 0
                   && *Block.getAddress() + Block.getSize() == Address)
                    Candidates.push_back(&Block);
            for(gtirb::DataBlock &Block :
                Module.findDataBlocksOn(Address - 1))
                if(Block.getAddress() && Block.getSize() != 0
                   && *Block.getAddress() + Block.getSize() == Address)
                    Candidates.push_back(&Block);
        }
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(Address))
            if(Block.getSize() == 0)
                Candidates.push_back(&Block);
        for(gtirb::DataBlock &Block : Module.findDataBlocksAt(Address))
            if(Block.getSize() == 0)
                Candidates.push_back(&Block);
        return Candidates;
    };
    for(auto &Symbol : Module.symbols_by_addr())
    {
        if(Symbol.getAddress())
        {
            gtirb::Addr Addr = *Symbol.getAddress();
            if(Symbol.getAtEnd())
            {
                const size_t FailureCount = ConnectionFailures.size();
                if(gtirb::Node *Block = SelectUniqueBlock(
                       Symbol, EndCandidates(Addr), Addr, "at-end"))
                {
                    ConnectToBlock[&Symbol] = {Block, true};
                    continue;
                }
                if(ConnectionFailures.size() != FailureCount)
                    continue;
            }
            else
            {
                const size_t FailureCount = ConnectionFailures.size();
                if(gtirb::Node *Block = SelectUniqueBlock(
                       Symbol, ExactCandidates(Addr), Addr, "exact"))
                {
                    ConnectToBlock[&Symbol] = {Block, false};
                    continue;
                }
                if(ConnectionFailures.size() != FailureCount)
                    continue;

                if((Module.getISA() == gtirb::ISA::ARM) && ((static_cast<uint64_t>(Addr) & 1) == 0))
                {
                    // If a Thumb block starts here, connect to it.
                    // CodeBlocks still are located at +1 until shiftThumbBlocks() executes.
                    std::vector<gtirb::Node *> ThumbCandidates;
                    for(gtirb::CodeBlock &Block :
                        Module.findCodeBlocksAt(Addr + 1))
                        ThumbCandidates.push_back(&Block);
                    const size_t ThumbFailureCount =
                        ConnectionFailures.size();
                    if(gtirb::Node *Block = SelectUniqueBlock(
                           Symbol, std::move(ThumbCandidates), Addr,
                           "thumb"))
                    {
                        ConnectToBlock[&Symbol] = {Block, false};
                        continue;
                    }
                    if(ConnectionFailures.size() != ThumbFailureCount)
                        continue;
                }
            }
            bool PointsInsideBlock = false;
            for(gtirb::CodeBlock &Block : Module.findCodeBlocksOn(Addr))
            {
                PointsInsideBlock = PointsInsideBlock
                    || (Block.getAddress() && Addr > *Block.getAddress());
            }
            for(gtirb::DataBlock &Block : Module.findDataBlocksOn(Addr))
            {
                PointsInsideBlock = PointsInsideBlock
                    || (Block.getAddress() && Addr > *Block.getAddress());
            }
            if(PointsInsideBlock)
            {
                RecordIntegralSymbolWarning(Symbol);
                continue;
            }
            bool AtSectionEnd = false;
            if(static_cast<uint64_t>(Addr) != 0)
                for(gtirb::Section &Section : Module.findSectionsOn(Addr - 1))
                    AtSectionEnd = AtSectionEnd
                        || (Section.getAddress() && Section.getSize()
                            && Addr
                                   == *Section.getAddress()
                                          + *Section.getSize());
            if(AtSectionEnd)
                if(gtirb::Node *Block = SelectUniqueBlock(
                       Symbol, EndCandidates(Addr), Addr, "section-end"))
                {
                    ConnectToBlock[&Symbol] = {Block, true};
                    continue;
                }
        }
    }
    if(!ConnectionFailures.empty())
    {
        std::ostringstream Message;
        Message << "symbol block selection failures="
                << ConnectionFailures.size();
        for(size_t Index = 0;
            Index < std::min<size_t>(ConnectionFailures.size(), 5); ++Index)
            Message << " [" << ConnectionFailures[Index] << ']';
        throw std::runtime_error(Message.str());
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
    gtirb::Context &Context, gtirb::Module &Module,
    souffle::SouffleProgram &Program,
    const std::vector<std::pair<gtirb::Addr, gtirb::Addr>> &ExactTargetCodeSplits,
    const std::vector<std::pair<gtirb::Addr, gtirb::Addr>> &AnalyzerOwnedBlocks,
    const std::vector<gtirb::Addr> &AnalyzerOwnerlessBlocks,
    const std::vector<ddisasm::exact_target::PlannedFunctionEntry>
        &AnalyzerFunctionsToMaterialize,
    const std::map<ddisasm::exact_target::StableId, gtirb::Symbol *>
        &AnalyzerFunctionSymbols)
{
    std::map<gtirb::UUID, std::set<gtirb::UUID>> FunctionEntries;
    std::map<gtirb::UUID, std::set<gtirb::UUID>> FunctionBlocks;
    std::map<gtirb::Addr, gtirb::UUID> FunctionEntry2Function;
    std::map<gtirb::UUID, gtirb::UUID> FunctionNames;
    boost::uuids::random_generator Generator;
    struct OwnershipFailure
    {
        std::string FailureClass;
        std::optional<uint64_t> Block;
        std::optional<uint64_t> Function;
        std::string Detail;
    };
    std::vector<OwnershipFailure> OwnershipFailures;
    std::map<std::string, size_t> OwnershipFailureCounts;
    auto AddOwnershipFailure = [&](std::string FailureClass,
                                   std::optional<uint64_t> Block,
                                   std::optional<uint64_t> Function,
                                   std::string Detail = {}) {
        ++OwnershipFailureCounts[FailureClass];
        OwnershipFailures.push_back(
            {std::move(FailureClass), Block, Function, std::move(Detail)});
    };

    struct PreparedInferredFunction
    {
        gtirb::Addr Entry;
        gtirb::UUID EntryBlock;
        gtirb::Symbol *NameSymbol;
        std::string Name;
    };
    std::vector<PreparedInferredFunction> PreparedInferredFunctions;
    std::map<gtirb::Addr, std::string> PreparedInferredEntryNames;
    for(auto &T : *Program.getRelation("function_inference.function_entry_name"))
    {
        gtirb::Addr FunctionEntry;
        std::string FunctionName;
        T >> FunctionEntry >> FunctionName;

        auto [SeenEntry, NewEntry] = PreparedInferredEntryNames.emplace(
            FunctionEntry, FunctionName);
        if(!NewEntry)
        {
            if(SeenEntry->second != FunctionName)
                AddOwnershipFailure(
                    "inferred_function_entry_conflict",
                    static_cast<uint64_t>(FunctionEntry),
                    static_cast<uint64_t>(FunctionEntry),
                    SeenEntry->second + " vs " + FunctionName);
            continue;
        }

        auto BlockRange = Module.findCodeBlocksAt(FunctionEntry);
        std::vector<gtirb::CodeBlock *> PositiveEntryBlocks;
        for(gtirb::CodeBlock &Block : BlockRange)
            if(Block.getSize() != 0)
                PositiveEntryBlocks.push_back(&Block);
        if(PositiveEntryBlocks.size() != 1)
        {
            AddOwnershipFailure(
                PositiveEntryBlocks.empty()
                    ? "inferred_function_entry_block_missing"
                    : "inferred_function_entry_block_ambiguous",
                static_cast<uint64_t>(FunctionEntry),
                static_cast<uint64_t>(FunctionEntry), FunctionName);
            continue;
        }
        std::vector<gtirb::Symbol *> ExactNameSymbols;
        for(gtirb::Symbol &Symbol : Module.findSymbols(FunctionName))
            if(Symbol.getAddress()
               && *Symbol.getAddress() == FunctionEntry)
                ExactNameSymbols.push_back(&Symbol);
        std::sort(
            ExactNameSymbols.begin(), ExactNameSymbols.end(),
            [](const gtirb::Symbol *Left, const gtirb::Symbol *Right) {
                return Left->getUUID() < Right->getUUID();
            });
        if(ExactNameSymbols.size() != 1)
        {
            AddOwnershipFailure(
                ExactNameSymbols.empty()
                    ? "inferred_function_name_symbol_missing"
                    : "inferred_function_name_symbol_ambiguous",
                static_cast<uint64_t>(FunctionEntry),
                static_cast<uint64_t>(FunctionEntry), FunctionName);
            continue;
        }
        PreparedInferredFunctions.push_back(
            {FunctionEntry, PositiveEntryBlocks.front()->getUUID(),
             ExactNameSymbols.front(), FunctionName});
    }
    for(const PreparedInferredFunction &Prepared :
        PreparedInferredFunctions)
    {
        const gtirb::UUID FunctionUUID = Generator();
        FunctionEntry2Function[Prepared.Entry] = FunctionUUID;
        FunctionEntries[FunctionUUID].insert(Prepared.EntryBlock);
        FunctionBlocks[FunctionUUID].insert(Prepared.EntryBlock);
        FunctionNames.insert(
            {FunctionUUID, Prepared.NameSymbol->getUUID()});
    }

    std::map<gtirb::Addr, gtirb::UUID> BlockOwners;
    size_t SynthesizedAnalyzerFunctions = 0;
    for(const ddisasm::exact_target::PlannedFunctionEntry &FunctionPlan :
        AnalyzerFunctionsToMaterialize)
    {
        const gtirb::Addr Entry(FunctionPlan.Entry);
        if(FunctionEntry2Function.count(Entry) != 0)
            continue;
        auto PlannedSymbol = AnalyzerFunctionSymbols.find(
            FunctionPlan.ExistingSymbolId);
        if(PlannedSymbol == AnalyzerFunctionSymbols.end()
           || !PlannedSymbol->second)
        {
            AddOwnershipFailure(
                "analyzer_function_symbol_missing",
                static_cast<uint64_t>(Entry),
                static_cast<uint64_t>(Entry),
                std::to_string(FunctionPlan.ExistingSymbolId));
            continue;
        }
        gtirb::Symbol *NameSymbol = PlannedSymbol->second;
        gtirb::CodeBlock *EntryBlock =
            NameSymbol->getReferent<gtirb::CodeBlock>();
        if(!EntryBlock)
        {
            AddOwnershipFailure(
                "analyzer_function_entry_code_block_missing",
                static_cast<uint64_t>(Entry),
                static_cast<uint64_t>(Entry), NameSymbol->getName());
            continue;
        }
        const gtirb::UUID FunctionUuid = Generator();
        FunctionEntry2Function.emplace(Entry, FunctionUuid);
        FunctionEntries[FunctionUuid].insert(
            EntryBlock->getUUID());
        FunctionBlocks[FunctionUuid].insert(
            EntryBlock->getUUID());
        FunctionNames.emplace(FunctionUuid, NameSymbol->getUUID());
        BlockOwners[Entry] = FunctionUuid;
        ++SynthesizedAnalyzerFunctions;
    }
    if(SynthesizedAnalyzerFunctions != 0)
        std::cerr << "INFO: Synthesized " << SynthesizedAnalyzerFunctions
                  << " analyzer-proven planned function entries\n";
    size_t SkippedInferredNonMaterialBlocks = 0;
    for(auto &T : *Program.getRelation("function_inference.in_function"))
    {
        gtirb::Addr BlockAddr, FunctionEntryAddr;
        T >> BlockAddr >> FunctionEntryAddr;
        auto BlockRange = Module.findCodeBlocksAt(BlockAddr);
        std::vector<gtirb::CodeBlock *> PositiveBlocks;
        for(gtirb::CodeBlock &Block : BlockRange)
            if(Block.getSize() != 0)
                PositiveBlocks.push_back(&Block);
        if(PositiveBlocks.empty())
        {
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(BlockAddr))
                if(Block.getSize() != 0)
                    PositiveBlocks.push_back(&Block);
            std::sort(
                PositiveBlocks.begin(), PositiveBlocks.end(),
                [](const gtirb::CodeBlock *Left,
                   const gtirb::CodeBlock *Right) {
                    return Left->getUUID() < Right->getUUID();
                });
            PositiveBlocks.erase(
                std::unique(
                    PositiveBlocks.begin(), PositiveBlocks.end()),
                PositiveBlocks.end());
        }
        if(PositiveBlocks.empty())
        {
            ++SkippedInferredNonMaterialBlocks;
            continue;
        }
        if(PositiveBlocks.size() != 1)
        {
            AddOwnershipFailure(
                "inferred_function_block_ambiguous",
                static_cast<uint64_t>(BlockAddr),
                static_cast<uint64_t>(FunctionEntryAddr));
            continue;
        }
        auto Function = FunctionEntry2Function.find(FunctionEntryAddr);
        if(Function == FunctionEntry2Function.end())
        {
            AddOwnershipFailure(
                "inferred_block_owner_function_missing",
                static_cast<uint64_t>(BlockAddr),
                static_cast<uint64_t>(FunctionEntryAddr));
            continue;
        }
        const gtirb::UUID &FunctionEntryUUID = Function->second;
        FunctionBlocks[FunctionEntryUUID].insert(
            PositiveBlocks.front()->getUUID());
        BlockOwners[BlockAddr] = FunctionEntryUUID;
    }
    if(SkippedInferredNonMaterialBlocks != 0)
        std::cerr << "INFO: Skipped " << SkippedInferredNonMaterialBlocks
                  << " inferred in_function rows without a material positive "
                     "CodeBlock\n";

    size_t AnalyzerOwnedMemberships = 0;
    std::map<gtirb::Addr, gtirb::UUID> AnalyzerExplicitOwners;
    struct PreparedAnalyzerOwner
    {
        gtirb::UUID Function;
        gtirb::CodeBlock *Block;
        gtirb::Addr MaterialAddress;
    };
    std::map<gtirb::UUID, PreparedAnalyzerOwner> PreparedAnalyzerOwners;
    std::map<gtirb::Addr, gtirb::Addr> ObservedAnalyzerOwners;
    std::set<gtirb::Addr> ConflictingAnalyzerOwners;
    std::set<gtirb::UUID> ConflictingPreparedBlockOwners;
    std::map<gtirb::UUID, std::vector<gtirb::UUID>>
        ExistingMembershipsByBlock;
    for(const auto &[Function, Blocks] : FunctionBlocks)
        for(const gtirb::UUID &Block : Blocks)
            ExistingMembershipsByBlock[Block].push_back(Function);
    for(auto &T : *Program.getRelation("analyzer_code_block_owner"))
    {
        gtirb::Addr BlockAddress, FunctionAddress;
        uint64_t Size;
        T >> BlockAddress >> Size >> FunctionAddress;
        auto [Observed, FirstOwner] = ObservedAnalyzerOwners.emplace(
            BlockAddress, FunctionAddress);
        if(!FirstOwner && Observed->second != FunctionAddress
           && ConflictingAnalyzerOwners.insert(BlockAddress).second)
            AddOwnershipFailure(
                "analyzer_code_block_owner_conflicting_owners",
                static_cast<uint64_t>(BlockAddress),
                static_cast<uint64_t>(FunctionAddress),
                "first_owner="
                    + std::to_string(
                        static_cast<uint64_t>(Observed->second)));

        auto Function = FunctionEntry2Function.find(FunctionAddress);
        if(Function == FunctionEntry2Function.end())
        {
            AddOwnershipFailure(
                "analyzer_code_block_owner_function_missing",
                static_cast<uint64_t>(BlockAddress),
                static_cast<uint64_t>(FunctionAddress));
            continue;
        }
        if(Size == 0
           || static_cast<uint64_t>(BlockAddress)
                  > std::numeric_limits<uint64_t>::max() - Size)
            continue;

        std::vector<gtirb::CodeBlock *> ExactPositiveBlocks;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(BlockAddress))
        {
            if(Block.getSize() != 0)
                ExactPositiveBlocks.push_back(&Block);
        }
        if(ExactPositiveBlocks.size() > 1)
        {
            AddOwnershipFailure(
                "analyzer_code_block_owner_positive_block_ambiguous",
                static_cast<uint64_t>(BlockAddress),
                static_cast<uint64_t>(FunctionAddress),
                "exact_positive_blocks="
                    + std::to_string(ExactPositiveBlocks.size()));
            continue;
        }
        gtirb::CodeBlock *OwnedBlock = ExactPositiveBlocks.empty()
            ? nullptr : ExactPositiveBlocks.front();
        if(!OwnedBlock)
        {
            const uint64_t AnalyzerBegin =
                static_cast<uint64_t>(BlockAddress);
            const uint64_t AnalyzerEnd = AnalyzerBegin + Size;
            std::vector<gtirb::CodeBlock *> ContainingPositiveBlocks;
            for(gtirb::CodeBlock &Block :
                Module.findCodeBlocksOn(BlockAddress))
            {
                if(!Block.getAddress() || Block.getSize() == 0)
                    continue;
                const uint64_t Begin =
                    static_cast<uint64_t>(*Block.getAddress());
                if(Begin > std::numeric_limits<uint64_t>::max()
                               - Block.getSize())
                    continue;
                const uint64_t End = Begin + Block.getSize();
                if(Begin <= AnalyzerBegin && AnalyzerEnd <= End)
                    ContainingPositiveBlocks.push_back(&Block);
            }
            if(ContainingPositiveBlocks.empty())
                continue;
            if(ContainingPositiveBlocks.size() != 1)
            {
                AddOwnershipFailure(
                    "analyzer_code_block_owner_positive_block_ambiguous",
                    AnalyzerBegin,
                    static_cast<uint64_t>(FunctionAddress),
                    "containing_positive_blocks="
                        + std::to_string(
                            ContainingPositiveBlocks.size()));
                continue;
            }
            OwnedBlock = ContainingPositiveBlocks.front();
        }
        const gtirb::Addr MaterialAddress = *OwnedBlock->getAddress();
        auto [Prepared, Inserted] = PreparedAnalyzerOwners.emplace(
            OwnedBlock->getUUID(),
            PreparedAnalyzerOwner{
                Function->second, OwnedBlock, MaterialAddress});
        if(!Inserted && Prepared->second.Function != Function->second
           && ConflictingPreparedBlockOwners.insert(
                  OwnedBlock->getUUID()).second)
            AddOwnershipFailure(
                "analyzer_code_block_owner_conflicting_owners",
                static_cast<uint64_t>(MaterialAddress),
                static_cast<uint64_t>(FunctionAddress),
                "multiple_analyzer_spans_share_material_block");
    }
    for(const auto &[BlockUuid, Prepared] : PreparedAnalyzerOwners)
    {
        if(ConflictingPreparedBlockOwners.count(BlockUuid) != 0)
            continue;
        AnalyzerExplicitOwners.emplace(
            Prepared.MaterialAddress, Prepared.Function);
        if(auto Existing = ExistingMembershipsByBlock.find(BlockUuid);
           Existing != ExistingMembershipsByBlock.end())
            for(const gtirb::UUID &OldOwner : Existing->second)
                if(OldOwner != Prepared.Function)
                    FunctionBlocks[OldOwner].erase(BlockUuid);
        BlockOwners[Prepared.MaterialAddress] = Prepared.Function;
        AnalyzerOwnedMemberships +=
            FunctionBlocks[Prepared.Function].insert(BlockUuid).second;
    }
    if(AnalyzerOwnedMemberships != 0)
        std::cerr << "INFO: Added " << AnalyzerOwnedMemberships
                  << " analyzer-owned code blocks to functions\n";

    size_t ExactTargetSplitMemberships = 0;
    for(const auto &[OriginalAddress, SplitAddress] : ExactTargetCodeSplits)
    {
        if(AnalyzerExplicitOwners.count(SplitAddress) != 0)
            continue;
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
        if(Ambiguous)
        {
            AddOwnershipFailure(
                "exact_target_split_new_positive_block_ambiguous",
                static_cast<uint64_t>(SplitAddress), std::nullopt,
                "original="
                    + std::to_string(static_cast<uint64_t>(OriginalAddress)));
            continue;
        }
        if(!SplitBlock)
        {
            AddOwnershipFailure(
                "exact_target_split_new_positive_block_missing",
                static_cast<uint64_t>(SplitAddress), std::nullopt,
                "original="
                    + std::to_string(static_cast<uint64_t>(OriginalAddress)));
            continue;
        }
        FunctionBlocks[Owner->second].insert(SplitBlock->getUUID());
        BlockOwners[SplitAddress] = Owner->second;
        ++ExactTargetSplitMemberships;
    }
    if(ExactTargetSplitMemberships != 0)
        std::cerr << "INFO: Added " << ExactTargetSplitMemberships
                  << " exact-target code splits to functions\n";

    size_t PcRelativeOwnedMemberships = 0;
    size_t RemovedForeignMemberships = 0;
    size_t RemovedForeignEntries = 0;
    struct DesiredOwnedBlock
    {
        gtirb::UUID Owner;
        gtirb::Addr Address;
        bool IsInternal;
    };
    std::map<gtirb::UUID, DesiredOwnedBlock> DesiredBlockOwners;
    for(const auto &[BlockAddress, FunctionAddress] : AnalyzerOwnedBlocks)
    {
        auto Function = FunctionEntry2Function.find(FunctionAddress);
        if(Function == FunctionEntry2Function.end())
        {
            AddOwnershipFailure(
                "pcrel_owner_function_missing",
                static_cast<uint64_t>(BlockAddress),
                static_cast<uint64_t>(FunctionAddress));
            continue;
        }
        gtirb::CodeBlock *OwnedBlock = nullptr;
        bool Ambiguous = false;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(BlockAddress))
        {
            if(Block.getSize() == 0)
                continue;
            if(OwnedBlock && OwnedBlock != &Block)
                Ambiguous = true;
            else
                OwnedBlock = &Block;
        }
        if(Ambiguous)
        {
            AddOwnershipFailure(
                "pcrel_owned_block_ambiguous",
                static_cast<uint64_t>(BlockAddress),
                static_cast<uint64_t>(FunctionAddress));
            continue;
        }
        if(!OwnedBlock)
        {
            AddOwnershipFailure(
                "pcrel_owned_block_missing",
                static_cast<uint64_t>(BlockAddress),
                static_cast<uint64_t>(FunctionAddress));
            continue;
        }
        const bool IsInternal = BlockAddress != FunctionAddress;
        auto [Desired, Inserted] = DesiredBlockOwners.emplace(
            OwnedBlock->getUUID(),
            DesiredOwnedBlock{Function->second, BlockAddress, IsInternal});
        if(!Inserted && Desired->second.Owner != Function->second)
            AddOwnershipFailure(
                "analyzer_owned_block_owner_conflict",
                static_cast<uint64_t>(BlockAddress),
                static_cast<uint64_t>(FunctionAddress));
    }

    std::set<gtirb::UUID> OwnerlessBlockUuids;
    std::set<gtirb::Addr> UniqueOwnerlessAddresses(
        AnalyzerOwnerlessBlocks.begin(), AnalyzerOwnerlessBlocks.end());
    for(const gtirb::Addr BlockAddress : UniqueOwnerlessAddresses)
    {
        gtirb::CodeBlock *OwnerlessBlock = nullptr;
        bool Ambiguous = false;
        for(gtirb::CodeBlock &Block : Module.findCodeBlocksAt(BlockAddress))
        {
            if(Block.getSize() == 0)
                continue;
            if(OwnerlessBlock && OwnerlessBlock != &Block)
                Ambiguous = true;
            else
                OwnerlessBlock = &Block;
        }
        if(Ambiguous || !OwnerlessBlock)
        {
            AddOwnershipFailure(
                Ambiguous ? "pcrel_ownerless_block_ambiguous"
                          : "pcrel_ownerless_block_missing",
                static_cast<uint64_t>(BlockAddress), std::nullopt);
            continue;
        }
        if(DesiredBlockOwners.count(OwnerlessBlock->getUUID()) != 0
           || AnalyzerExplicitOwners.count(BlockAddress) != 0)
        {
            AddOwnershipFailure(
                "pcrel_ownerless_block_assigned_owner",
                static_cast<uint64_t>(BlockAddress), std::nullopt);
            continue;
        }
        OwnerlessBlockUuids.insert(OwnerlessBlock->getUUID());
        BlockOwners.erase(BlockAddress);
    }
    size_t RemovedOwnerlessMemberships = 0;
    size_t RemovedOwnerlessEntries = 0;
    std::map<gtirb::UUID, std::vector<gtirb::UUID>> FunctionsByBlock;
    std::map<gtirb::UUID, std::vector<gtirb::UUID>> FunctionsByEntryBlock;
    for(const auto &[Function, Blocks] : FunctionBlocks)
    {
        for(const gtirb::UUID &Block : Blocks)
            FunctionsByBlock[Block].push_back(Function);
    }
    for(const auto &[Function, Entries] : FunctionEntries)
    {
        for(const gtirb::UUID &Block : Entries)
            FunctionsByEntryBlock[Block].push_back(Function);
    }
    for(const gtirb::UUID &Block : OwnerlessBlockUuids)
    {
        if(auto Owners = FunctionsByBlock.find(Block);
           Owners != FunctionsByBlock.end())
            for(const gtirb::UUID &Function : Owners->second)
                if(auto Memberships = FunctionBlocks.find(Function);
                   Memberships != FunctionBlocks.end())
                    RemovedOwnerlessMemberships +=
                        Memberships->second.erase(Block);
        if(auto Entries = FunctionsByEntryBlock.find(Block);
           Entries != FunctionsByEntryBlock.end())
            for(const gtirb::UUID &Function : Entries->second)
                if(auto FunctionEntry = FunctionEntries.find(Function);
                   FunctionEntry != FunctionEntries.end())
                    RemovedOwnerlessEntries +=
                        FunctionEntry->second.erase(Block);
    }

    // Normalize all existing memberships in one pass.  Each owned block is
    // looked up by UUID instead of rescanning every function for every
    // AnalyzerOwnedBlocks record.
    for(auto &[CandidateFunction, Blocks] : FunctionBlocks)
    {
        for(auto It = Blocks.begin(); It != Blocks.end();)
        {
            auto Desired = DesiredBlockOwners.find(*It);
            if(Desired != DesiredBlockOwners.end()
               && ddisasm::pcrel::removeForeignBlockMembership(
                   CandidateFunction == Desired->second.Owner))
            {
                It = Blocks.erase(It);
                ++RemovedForeignMemberships;
            }
            else
                ++It;
        }
    }
    for(auto &[CandidateFunction, Entries] : FunctionEntries)
    {
        for(auto It = Entries.begin(); It != Entries.end();)
        {
            auto Desired = DesiredBlockOwners.find(*It);
            if(Desired != DesiredBlockOwners.end()
               && ddisasm::pcrel::removeFunctionEntry(
                   CandidateFunction == Desired->second.Owner,
                   Desired->second.IsInternal))
            {
                It = Entries.erase(It);
                ++RemovedForeignEntries;
            }
            else
                ++It;
        }
    }
    for(const auto &[BlockUuid, Desired] : DesiredBlockOwners)
    {
        if(!Desired.IsInternal)
            FunctionEntries[Desired.Owner].insert(BlockUuid);
        PcRelativeOwnedMemberships +=
            FunctionBlocks[Desired.Owner].insert(BlockUuid).second;
        BlockOwners[Desired.Address] = Desired.Owner;
    }

    size_t RemovedFalseFunctions = 0;
    for(auto It = FunctionEntries.begin(); It != FunctionEntries.end();)
    {
        if(!It->second.empty())
        {
            ++It;
            continue;
        }
        const gtirb::UUID Function = It->first;
        It = FunctionEntries.erase(It);
        FunctionBlocks.erase(Function);
        FunctionNames.erase(Function);
        ++RemovedFalseFunctions;
    }
    if(PcRelativeOwnedMemberships != 0)
        std::cerr << "INFO: Added " << PcRelativeOwnedMemberships
                  << " PC-relative analyzer-owned blocks to functions; removed "
                  << RemovedForeignMemberships << " foreign memberships and "
                  << RemovedForeignEntries << " foreign entries; removed "
                  << RemovedFalseFunctions << " empty false functions\n";
    if(!OwnerlessBlockUuids.empty())
        std::cerr << "INFO: Detached " << OwnerlessBlockUuids.size()
                  << " PC-relative ownerless blocks from "
                  << RemovedOwnerlessMemberships << " function memberships and "
                  << RemovedOwnerlessEntries << " function entries\n";

    std::map<gtirb::UUID, gtirb::Addr> FunctionEntryAddresses;
    for(const auto &[Address, Function] : FunctionEntry2Function)
        FunctionEntryAddresses.emplace(Function, Address);
    for(const auto &[Function, Entries] : FunctionEntries)
    {
        auto Blocks = FunctionBlocks.find(Function);
        for(const gtirb::UUID &EntryUuid : Entries)
        {
            if(Blocks != FunctionBlocks.end()
               && Blocks->second.count(EntryUuid) != 0)
                continue;
            std::optional<uint64_t> EntryAddress;
            if(auto *Entry = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                   gtirb::Node::getByUUID(Context, EntryUuid));
               Entry && Entry->getAddress())
                EntryAddress = static_cast<uint64_t>(*Entry->getAddress());
            std::optional<uint64_t> FunctionAddress;
            if(auto Address = FunctionEntryAddresses.find(Function);
               Address != FunctionEntryAddresses.end())
                FunctionAddress = static_cast<uint64_t>(Address->second);
            AddOwnershipFailure(
                "function_entry_not_in_function_blocks", EntryAddress,
                FunctionAddress);
        }
    }

    std::map<gtirb::UUID, gtirb::UUID> PositiveBlockOwners;
    for(const auto &[Function, Blocks] : FunctionBlocks)
    {
        for(const gtirb::UUID &BlockUuid : Blocks)
        {
            auto *Block = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                gtirb::Node::getByUUID(Context, BlockUuid));
            if(!Block || Block->getSize() == 0)
                continue;
            auto [Owner, Inserted] = PositiveBlockOwners.emplace(
                BlockUuid, Function);
            if(!Inserted && Owner->second != Function)
            {
                std::optional<uint64_t> Address;
                if(Block->getAddress())
                    Address = static_cast<uint64_t>(*Block->getAddress());
                AddOwnershipFailure(
                    "positive_code_block_multiple_owners", Address,
                    std::nullopt);
            }
        }
    }

    for(const auto &[Function, Entries] : FunctionEntries)
    {
        for(const gtirb::UUID &EntryUuid : Entries)
        {
            auto *Entry = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
                gtirb::Node::getByUUID(Context, EntryUuid));
            if(!Entry || !Entry->getAddress())
            {
                AddOwnershipFailure(
                    "invalid_function_entry_block", std::nullopt,
                    std::nullopt);
                continue;
            }
            for(gtirb::CodeBlock &Containing :
                Module.findCodeBlocksOn(*Entry->getAddress()))
            {
                if(!Containing.getAddress() || Containing.getSize() == 0
                   || static_cast<uint64_t>(*Containing.getAddress())
                          >= static_cast<uint64_t>(*Entry->getAddress()))
                    continue;
                auto Owner = PositiveBlockOwners.find(Containing.getUUID());
                if(Owner != PositiveBlockOwners.end()
                   && Owner->second != Function)
                    AddOwnershipFailure(
                        "function_entry_inside_another_function",
                        static_cast<uint64_t>(*Entry->getAddress()),
                        std::nullopt);
            }
        }
    }

    struct OwnedCodeSpan
    {
        uint64_t Begin;
        uint64_t End;
        gtirb::UUID Function;
        std::optional<uint64_t> Entry;
    };
    std::map<gtirb::UUID, uint64_t> FunctionAddresses;
    for(const auto &[Address, Function] : FunctionEntry2Function)
        FunctionAddresses.emplace(Function, static_cast<uint64_t>(Address));
    std::vector<OwnedCodeSpan> OwnedCodeSpans;
    OwnedCodeSpans.reserve(PositiveBlockOwners.size());
    for(const auto &[BlockUuid, Function] : PositiveBlockOwners)
    {
        auto *Block = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(
            gtirb::Node::getByUUID(Context, BlockUuid));
        if(!Block || !Block->getAddress() || Block->getSize() == 0)
            continue;
        const uint64_t Begin =
            static_cast<uint64_t>(*Block->getAddress());
        if(Begin > std::numeric_limits<uint64_t>::max() - Block->getSize())
            continue;
        std::optional<uint64_t> Entry;
        if(auto It = FunctionAddresses.find(Function);
           It != FunctionAddresses.end())
            Entry = It->second;
        OwnedCodeSpans.push_back(
            {Begin, Begin + Block->getSize(), Function, Entry});
    }
    std::sort(OwnedCodeSpans.begin(), OwnedCodeSpans.end(),
              [](const OwnedCodeSpan &Left, const OwnedCodeSpan &Right) {
                  return std::tie(Left.Begin, Left.End, Left.Function)
                       < std::tie(Right.Begin, Right.End, Right.Function);
              });
    std::multimap<uint64_t, gtirb::UUID> ActiveByEnd;
    std::map<gtirb::UUID, size_t> ActiveOwnerCounts;
    for(const OwnedCodeSpan &Span : OwnedCodeSpans)
    {
        while(!ActiveByEnd.empty()
              && ActiveByEnd.begin()->first <= Span.Begin)
        {
            const gtirb::UUID Owner = ActiveByEnd.begin()->second;
            ActiveByEnd.erase(ActiveByEnd.begin());
            auto Count = ActiveOwnerCounts.find(Owner);
            if(Count != ActiveOwnerCounts.end() && --Count->second == 0)
                ActiveOwnerCounts.erase(Count);
        }
        auto ConflictingOwner = std::find_if(
            ActiveOwnerCounts.begin(), ActiveOwnerCounts.end(),
            [&](const auto &Item) { return Item.first != Span.Function; });
        if(ConflictingOwner != ActiveOwnerCounts.end())
        {
            std::ostringstream Detail;
            Detail << "block=[0x" << std::hex << Span.Begin << ",0x"
                   << Span.End << ") overlaps a positive block owned by a "
                      "different function";
            AddOwnershipFailure(
                "positive_code_blocks_overlap_different_owners",
                Span.Begin, Span.Entry, Detail.str());
        }
        ActiveByEnd.emplace(Span.End, Span.Function);
        ++ActiveOwnerCounts[Span.Function];
    }

    const char *OwnershipLedgerVariable =
        std::getenv("DDISASM_FUNCTION_OWNERSHIP_LEDGER");
    const std::filesystem::path OwnershipLedgerPath =
        OwnershipLedgerVariable && *OwnershipLedgerVariable
            ? std::filesystem::path(OwnershipLedgerVariable)
            : std::filesystem::path("function_ownership_failures.tsv");
    {
        std::ofstream Ledger(
            OwnershipLedgerPath, std::ios::binary | std::ios::trunc);
        if(!Ledger)
            throw std::runtime_error(
                "cannot open function ownership failure ledger");
        Ledger << "failure_class\tblock\tfunction\tdetail\n";
        for(const OwnershipFailure &Failure : OwnershipFailures)
        {
            Ledger << Failure.FailureClass << '\t';
            if(Failure.Block)
                Ledger << "0x" << std::hex << *Failure.Block << std::dec;
            else
                Ledger << "none";
            Ledger << '\t';
            if(Failure.Function)
                Ledger << "0x" << std::hex << *Failure.Function << std::dec;
            else
                Ledger << "none";
            Ledger << '\t' << Failure.Detail << '\n';
        }
    }
    std::cerr << "INFO: Function ownership preflight checked "
              << PositiveBlockOwners.size() << " positive blocks and "
              << OwnedCodeSpans.size() << " owned block spans; failures "
              << OwnershipFailures.size() << "; ledger "
              << OwnershipLedgerPath.string() << "\n";
    if(!OwnershipFailures.empty())
    {
        std::ostringstream Message;
        Message << "function ownership preflight failures="
                << OwnershipFailures.size();
        for(const auto &[FailureClass, Count] : OwnershipFailureCounts)
            Message << " " << FailureClass << "=" << Count;
        throw std::runtime_error(Message.str());
    }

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
                                           &CodeSplits,
                                       std::vector<std::pair<gtirb::Addr,
                                                             gtirb::Addr>>
                                           &AnalyzerOwnedBlocks,
                                       std::vector<ddisasm::exact_target::PlannedFunctionEntry>
                                           &AnalyzerFunctionsToMaterialize,
                                       std::map<ddisasm::exact_target::StableId,
                                                gtirb::Symbol *>
                                           &AnalyzerFunctionSymbols)
{
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
        return;

    auto *Sizes = Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    if(!Sizes)
        return;

    using AtomicStage = ddisasm::exact_target::atomic::Stage;
    using AtomicFailureClass =
        ddisasm::exact_target::atomic::FailureClass;
    std::vector<ddisasm::exact_target::atomic::AtomicFailure>
        ExactTargetPreflightFailures;
    auto AddExactTargetPreflightFailure =
        [&](AtomicStage Stage, AtomicFailureClass Class,
            uint64_t Item, uint64_t Source, uint64_t Target,
            uint64_t Begin, uint64_t End, uint64_t Owner,
            uint64_t Detail) {
            auto Failure = ddisasm::exact_target::atomic::baseFailure(
                Stage, Class, Item);
            Failure.Source = Source;
            Failure.Target = Target;
            Failure.Begin = Begin;
            Failure.End = End;
            Failure.OwnerId = Owner;
            Failure.DetailCode = Detail;
            ExactTargetPreflightFailures.push_back(Failure);
        };

    const uint64_t ImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    const ModuleByteReader Reader(Module);
    csh DecodeHandle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_64, &DecodeHandle) != CS_ERR_OK)
        throw std::runtime_error(
            "failed to initialize x64 decoder for exact target anchors");
    cs_option(DecodeHandle, CS_OPT_DETAIL, CS_OPT_OFF);
    std::map<gtirb::UUID, std::vector<gtirb::Symbol *>> CodeSymbolsByReferent;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        if(auto *Block = Symbol.getReferent<gtirb::CodeBlock>())
            CodeSymbolsByReferent[Block->getUUID()].push_back(&Symbol);
    }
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
    auto *AnalyzerInstructionExtents =
        Program.getRelation("analyzer_instruction_extent");
    auto *AnalyzerExactInstructions =
        Program.getRelation("analyzer_exact_instruction");
    auto *AnalyzerInstructionOwners =
        Program.getRelation("analyzer_instruction_owner");
    std::map<uint64_t, uint64_t> AnalyzerInstructionOwnerByAddress;
    std::map<uint64_t, std::pair<uint64_t, uint64_t>>
        AnalyzerInstructionSpanByAddress;
    std::set<uint64_t> AmbiguousAnalyzerInstructionOwners;
    AnalyzerInstructionsByAddress.reserve(
        (AnalyzerInstructionExtents ? AnalyzerInstructionExtents->size() : 0)
        + (AnalyzerExactInstructions ? AnalyzerExactInstructions->size() : 0)
        + (AnalyzerInstructionOwners ? AnalyzerInstructionOwners->size() : 0));
    const auto AppendInstructionExtents =
        [&](souffle::Relation *Relation) {
            if(!Relation)
                return;
            for(auto &Tuple : *Relation)
            {
                gtirb::Addr Address;
                uint64_t Size;
                Tuple >> Address >> Size;
                if(Size != 0)
                    AnalyzerInstructionsByAddress.emplace_back(
                        static_cast<uint64_t>(Address), Size);
            }
        };
    if(AnalyzerInstructionExtents)
        AppendInstructionExtents(AnalyzerInstructionExtents);
    else
        AppendInstructionExtents(AnalyzerExactInstructions);
    if(AnalyzerInstructionOwners)
    {
        for(auto &Tuple : *AnalyzerInstructionOwners)
        {
            gtirb::Addr Address, Function;
            uint64_t Size;
            Tuple >> Address >> Size >> Function;
            const uint64_t Value = static_cast<uint64_t>(Address);
            auto [Owner, Inserted] =
                AnalyzerInstructionOwnerByAddress.emplace(
                    Value, static_cast<uint64_t>(Function));
            auto [Span, SpanInserted] =
                AnalyzerInstructionSpanByAddress.emplace(
                    Value,
                    std::make_pair(
                        Size, static_cast<uint64_t>(Function)));
            if(!Inserted
               && Owner->second != static_cast<uint64_t>(Function))
                AmbiguousAnalyzerInstructionOwners.insert(Value);
            if(!SpanInserted
               && Span->second
                      != std::make_pair(
                          Size, static_cast<uint64_t>(Function)))
                AmbiguousAnalyzerInstructionOwners.insert(Value);
            if(!AnalyzerInstructionExtents)
                AnalyzerInstructionsByAddress.emplace_back(
                    Value, Size);
        }
    }
    for(uint64_t Address : AmbiguousAnalyzerInstructionOwners)
    {
        AnalyzerInstructionOwnerByAddress.erase(Address);
        AnalyzerInstructionSpanByAddress.erase(Address);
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
    std::map<uint64_t, uint64_t> AnalyzerCodeBlockStartSizes;
    std::set<uint64_t> AmbiguousAnalyzerCodeBlockStarts;
    if(auto *AnalyzerBlocks = Program.getRelation("analyzer_code_block"))
        for(auto &Tuple : *AnalyzerBlocks)
        {
            gtirb::Addr Address;
            uint64_t Size;
            Tuple >> Address >> Size;
            const uint64_t Value = static_cast<uint64_t>(Address);
            if(Size == 0)
                continue;
            auto [It, Inserted] =
                AnalyzerCodeBlockStartSizes.emplace(Value, Size);
            if(!Inserted && It->second != Size)
                AmbiguousAnalyzerCodeBlockStarts.insert(Value);
        }
    for(uint64_t Address : AmbiguousAnalyzerCodeBlockStarts)
        AnalyzerCodeBlockStartSizes.erase(Address);
    auto IsExactAnalyzerCodeStart = [&](uint64_t Target) {
        const auto InstructionSize = AnalyzerInstructionSize(Target);
        const auto Block = AnalyzerCodeBlockStartSizes.find(Target);
        return InstructionSize && Block != AnalyzerCodeBlockStartSizes.end()
            && *InstructionSize <= Block->second;
    };
    std::map<uint64_t, std::pair<uint64_t, uint64_t>>
        AnalyzerOwnedCodeBlocks;
    std::set<uint64_t> AmbiguousAnalyzerOwnedCodeBlocks;
    if(auto *AnalyzerOwnedRelation =
           Program.getRelation("analyzer_code_block_owner"))
    {
        for(auto &Tuple : *AnalyzerOwnedRelation)
        {
            gtirb::Addr Address, Function;
            uint64_t Size;
            Tuple >> Address >> Size >> Function;
            const uint64_t Value = static_cast<uint64_t>(Address);
            auto [It, Inserted] = AnalyzerOwnedCodeBlocks.emplace(
                Value,
                std::make_pair(Size, static_cast<uint64_t>(Function)));
            if(!Inserted
               && It->second
                      != std::make_pair(
                          Size, static_cast<uint64_t>(Function)))
                AmbiguousAnalyzerOwnedCodeBlocks.insert(Value);
        }
    }
    for(uint64_t Address : AmbiguousAnalyzerOwnedCodeBlocks)
        AnalyzerOwnedCodeBlocks.erase(Address);
    std::set<uint64_t> AnalyzerFunctionEntries;
    if(auto *Functions =
           Program.getRelation("analyzer_function_entry_final"))
        for(auto &Tuple : *Functions)
        {
            gtirb::Addr Entry;
            Tuple >> Entry;
            AnalyzerFunctionEntries.insert(
                static_cast<uint64_t>(Entry));
        }
    std::set<uint64_t> AnalyzerCodeOwnerFunctions;
    for(const auto &[Address, SizeAndOwner] : AnalyzerOwnedCodeBlocks)
    {
        (void)Address;
        AnalyzerCodeOwnerFunctions.insert(SizeAndOwner.second);
    }
    std::set<uint64_t> RequiredAnalyzerFunctionEntries;
    std::set_intersection(
        AnalyzerFunctionEntries.begin(), AnalyzerFunctionEntries.end(),
        AnalyzerCodeOwnerFunctions.begin(), AnalyzerCodeOwnerFunctions.end(),
        std::inserter(
            RequiredAnalyzerFunctionEntries,
            RequiredAnalyzerFunctionEntries.end()));
    std::set<uint64_t> PlannedPcRelativeDataTargets;
    std::set<uint64_t> PlannedPcRelativeAnalyzerCodeTargets;
    if(auto *PcRelativeOperands =
           Program.getRelation("analyzer_pcrel_operand_final"))
    {
        for(auto &Tuple : *PcRelativeOperands)
        {
            gtirb::Addr Operand, Target, Instruction;
            uint64_t InstructionSize;
            std::string Kind;
            Tuple >> Operand >> Target >> Instruction >> InstructionSize
                  >> Kind;
            (void)Operand;
            (void)Instruction;
            (void)InstructionSize;
            if(Kind == "data")
            {
                const uint64_t TargetAddress =
                    static_cast<uint64_t>(Target);
                PlannedPcRelativeDataTargets.insert(TargetAddress);
                if(IsExactAnalyzerCodeStart(TargetAddress))
                    PlannedPcRelativeAnalyzerCodeTargets.insert(
                        TargetAddress);
            }
        }
    }
    std::cerr << "INFO: Classified "
              << PlannedPcRelativeAnalyzerCodeTargets.size()
              << " owner-independent analyzer PC-relative code targets and "
              << (PlannedPcRelativeDataTargets.size()
                  - PlannedPcRelativeAnalyzerCodeTargets.size())
              << " exact data targets\n";

    // Geometry discovery is read-only.  Collect every semantic target first,
    // resolve target ByteIntervals with one ordered sweep, snapshot each
    // affected interval once, and let the pure planner produce the complete
    // block/symbol transaction before the first GTIRB mutation.
    std::set<uint64_t> BatchTargetAddresses(
        PlannedPcRelativeDataTargets.begin(),
        PlannedPcRelativeDataTargets.end());
    BatchTargetAddresses.insert(
        RequiredAnalyzerFunctionEntries.begin(),
        RequiredAnalyzerFunctionEntries.end());
    std::set<uint64_t> ExactExpressionTargetAddresses;
    struct ResolvedSemanticTarget
    {
        uint64_t Target;
        const gtirb::Symbol *NamingBase;
        int64_t NamingAddend;
        bool ImageRelative;
    };
    auto ResolveSemanticTarget = [&]
        (const gtirb::ByteInterval &Interval, uint64_t Offset,
         uint64_t Size, const gtirb::SymbolicExpression &Expression)
        -> std::optional<ResolvedSemanticTarget> {
        const uint64_t Source =
            static_cast<uint64_t>(*Interval.getAddress()) + Offset;
        if(const auto *Value =
               std::get_if<gtirb::SymAddrConst>(&Expression))
        {
            if(Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0
               || Value->Offset == 0 || !Value->Sym)
                return std::nullopt;
            std::optional<uint64_t> Anchor;
            if(Value->Sym->getAddress())
                Anchor = static_cast<uint64_t>(*Value->Sym->getAddress());
            else if(Value->Sym->getName() == "__ImageBase")
                Anchor = ImageBase;
            if(!Anchor)
                return std::nullopt;
            const int64_t SignedTarget =
                static_cast<int64_t>(*Anchor) + Value->Offset;
            if(SignedTarget < 0)
                return std::nullopt;
            return ResolvedSemanticTarget{
                static_cast<uint64_t>(SignedTarget), Value->Sym,
                Value->Offset, false};
        }
        if(const auto *Value =
               std::get_if<gtirb::SymAddrAddr>(&Expression))
        {
            if(Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0)
                return std::nullopt;
            if(Size == 4 && Value->Scale == 1 && Value->Sym2
               && Value->Sym2->getName() == "__ImageBase")
            {
                const auto Raw = Reader.read(Source, 4);
                if(!Raw || *Raw > UINT32_MAX
                   || ImageBase > std::numeric_limits<uint64_t>::max() - *Raw)
                    return std::nullopt;
                const uint64_t Target = ImageBase + *Raw;
                const int64_t NamingAddend =
                    Value->Sym1 && Value->Sym1->getAddress()
                    ? static_cast<int64_t>(
                          Target - static_cast<uint64_t>(
                                       *Value->Sym1->getAddress()))
                    : static_cast<int64_t>(*Raw);
                return ResolvedSemanticTarget{
                    Target, Value->Sym1, NamingAddend, true};
            }
            if(Value->Offset != 0 && Value->Scale != 0 && Value->Sym1
               && Value->Sym1->getAddress())
            {
                const int64_t SignedTarget =
                    static_cast<int64_t>(static_cast<uint64_t>(
                        *Value->Sym1->getAddress()))
                    + Value->Offset * Value->Scale;
                if(SignedTarget >= 0)
                    return ResolvedSemanticTarget{
                        static_cast<uint64_t>(SignedTarget), Value->Sym1,
                        Value->Offset * Value->Scale, false};
            }
        }
        return std::nullopt;
    };
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        const uint64_t IntervalAddress =
            static_cast<uint64_t>(*Interval.getAddress());
        for(auto Element : Interval.symbolic_expressions())
        {
            const uint64_t Offset = Element.getOffset();
            auto SizeIt = Sizes->find(
                gtirb::Offset(Interval.getUUID(), Offset));
            if(SizeIt == Sizes->end())
                continue;
            const uint64_t Size = SizeIt->second;
            const uint64_t Source = IntervalAddress + Offset;
            const gtirb::SymbolicExpression &Expression =
                Element.getSymbolicExpression();
            bool IsPcRelativeExpression = false;
            if(const auto *Value =
                   std::get_if<gtirb::SymAddrConst>(&Expression))
                IsPcRelativeExpression =
                    Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0;
            else if(const auto *Value =
                        std::get_if<gtirb::SymAddrAddr>(&Expression))
                IsPcRelativeExpression =
                    Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0;
            if(IsPcRelativeExpression)
                continue;
            const std::optional<ResolvedSemanticTarget> SemanticTarget =
                ResolveSemanticTarget(Interval, Offset, Size, Expression);
            std::optional<uint64_t> Target = SemanticTarget
                ? std::optional<uint64_t>(SemanticTarget->Target)
                : std::nullopt;
            if(!Target)
                if(const auto *Value =
                       std::get_if<gtirb::SymAddrConst>(&Expression);
                   Value && Value->Offset == 0 && Value->Sym
                   && Value->Sym->getAddress())
                {
                    const uint64_t Address = static_cast<uint64_t>(
                        *Value->Sym->getAddress());
                    if(IsExactAnalyzerCodeStart(Address))
                        Target = Address;
                }
            if(!Target && Size == 1)
            {
                const bool CoveredByData =
                    !Module.findDataBlocksOn(gtirb::Addr(Source)).empty();
                const bool CoveredByCode =
                    !Module.findCodeBlocksOn(gtirb::Addr(Source)).empty();
                const auto NopTail = Reader.read(Source + 1, 3);
                if(CoveredByData && !CoveredByCode
                   && !(NopTail && *NopTail == 0x001f0f))
                {
                    std::vector<uint64_t> Candidates;
                    for(uint64_t Shift = 0; Shift != 4; ++Shift)
                    {
                        if(Offset < Shift)
                            continue;
                        const uint64_t CandidateOffset = Offset - Shift;
                        const uint64_t Candidate =
                            IntervalAddress + CandidateOffset;
                        if(CandidateOffset + 4
                           > Interval.getInitializedSize())
                            continue;
                        const auto RawRva = Reader.read(Candidate, 4);
                        if(!RawRva || *RawRva == 0 || *RawRva > UINT32_MAX
                           || ImageBase
                                  > std::numeric_limits<uint64_t>::max()
                                        - *RawRva)
                            continue;
                        bool CoveredWhole = false;
                        for(const gtirb::DataBlock &Block :
                            Module.findDataBlocksOn(gtirb::Addr(Candidate)))
                            CoveredWhole = CoveredWhole
                                || (Block.getAddress()
                                    && Candidate + 4
                                           <= static_cast<uint64_t>(
                                                  *Block.getAddress())
                                                + Block.getSize());
                        if(!CoveredWhole)
                            continue;
                        const auto Neighboring = [&](uint64_t NeighborOffset) {
                            if(NeighborOffset + 4
                               > Interval.getInitializedSize())
                                return false;
                            auto NeighborSize = Sizes->find(gtirb::Offset(
                                Interval.getUUID(), NeighborOffset));
                            if(NeighborSize == Sizes->end()
                               || NeighborSize->second != 4)
                                return false;
                            for(auto Neighbor :
                                Interval.findSymbolicExpressionsAtOffset(
                                    NeighborOffset))
                            {
                                const auto *Value =
                                    std::get_if<gtirb::SymAddrAddr>(
                                        &Neighbor.getSymbolicExpression());
                                if(Value && Value->Scale == 1 && Value->Sym2
                                   && Value->Sym2->getName() == "__ImageBase")
                                    return true;
                            }
                            return false;
                        };
                        bool HasNeighbor = false;
                        for(uint64_t Distance : {uint64_t{4}, uint64_t{8}})
                        {
                            if(CandidateOffset >= Distance)
                                HasNeighbor |= Neighboring(
                                    CandidateOffset - Distance);
                            HasNeighbor |= Neighboring(
                                CandidateOffset + Distance);
                        }
                        if(HasNeighbor)
                            Candidates.push_back(ImageBase + *RawRva);
                    }
                    std::sort(Candidates.begin(), Candidates.end());
                    Candidates.erase(
                        std::unique(Candidates.begin(), Candidates.end()),
                        Candidates.end());
                    if(Candidates.size() == 1)
                        Target = Candidates.front();
                }
            }
            if(Target)
            {
                BatchTargetAddresses.insert(*Target);
                ExactExpressionTargetAddresses.insert(*Target);
            }
        }
    }

    using namespace ddisasm::exact_target;
    struct IntervalSnapshot
    {
        StableId Id;
        gtirb::ByteInterval *Interval;
        uint64_t Begin;
        uint64_t End;
    };
    std::vector<IntervalSnapshot> AllIntervals;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress() || Interval.getSize() == 0)
            continue;
        const uint64_t Begin =
            static_cast<uint64_t>(*Interval.getAddress());
        if(Begin > std::numeric_limits<uint64_t>::max()
                       - Interval.getSize())
            continue;
        AllIntervals.push_back(
            {0, &Interval, Begin, Begin + Interval.getSize()});
    }
    std::sort(AllIntervals.begin(), AllIntervals.end(),
              [](const IntervalSnapshot &Left,
                 const IntervalSnapshot &Right) {
                  return std::tie(Left.Begin, Left.End,
                                  Left.Interval->getUUID())
                       < std::tie(Right.Begin, Right.End,
                                  Right.Interval->getUUID());
              });
    for(size_t Index = 0; Index < AllIntervals.size(); ++Index)
        AllIntervals[Index].Id = Index + 1;

    std::vector<IntervalExtent> IntervalExtents;
    IntervalExtents.reserve(AllIntervals.size());
    for(const IntervalSnapshot &Interval : AllIntervals)
        IntervalExtents.push_back(
            {Interval.Id, Interval.Begin, Interval.End});
    IntervalSweepCounters IntervalCounters;
    std::map<uint64_t, StableId> TargetIntervals =
        resolveUniqueIntervals(
            std::move(IntervalExtents),
            std::vector<uint64_t>(BatchTargetAddresses.begin(),
                                  BatchTargetAddresses.end()),
            IntervalCounters);
    if(IntervalCounters.IntervalEnters > AllIntervals.size()
       || IntervalCounters.IntervalExits
              > IntervalCounters.IntervalEnters
       || IntervalCounters.TargetVisits
              != BatchTargetAddresses.size())
        throw std::runtime_error(
            "exact-target interval sweep counter gate failed");
    std::set<StableId> AffectedIntervals;
    for(const auto &[Target, IntervalId] : TargetIntervals)
    {
        (void)Target;
        AffectedIntervals.insert(IntervalId);
    }

    std::vector<IntervalExtent> PlannerIntervals;
    std::vector<BlockSpan> PlannerBlocks;
    std::map<StableId, size_t> PlannerBlockIndex;
    std::map<StableId, gtirb::Node *> BlocksByStableId;
    std::map<gtirb::UUID, StableId> StableIdByBlock;
    struct ZeroBlockSnapshot
    {
        gtirb::Node *Block;
        StableId IntervalId;
        uint64_t Address;
        BlockKind Kind;
    };
    std::vector<ZeroBlockSnapshot> ZeroBlocks;
    std::map<gtirb::UUID, size_t> ZeroBlockIndex;
    std::map<StableId, std::string> EncodingByStableId;
    std::map<std::string, StableId> StableIdByEncoding;
    StableId NextBlockId = 1;
    StableId NextEncodingId = 1;
    auto *BlockEncodings =
        Module.getAuxData<gtirb::schema::Encodings>();
    auto *BlockAlignments =
        Module.getAuxData<gtirb::schema::Alignment>();
    for(const IntervalSnapshot &Snapshot : AllIntervals)
    {
        if(AffectedIntervals.count(Snapshot.Id) == 0)
            continue;
        PlannerIntervals.push_back(
            {Snapshot.Id, Snapshot.Begin, Snapshot.End});
        auto AddBlock = [&](auto &Block, BlockKind Kind) {
            if(!Block.getAddress() || Block.getSize() == 0)
                return;
            const StableId BlockId = NextBlockId++;
            BlocksByStableId.emplace(BlockId, &Block);
            StableIdByBlock.emplace(Block.getUUID(), BlockId);
            bool HasEncoding = false;
            StableId EncodingId = 0;
            if(BlockEncodings)
            {
                if(auto It = BlockEncodings->find(Block.getUUID());
                   It != BlockEncodings->end())
                {
                    HasEncoding = true;
                    auto [Encoding, Inserted] =
                        StableIdByEncoding.emplace(
                            It->second, NextEncodingId);
                    if(Inserted)
                    {
                        EncodingByStableId.emplace(
                            NextEncodingId, It->second);
                        ++NextEncodingId;
                    }
                    EncodingId = Encoding->second;
                }
            }
            bool HasAlignment = false;
            uint64_t Alignment = 0;
            if(BlockAlignments)
            {
                if(auto It = BlockAlignments->find(Block.getUUID());
                   It != BlockAlignments->end())
                {
                    HasAlignment = true;
                    Alignment = It->second;
                }
            }
            const uint64_t Begin =
                static_cast<uint64_t>(*Block.getAddress());
            bool HasOwner = false;
            uint64_t Owner = 0;
            if(Kind == BlockKind::Code)
            {
                if(auto It = AnalyzerOwnedCodeBlocks.find(Begin);
                   It != AnalyzerOwnedCodeBlocks.end()
                   && It->second.first == Block.getSize())
                {
                    HasOwner = true;
                    Owner = It->second.second;
                }
            }
            uint64_t DecodeMode = 0;
            if constexpr(std::is_same_v<
                             std::decay_t<decltype(Block)>,
                             gtirb::CodeBlock>)
                DecodeMode = static_cast<uint64_t>(Block.getDecodeMode());
            PlannerBlockIndex.emplace(BlockId, PlannerBlocks.size());
            PlannerBlocks.push_back(
                {Snapshot.Id, BlockId, Begin, Begin + Block.getSize(),
                 Kind, DecodeMode, HasEncoding, EncodingId,
                 HasAlignment, Alignment, HasOwner, Owner});
        };
        for(gtirb::CodeBlock &Block : Snapshot.Interval->code_blocks())
        {
            if(Block.getAddress() && Block.getSize() == 0)
            {
                ZeroBlockIndex.emplace(Block.getUUID(), ZeroBlocks.size());
                ZeroBlocks.push_back(
                    {&Block, Snapshot.Id,
                     static_cast<uint64_t>(*Block.getAddress()),
                     BlockKind::Code});
            }
            else
                AddBlock(Block, BlockKind::Code);
        }
        for(gtirb::DataBlock &Block : Snapshot.Interval->data_blocks())
        {
            if(Block.getAddress() && Block.getSize() == 0)
            {
                ZeroBlockIndex.emplace(Block.getUUID(), ZeroBlocks.size());
                ZeroBlocks.push_back(
                    {&Block, Snapshot.Id,
                     static_cast<uint64_t>(*Block.getAddress()),
                     BlockKind::Data});
            }
            else
                AddBlock(Block, BlockKind::Data);
        }
    }

    struct TargetCoverage
    {
        size_t Code = 0;
        size_t Data = 0;
        size_t ExactCode = 0;
        size_t ExactData = 0;
    };
    std::map<uint64_t, TargetCoverage> CoverageByTarget;
    std::map<StableId, std::vector<uint64_t>> TargetsByInterval;
    for(const auto &[Target, IntervalId] : TargetIntervals)
        TargetsByInterval[IntervalId].push_back(Target);
    std::map<StableId, std::vector<size_t>> BlocksByInterval;
    std::map<std::tuple<StableId, uint64_t, BlockKind>,
             std::vector<size_t>> BlocksAtByIntervalKind;
    for(size_t Index = 0; Index < PlannerBlocks.size(); ++Index)
    {
        BlocksByInterval[PlannerBlocks[Index].IntervalId].push_back(Index);
        BlocksAtByIntervalKind[
            std::make_tuple(
                PlannerBlocks[Index].IntervalId,
                PlannerBlocks[Index].Begin,
                PlannerBlocks[Index].Kind)]
            .push_back(Index);
    }
    size_t ClassificationOverlapChecks = 0;
    size_t ClassificationBlockVisits = 0;
    size_t ClassificationTargetVisits = 0;
    for(const auto &[IntervalId, Targets] : TargetsByInterval)
    {
        std::vector<size_t> ByBegin = BlocksByInterval[IntervalId];
        std::vector<size_t> ByEnd = ByBegin;
        std::sort(ByBegin.begin(), ByBegin.end(),
                  [&](size_t Left, size_t Right) {
                      const BlockSpan &A = PlannerBlocks[Left];
                      const BlockSpan &B = PlannerBlocks[Right];
                      return std::tie(A.Begin, A.End, A.BlockId)
                           < std::tie(B.Begin, B.End, B.BlockId);
                  });
        std::sort(ByEnd.begin(), ByEnd.end(),
                  [&](size_t Left, size_t Right) {
                      const BlockSpan &A = PlannerBlocks[Left];
                      const BlockSpan &B = PlannerBlocks[Right];
                      return std::tie(A.End, A.Begin, A.BlockId)
                           < std::tie(B.End, B.Begin, B.BlockId);
                  });
        size_t ActiveCode = 0;
        size_t ActiveData = 0;
        size_t BeginIndex = 0, EndIndex = 0;
        for(uint64_t Target : Targets)
        {
            ++ClassificationTargetVisits;
            while(BeginIndex < ByBegin.size()
                  && PlannerBlocks[ByBegin[BeginIndex]].Begin <= Target)
            {
                const size_t BlockIndex = ByBegin[BeginIndex++];
                if(PlannerBlocks[BlockIndex].Kind == BlockKind::Code)
                    ++ActiveCode;
                else
                    ++ActiveData;
                ++ClassificationBlockVisits;
            }
            while(EndIndex < ByEnd.size()
                  && PlannerBlocks[ByEnd[EndIndex]].End <= Target)
            {
                const size_t BlockIndex = ByEnd[EndIndex++];
                if(PlannerBlocks[BlockIndex].Kind == BlockKind::Code)
                    --ActiveCode;
                else
                    --ActiveData;
            }
            TargetCoverage &Coverage = CoverageByTarget[Target];
            Coverage.Code = ActiveCode;
            Coverage.Data = ActiveData;
            ClassificationOverlapChecks += ActiveCode + ActiveData;
            if(auto Exact = BlocksAtByIntervalKind.find(
                   std::make_tuple(IntervalId, Target, BlockKind::Code));
               Exact != BlocksAtByIntervalKind.end())
                Coverage.ExactCode = Exact->second.size();
            if(auto Exact = BlocksAtByIntervalKind.find(
                   std::make_tuple(IntervalId, Target, BlockKind::Data));
               Exact != BlocksAtByIntervalKind.end())
                Coverage.ExactData = Exact->second.size();
        }
    }

    std::vector<AnchorRequest> PlannerAnchors;
    std::vector<CarveRequest> PlannerCarves;
    std::map<StableId, uint64_t> TargetByAnchorId;
    StableId NextRequestId = 1;
    size_t DeferredTargets = 0;
    for(const auto &[Target, IntervalId] : TargetIntervals)
    {
        TargetCoverage Coverage = CoverageByTarget[Target];
        const auto InstructionSize = AnalyzerInstructionSize(Target);
        const bool ExactExpressionInstructionTarget =
            ExactExpressionTargetAddresses.count(Target) != 0
            && InstructionSize.has_value() && Coverage.Code == 1
            && Coverage.Data == 0;
        const bool PreferCode = IsExactAnalyzerCodeStart(Target)
            || ExactExpressionInstructionTarget;
        const bool PcRelativeDataTarget =
            PlannedPcRelativeDataTargets.count(Target) != 0
            && PlannedPcRelativeAnalyzerCodeTargets.count(Target) == 0;
        const bool ExactExpressionTarget =
            ExactExpressionTargetAddresses.count(Target) != 0;
        if(PlannedPcRelativeAnalyzerCodeTargets.count(Target) != 0
           && !ExactExpressionTarget)
        {
            ++DeferredTargets;
            continue;
        }
        BlockKind Kind = BlockKind::Data;
        bool RequirePositive = false;
        bool RequireCovered = false;
        std::optional<uint64_t> Owner;
        std::optional<uint64_t> DataRetypeEnd;
        if(PreferCode)
        {
            if(!InstructionSize || Coverage.Code > 1)
            {
                ++DeferredTargets;
                continue;
            }
            Kind = BlockKind::Code;
            RequirePositive = true;
            RequireCovered = true;
            bool InvalidOwnerEvidence = false;
            if(AmbiguousAnalyzerInstructionOwners.count(Target) != 0)
            {
                AddExactTargetPreflightFailure(
                    AtomicStage::Function, AtomicFailureClass::MissingOwner,
                    Target, 0, Target, Target, Target, 0, 1);
                InvalidOwnerEvidence = true;
            }
            if(AmbiguousAnalyzerOwnedCodeBlocks.count(Target) != 0)
            {
                AddExactTargetPreflightFailure(
                    AtomicStage::Function, AtomicFailureClass::MissingOwner,
                    Target, 0, Target, Target, Target, 0, 2);
                InvalidOwnerEvidence = true;
            }
            if(InvalidOwnerEvidence)
            {
                ++DeferredTargets;
                continue;
            }
            const auto BlockOwner =
                AnalyzerOwnedCodeBlocks.find(Target);
            const auto InstructionOwner =
                AnalyzerInstructionOwnerByAddress.find(Target);
            if(BlockOwner != AnalyzerOwnedCodeBlocks.end()
               && InstructionOwner
                      != AnalyzerInstructionOwnerByAddress.end()
               && BlockOwner->second.second != InstructionOwner->second)
            {
                AddExactTargetPreflightFailure(
                    AtomicStage::Function, AtomicFailureClass::MissingOwner,
                    Target, 0, Target, Target, Target,
                    BlockOwner->second.second, 3);
                ++DeferredTargets;
                continue;
            }
            if(BlockOwner != AnalyzerOwnedCodeBlocks.end())
                Owner = BlockOwner->second.second;
            else if(InstructionOwner
                    != AnalyzerInstructionOwnerByAddress.end())
                Owner = InstructionOwner->second;
            if(Coverage.Code == 0 && !Owner && !ExactExpressionTarget)
            {
                ++DeferredTargets;
                continue;
            }
        }
        else if(PcRelativeDataTarget)
        {
            if(Coverage.Data == 1)
            {
                Kind = BlockKind::Data;
                RequirePositive = true;
                RequireCovered = true;
            }
            else if(Coverage.Data == 0 && Coverage.Code == 1
                    && Coverage.ExactCode == 1)
            {
                const auto ExactBlocks = BlocksAtByIntervalKind.find(
                    std::make_tuple(IntervalId, Target, BlockKind::Code));
                const size_t Matches = ExactBlocks == BlocksAtByIntervalKind.end()
                    ? 0 : ExactBlocks->second.size();
                if(Matches == 1)
                {
                    const BlockSpan &Block = PlannerBlocks[
                        ExactBlocks->second.front()];
                    if(Block.Begin < Block.End)
                        DataRetypeEnd = Block.End;
                }
                if(Matches != 1 || !DataRetypeEnd)
                {
                    ++DeferredTargets;
                    continue;
                }
                Kind = BlockKind::Data;
                RequirePositive = true;
                RequireCovered = true;
            }
            else
            {
                ++DeferredTargets;
                continue;
            }
        }
        else if(Coverage.Data == 1)
        {
            Kind = BlockKind::Data;
            RequirePositive = true;
            RequireCovered = true;
        }
        else if(Coverage.Data == 0 && Coverage.Code == 1
                && Coverage.ExactCode == 1)
        {
            Kind = BlockKind::Code;
            RequirePositive = true;
            RequireCovered = true;
        }
        else if(Coverage.Data != 0 || Coverage.Code != 0)
        {
            ++DeferredTargets;
            continue;
        }
        const StableId AnchorId = NextRequestId++;
        PlannerAnchors.push_back(
            {IntervalId, AnchorId, Target, Kind, RequirePositive,
             RequireCovered, Owner.has_value(), Owner.value_or(0), false, 0});
        TargetByAnchorId.emplace(AnchorId, Target);
        if(Kind == BlockKind::Code && InstructionSize)
        {
            if(Target > std::numeric_limits<uint64_t>::max()
                            - *InstructionSize)
            {
                AddExactTargetPreflightFailure(
                    AtomicStage::Geometry,
                    AtomicFailureClass::GeometryPreparationFailure,
                    AnchorId, 0, Target, Target, Target, Owner.value_or(0),
                    4);
                continue;
            }
            PlannerCarves.push_back(
                {IntervalId, NextRequestId++, Target,
                 Target + *InstructionSize, BlockKind::Data, false});
        }
        else if(Kind == BlockKind::Data && DataRetypeEnd)
            PlannerCarves.push_back(
                {IntervalId, NextRequestId++, Target, *DataRetypeEnd,
                 BlockKind::Code, true});
    }
    if(hasStrictlyOverlappingCarves(PlannerCarves))
        AddExactTargetPreflightFailure(
            AtomicStage::Geometry,
            AtomicFailureClass::GeometryPreparationFailure,
            0, 0, 0, 0, 0, 0, 5);

    std::vector<SymbolDescriptor> PlannerSymbols;
    std::map<StableId, SymbolDescriptor> SymbolDescriptorByStableId;
    std::map<StableId, gtirb::Symbol *> SymbolsByStableId;
    struct ZeroSymbolSnapshot
    {
        gtirb::Symbol *Symbol;
        size_t ZeroBlock;
        uint64_t EffectiveAddress;
        bool AtEnd;
    };
    std::vector<ZeroSymbolSnapshot> ZeroSymbols;
    std::map<size_t, std::vector<size_t>> ZeroSymbolsByBlock;
    StableId NextSymbolId = 1;
    size_t IntegrationSymbolBlockLookups = 0;
    for(gtirb::Symbol &Symbol : Module.symbols())
    {
        gtirb::Node *Referent = nullptr;
        if(auto *Code = Symbol.getReferent<gtirb::CodeBlock>())
            Referent = Code;
        else if(auto *Data = Symbol.getReferent<gtirb::DataBlock>())
            Referent = Data;
        if(!Referent || !Symbol.getAddress())
            continue;
        auto BlockId = StableIdByBlock.find(Referent->getUUID());
        if(BlockId == StableIdByBlock.end())
        {
            if(auto Zero = ZeroBlockIndex.find(Referent->getUUID());
               Zero != ZeroBlockIndex.end())
            {
                ZeroSymbolsByBlock[Zero->second].push_back(
                    ZeroSymbols.size());
                ZeroSymbols.push_back(
                    {&Symbol, Zero->second,
                     static_cast<uint64_t>(*Symbol.getAddress()),
                     Symbol.getAtEnd()});
            }
            continue;
        }
        ++IntegrationSymbolBlockLookups;
        auto BlockIndex = PlannerBlockIndex.find(BlockId->second);
        if(BlockIndex == PlannerBlockIndex.end())
            continue;
        const BlockSpan &Block = PlannerBlocks[BlockIndex->second];
        const StableId SymbolId = NextSymbolId++;
        SymbolsByStableId.emplace(SymbolId, &Symbol);
        PlannerSymbols.push_back(
            {SymbolId, Block.IntervalId, Block.BlockId,
             static_cast<uint64_t>(*Symbol.getAddress()), Block.Kind,
             Symbol.getAtEnd()});
        SymbolDescriptorByStableId.emplace(
            SymbolId, PlannerSymbols.back());
    }
    if(IntegrationSymbolBlockLookups != PlannerSymbols.size())
        throw std::runtime_error(
            "exact-target symbol/block index lookup count mismatch");

    std::map<StableId, StableId> FallbackSymbolByAnchorId;
    ExactTargetPlan GeometryPlan = planExactTargets(
        PlannerIntervals, PlannerBlocks, PlannerAnchors, PlannerCarves,
        PlannerSymbols);
    PlannerCounters TotalBatchCounters{};
    accumulatePlannerCounters(
        TotalBatchCounters, GeometryPlan.Counters);
    size_t PlannerPasses = 1;
    if(!GeometryPlan.Accepted)
    {
        std::set<StableId> MissingSymbols;
        for(const Failure &Failure : GeometryPlan.Failures)
            if(Failure.Class == FailureClass::MissingSymbolPartition)
                MissingSymbols.insert(Failure.ItemId);
        if(!MissingSymbols.empty())
        {
            std::vector<SymbolDescriptor> RetainedSymbols;
            for(const SymbolDescriptor &Symbol : PlannerSymbols)
            {
                if(MissingSymbols.count(Symbol.SymbolId) == 0)
                {
                    RetainedSymbols.push_back(Symbol);
                    continue;
                }
                const StableId AnchorId = NextRequestId++;
                PlannerAnchors.push_back(
                    {Symbol.IntervalId, AnchorId,
                     Symbol.EffectiveAddress, Symbol.PreferredKind, false,
                     false, false, 0, false, 0, true});
                FallbackSymbolByAnchorId.emplace(
                    AnchorId, Symbol.SymbolId);
            }
            PlannerSymbols = std::move(RetainedSymbols);
            GeometryPlan = planExactTargets(
                PlannerIntervals, PlannerBlocks, PlannerAnchors,
                PlannerCarves, PlannerSymbols);
            accumulatePlannerCounters(
                TotalBatchCounters, GeometryPlan.Counters);
            ++PlannerPasses;
        }
    }
    if(!GeometryPlan.Accepted)
    {
        const auto FailureName = [](FailureClass Class) {
            switch(Class)
            {
            case FailureClass::InvalidInterval: return "invalid_interval";
            case FailureClass::DuplicateInterval: return "duplicate_interval";
            case FailureClass::InvalidBlock: return "invalid_block";
            case FailureClass::UnknownBlockInterval: return "unknown_block_interval";
            case FailureClass::InvalidAnchor: return "invalid_anchor";
            case FailureClass::UnknownAnchorInterval: return "unknown_anchor_interval";
            case FailureClass::ConflictingAnchorOwner: return "conflicting_anchor_owner";
            case FailureClass::ConflictingDecodeMode: return "conflicting_decode_mode";
            case FailureClass::InvalidCarve: return "invalid_carve";
            case FailureClass::UnknownCarveInterval: return "unknown_carve_interval";
            case FailureClass::UncoveredCarve: return "uncovered_carve";
            case FailureClass::UncoveredAnchor: return "uncovered_anchor";
            case FailureClass::MissingPositiveAnchor: return "missing_positive_anchor";
            case FailureClass::AmbiguousAnchor: return "ambiguous_anchor";
            case FailureClass::UnknownSymbolBlock: return "unknown_symbol_block";
            case FailureClass::InvalidSymbolAddress: return "invalid_symbol_address";
            case FailureClass::MissingSymbolPartition: return "missing_symbol_partition";
            case FailureClass::AmbiguousSymbolPartition: return "ambiguous_symbol_partition";
            }
            return "unknown";
        };
        std::map<StableId, AnchorRequest> AnchorById;
        for(const AnchorRequest &Anchor : PlannerAnchors)
            AnchorById.emplace(Anchor.AnchorId, Anchor);
        std::map<StableId, CarveRequest> CarveById;
        for(const CarveRequest &Carve : PlannerCarves)
            CarveById.emplace(Carve.CarveId, Carve);
        const char *LedgerVariable =
            std::getenv("DDISASM_EXACT_TARGET_BATCH_LEDGER");
        const std::filesystem::path LedgerPath =
            LedgerVariable && *LedgerVariable
            ? std::filesystem::path(LedgerVariable)
            : std::filesystem::path("exact_target_batch_failures.tmp.tsv");
        std::ofstream Ledger(
            LedgerPath, std::ios::binary | std::ios::trunc);
        if(!Ledger)
            throw std::runtime_error(
                "cannot open exact-target batch failure ledger");
        Ledger << "failure_class\tinterval\titem\tother\tbegin\tend"
                  "\trequest_kind\ttarget\trequire_positive"
                  "\trequire_covered\towner\tremove_kind"
                  "\tsource_blocks\treason\n";
        for(const Failure &Failure : GeometryPlan.Failures)
        {
            auto Anchor = AnchorById.find(Failure.ItemId);
            auto Carve = CarveById.find(Failure.ItemId);
            std::ostringstream Sources;
            bool First = true;
            for(const BlockSpan &Block : PlannerBlocks)
            {
                if(Block.IntervalId != Failure.IntervalId
                   || !(Block.Begin <= Failure.Begin
                        && Failure.Begin <= Block.End))
                    continue;
                if(!First)
                    Sources << ';';
                First = false;
                Sources << Block.BlockId << ":0x" << std::hex
                        << Block.Begin << "-0x" << Block.End << ':'
                        << (Block.Kind == BlockKind::Code ? "code" : "data")
                        << std::dec;
            }
            std::string Reason = FailureName(Failure.Class);
            if(Failure.Class == FailureClass::UncoveredAnchor)
                Reason = "no surviving requested-kind partition covers anchor";
            else if(Failure.Class == FailureClass::MissingPositiveAnchor)
                Reason = "no positive requested-kind partition or opposite-kind carve extent";
            Ledger << FailureName(Failure.Class) << '\t'
                   << Failure.IntervalId << '\t' << Failure.ItemId << '\t'
                   << Failure.OtherId << "\t0x" << std::hex
                   << Failure.Begin << "\t0x" << Failure.End << std::dec
                   << '\t';
            if(Anchor != AnchorById.end())
            {
                Ledger << "anchor:"
                       << (Anchor->second.RequestedKind == BlockKind::Code
                               ? "code" : "data")
                       << "\t0x" << std::hex << Anchor->second.Address
                       << std::dec << '\t' << Anchor->second.RequirePositive
                       << '\t' << Anchor->second.RequireCovered << '\t';
                if(Anchor->second.HasOwner)
                    Ledger << "0x" << std::hex << Anchor->second.OwnerId
                           << std::dec;
                Ledger << '\t';
            }
            else if(Carve != CarveById.end())
            {
                Ledger << "carve\t0x" << std::hex
                       << Carve->second.Begin << std::dec << "\t0\t"
                       << Carve->second.RequireCovered << "\tnone\t"
                       << (Carve->second.RemoveKind == BlockKind::Code
                               ? "code" : "data");
            }
            else
                Ledger << "unknown\tnone\t0\t0\tnone\tnone";
            Ledger << '\t' << Sources.str() << '\t' << Reason << '\n';
        }
        if(!Ledger)
            throw std::runtime_error(
                "failed writing exact-target batch failure ledger");
        std::ostringstream Message;
        Message << "exact-target batch preflight failures="
                << GeometryPlan.Failures.size();
        std::map<FailureClass, size_t> Counts;
        for(const Failure &Failure : GeometryPlan.Failures)
            ++Counts[Failure.Class];
        for(const auto &[Class, Count] : Counts)
            Message << " class" << static_cast<unsigned>(Class)
                    << '=' << Count;
        Message << " ledger=" << LedgerPath.string();
        throw std::runtime_error(Message.str());
    }
    std::set<uint64_t> InferredFunctionEntries;
    if(auto *Functions = Program.getRelation(
           "function_inference.function_entry_name"))
    {
        for(auto &Tuple : *Functions)
        {
            gtirb::Addr Entry;
            std::string Name;
            Tuple >> Entry >> Name;
            (void)Name;
            InferredFunctionEntries.insert(
                static_cast<uint64_t>(Entry));
        }
    }
    auto NeedsExactOwnerHandoff = [&](const PartitionDescriptor &Partition) {
        if(Partition.Kind != BlockKind::Code || !Partition.HasOwner)
            return false;
        auto Existing = AnalyzerOwnedCodeBlocks.find(Partition.Begin);
        return Partition.Action != PartitionAction::Keep
            || Existing == AnalyzerOwnedCodeBlocks.end()
            || Existing->second.first != Partition.End - Partition.Begin
            || Existing->second.second != Partition.OwnerId;
    };
    std::set<uint64_t> AnalyzerInstructionOwnerFunctions;
    for(const auto &[Address, Owner] : AnalyzerInstructionOwnerByAddress)
    {
        (void)Address;
        AnalyzerInstructionOwnerFunctions.insert(Owner);
    }
    std::map<uint64_t, std::pair<uint64_t, uint64_t>>
        AnalyzerSelfOwnedEntrySizes;
    for(const auto &[Entry, BlockEvidence] : AnalyzerOwnedCodeBlocks)
    {
        const auto InstructionEvidence =
            AnalyzerInstructionSpanByAddress.find(Entry);
        if(BlockEvidence.second != Entry
           || InstructionEvidence
                  == AnalyzerInstructionSpanByAddress.end()
           || InstructionEvidence->second.second != Entry
           || InstructionEvidence->second.first == 0
           || BlockEvidence.first == 0
           || InstructionEvidence->second.first > BlockEvidence.first)
            continue;
        AnalyzerSelfOwnedEntrySizes.emplace(
            Entry,
            std::make_pair(BlockEvidence.first,
                           InstructionEvidence->second.first));
    }
    std::map<uint64_t, std::vector<size_t>> PositiveEntryPartitions;
    for(size_t Index = 0; Index < GeometryPlan.Partitions.size(); ++Index)
    {
        const PartitionDescriptor &Partition =
            GeometryPlan.Partitions[Index];
        if(Partition.Kind == BlockKind::Code
           && Partition.Begin < Partition.End)
            PositiveEntryPartitions[Partition.Begin].push_back(Index);
    }
    struct OwnerGap
    {
        size_t PartitionIndex;
        bool AnalyzerFunction;
        bool CodeOwner;
        bool InstructionOwner;
        uint64_t EntryBlockSize;
        uint64_t EntryInstructionSize;
        size_t PositiveEntries;
        bool Producible;
    };
    std::vector<OwnerGap> OwnerGaps;
    std::set<uint64_t> PlannedAnalyzerFunctions;
    size_t UnresolvedOwnerGaps = 0;
    for(size_t Index = 0; Index < GeometryPlan.Partitions.size(); ++Index)
    {
        const PartitionDescriptor &Partition =
            GeometryPlan.Partitions[Index];
        if(!NeedsExactOwnerHandoff(Partition)
           || InferredFunctionEntries.count(Partition.OwnerId) != 0)
            continue;
        const bool AnalyzerFunction =
            AnalyzerFunctionEntries.count(Partition.OwnerId) != 0;
        const bool CodeOwner =
            AnalyzerCodeOwnerFunctions.count(Partition.OwnerId) != 0;
        const bool InstructionOwner =
            AnalyzerInstructionOwnerFunctions.count(Partition.OwnerId) != 0;
        const auto SelfOwned =
            AnalyzerSelfOwnedEntrySizes.find(Partition.OwnerId);
        const uint64_t EntryBlockSize =
            SelfOwned == AnalyzerSelfOwnedEntrySizes.end()
            ? 0 : SelfOwned->second.first;
        const uint64_t EntryInstructionSize =
            SelfOwned == AnalyzerSelfOwnedEntrySizes.end()
            ? 0 : SelfOwned->second.second;
        const size_t PositiveEntries =
            PositiveEntryPartitions[Partition.OwnerId].size();
        const bool Producible =
            AnalyzerFunction && SelfOwned != AnalyzerSelfOwnedEntrySizes.end()
            && PositiveEntries == 1;
        OwnerGaps.push_back(
            {Index, AnalyzerFunction, CodeOwner, InstructionOwner,
             EntryBlockSize, EntryInstructionSize, PositiveEntries,
             Producible});
        if(Producible)
            PlannedAnalyzerFunctions.insert(Partition.OwnerId);
        else
        {
            ++UnresolvedOwnerGaps;
            AddExactTargetPreflightFailure(
                AtomicStage::Function, AtomicFailureClass::MissingOwner,
                Index, Partition.Begin, Partition.OwnerId,
                Partition.Begin, Partition.End, Partition.OwnerId, 17);
        }
    }
    size_t RequiredAnalyzerFunctionFailures = 0;
    for(uint64_t Entry : RequiredAnalyzerFunctionEntries)
    {
        if(InferredFunctionEntries.count(Entry) != 0
           || PlannedAnalyzerFunctions.count(Entry) != 0)
            continue;
        const auto SelfOwned = AnalyzerSelfOwnedEntrySizes.find(Entry);
        const size_t PositiveEntries = PositiveEntryPartitions[Entry].size();
        if(SelfOwned != AnalyzerSelfOwnedEntrySizes.end()
           && PositiveEntries == 1)
        {
            PlannedAnalyzerFunctions.insert(Entry);
            continue;
        }
        ++RequiredAnalyzerFunctionFailures;
        ++UnresolvedOwnerGaps;
        AddExactTargetPreflightFailure(
            AtomicStage::Function, AtomicFailureClass::MissingOwner,
            Entry, Entry, Entry, Entry, Entry, Entry, 37);
    }
    const char *OwnerLedgerVariable =
        std::getenv("DDISASM_EXACT_TARGET_OWNER_LEDGER");
    const std::filesystem::path OwnerLedgerPath =
        OwnerLedgerVariable && *OwnerLedgerVariable
        ? std::filesystem::path(OwnerLedgerVariable)
        : std::filesystem::path("exact_target_owner_failures.tmp.tsv");
    {
        std::ofstream Ledger(
            OwnerLedgerPath, std::ios::binary | std::ios::trunc);
        if(!Ledger)
            throw std::runtime_error(
                "cannot open exact-target owner ledger");
        Ledger << "begin\tend\towner\taction\tprimary_source"
                  "\tsource_blocks\tinferred_function"
                  "\tanalyzer_function\tcode_owner_evidence"
                  "\tinstruction_owner_evidence\tentry_block_size"
                  "\tentry_instruction_size\tpositive_entries"
                  "\tresolution\n";
        for(const OwnerGap &Gap : OwnerGaps)
        {
            const PartitionDescriptor &Partition =
                GeometryPlan.Partitions[Gap.PartitionIndex];
            std::ostringstream Sources;
            bool First = true;
            for(size_t Source = Partition.SourceBegin;
                Source < Partition.SourceBegin + Partition.SourceCount;
                ++Source)
            {
                if(!First)
                    Sources << ';';
                First = false;
                Sources << GeometryPlan.Sources[Source].SourceBlockId;
            }
            Ledger << "0x" << std::hex << Partition.Begin << "\t0x"
                   << Partition.End << "\t0x" << Partition.OwnerId
                   << std::dec << '\t'
                   << (Partition.Action == PartitionAction::Keep
                           ? "keep" : "create")
                   << '\t' << Partition.PrimarySourceBlockId << '\t'
                   << Sources.str() << "\t0\t" << Gap.AnalyzerFunction
                   << '\t' << Gap.CodeOwner << '\t'
                   << Gap.InstructionOwner << '\t' << Gap.EntryBlockSize
                   << '\t' << Gap.EntryInstructionSize << '\t'
                   << Gap.PositiveEntries << '\t'
                   << (Gap.Producible ? "synthesize" : "unresolved")
                   << '\n';
        }
        if(!Ledger)
            throw std::runtime_error(
                "failed writing exact-target owner ledger");
    }
    std::cerr << "INFO: exact-target owner preflight gaps="
              << OwnerGaps.size() << " synthesized_functions="
              << PlannedAnalyzerFunctions.size() << " unresolved="
              << UnresolvedOwnerGaps << " required_function_failures="
              << RequiredAnalyzerFunctionFailures << " ledger="
              << OwnerLedgerPath.string() << '\n';
    for(const AnchorBindingDescriptor &Binding :
        GeometryPlan.AnchorBindings)
    {
        auto Fallback = FallbackSymbolByAnchorId.find(Binding.AnchorId);
        if(Fallback == FallbackSymbolByAnchorId.end())
            continue;
        const SymbolDescriptor &Symbol =
            SymbolDescriptorByStableId.at(Fallback->second);
        const PartitionDescriptor &Partition =
            GeometryPlan.Partitions.at(Binding.PartitionIndex);
        const bool Exact = Symbol.AtEnd
            ? Partition.End == Symbol.EffectiveAddress
            : Partition.Begin == Symbol.EffectiveAddress;
        if(!Exact)
            AddExactTargetPreflightFailure(
                AtomicStage::Symbol, AtomicFailureClass::FallbackMismatch,
                Binding.AnchorId, 0, Symbol.EffectiveAddress,
                Partition.Begin, Partition.End, 0, 6);
    }
    if(ClassificationBlockVisits > PlannerBlocks.size()
       || TotalBatchCounters.BlockVisits
              > 2 * PlannerBlocks.size()
       || PlannerPasses > 2
       || ClassificationTargetVisits > TargetIntervals.size())
        throw std::runtime_error(
            "exact-target batch linear-sweep counter gate failed");
    std::map<StableId, size_t> AnchorBindingCounts;
    for(const AnchorBindingDescriptor &Binding :
        GeometryPlan.AnchorBindings)
        ++AnchorBindingCounts[Binding.AnchorId];
    for(const auto &[AnchorId, Target] : TargetByAnchorId)
    {
        (void)Target;
        if(AnchorBindingCounts[AnchorId] != 1)
            AddExactTargetPreflightFailure(
                AtomicStage::Geometry,
                AtomicFailureClass::GeometryPreparationFailure,
                AnchorId, 0, Target, Target, Target, 0, 7);
    }

    using ZeroKey = std::tuple<StableId, BlockKind, uint64_t>;
    std::map<ZeroKey, std::vector<size_t>> PositivePartitionsAt;
    std::map<ZeroKey, std::vector<size_t>> ZeroPartitionsAt;
    std::map<ZeroKey, std::vector<size_t>> PartitionsEndingAt;
    for(size_t Index = 0; Index < GeometryPlan.Partitions.size(); ++Index)
    {
        const PartitionDescriptor &Partition =
            GeometryPlan.Partitions[Index];
        if(Partition.Begin == Partition.End)
            ZeroPartitionsAt[
                {Partition.IntervalId, Partition.Kind, Partition.Begin}]
                .push_back(Index);
        else
        {
            PositivePartitionsAt[
                {Partition.IntervalId, Partition.Kind, Partition.Begin}]
                .push_back(Index);
            PartitionsEndingAt[
                {Partition.IntervalId, Partition.Kind, Partition.End}]
                .push_back(Index);
        }
    }
    std::map<size_t, size_t> ReusedZeroPartition;
    std::map<size_t, size_t> ZeroSymbolPartition;
    std::set<size_t> ZeroBlocksToRemove;
    size_t ZeroSymbolVisits = 0;
    std::map<ZeroKey, std::vector<size_t>> ExistingZerosAt;
    for(size_t Index = 0; Index < ZeroBlocks.size(); ++Index)
    {
        const ZeroBlockSnapshot &Zero = ZeroBlocks[Index];
        ExistingZerosAt[{Zero.IntervalId, Zero.Kind, Zero.Address}]
            .push_back(Index);
    }
    for(auto &[Key, Existing] : ExistingZerosAt)
    {
        std::sort(Existing.begin(), Existing.end(),
                  [&](size_t Left, size_t Right) {
                      return ZeroBlocks[Left].Block->getUUID()
                           < ZeroBlocks[Right].Block->getUUID();
                  });
        const auto ZeroOutput = ZeroPartitionsAt.find(Key);
        const auto PositiveOutput = PositivePartitionsAt.find(Key);
        if(ZeroOutput != ZeroPartitionsAt.end()
           && ZeroOutput->second.size() != 1)
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Geometry,
                AtomicFailureClass::ZeroPositiveAmbiguity,
                0, 0, std::get<2>(Key), std::get<2>(Key),
                std::get<2>(Key), 0, 8);
            continue;
        }
        if(PositiveOutput != PositivePartitionsAt.end()
           && PositiveOutput->second.size() != 1)
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Geometry,
                AtomicFailureClass::ZeroPositiveAmbiguity,
                0, 0, std::get<2>(Key), std::get<2>(Key),
                std::get<2>(Key), 0, 9);
            continue;
        }
        std::optional<size_t> BeginReplacement;
        if(ZeroOutput != ZeroPartitionsAt.end())
        {
            BeginReplacement = ZeroOutput->second.front();
            ReusedZeroPartition.emplace(*BeginReplacement, Existing.front());
        }
        else if(PositiveOutput != PositivePartitionsAt.end())
            BeginReplacement = PositiveOutput->second.front();
        if(!BeginReplacement)
            continue;
        for(size_t ExistingIndex : Existing)
        {
            const bool IsRetained = ZeroOutput != ZeroPartitionsAt.end()
                && ExistingIndex == Existing.front();
            if(!IsRetained)
                ZeroBlocksToRemove.insert(ExistingIndex);
            auto Symbols = ZeroSymbolsByBlock.find(ExistingIndex);
            if(Symbols == ZeroSymbolsByBlock.end())
                continue;
            for(size_t SymbolIndex : Symbols->second)
            {
                ++ZeroSymbolVisits;
                const ZeroSymbolSnapshot &Symbol = ZeroSymbols[SymbolIndex];
                if(IsRetained)
                    continue;
                size_t Replacement = *BeginReplacement;
                if(Symbol.AtEnd
                   && GeometryPlan.Partitions[Replacement].End
                          != Symbol.EffectiveAddress)
                {
                    auto End = PartitionsEndingAt.find(
                        {ZeroBlocks[ExistingIndex].IntervalId,
                         ZeroBlocks[ExistingIndex].Kind,
                         Symbol.EffectiveAddress});
                    if(End == PartitionsEndingAt.end()
                       || End->second.size() != 1)
                    {
                        AddExactTargetPreflightFailure(
                            AtomicStage::Symbol,
                            AtomicFailureClass::AtEndDestinationMissing,
                            SymbolIndex, 0, Symbol.EffectiveAddress,
                            Symbol.EffectiveAddress,
                            Symbol.EffectiveAddress, 0, 10);
                        continue;
                    }
                    Replacement = End->second.front();
                }
                ZeroSymbolPartition.emplace(SymbolIndex, Replacement);
            }
        }
    }
    if(ZeroSymbolVisits > ZeroSymbols.size())
        throw std::runtime_error(
            "exact-target zero-symbol linear visit gate failed");

    std::map<uint64_t, gtirb::Node *> PlannedExactTargetBlocks;
    std::vector<gtirb::Node *> PartitionBlocks(
        GeometryPlan.Partitions.size(), nullptr);
    struct PreparedGeometryPartition
    {
        const PartitionDescriptor *Descriptor;
        gtirb::ByteInterval *Interval;
        gtirb::Node *Reuse;
        bool ReusedZero;
        std::optional<std::string> Encoding;
    };
    struct PreparedGeometryRemoval
    {
        gtirb::Node *Node;
        gtirb::ByteInterval *Interval;
    };
    struct PreparedGeometryBinding
    {
        gtirb::Symbol *Symbol;
        size_t PartitionIndex;
        bool AtEnd;
    };
    struct PreparedTargetBinding
    {
        uint64_t Target;
        size_t PartitionIndex;
    };
    std::vector<PreparedGeometryPartition> PreparedGeometryPartitions;
    std::vector<PreparedGeometryRemoval> PreparedGeometryRemovals;
    std::vector<PreparedGeometryBinding> PreparedGeometryBindings;
    std::vector<PreparedTargetBinding> PreparedTargetBindings;
    PreparedGeometryPartitions.reserve(GeometryPlan.Partitions.size());

    std::map<StableId, gtirb::ByteInterval *> IntervalByStableId;
    for(const IntervalSnapshot &Snapshot : AllIntervals)
        IntervalByStableId.emplace(Snapshot.Id, Snapshot.Interval);
    std::set<size_t> ReusedZeroPartitions;
    for(const auto &[PartitionIndex, ZeroIndex] : ReusedZeroPartition)
    {
        PartitionBlocks[PartitionIndex] = ZeroBlocks[ZeroIndex].Block;
        ReusedZeroPartitions.insert(PartitionIndex);
    }
    std::set<StableId> RetainedSources;
    for(size_t Index = 0; Index < GeometryPlan.Partitions.size(); ++Index)
    {
        const PartitionDescriptor &Partition = GeometryPlan.Partitions[Index];
        gtirb::Node *Reuse = PartitionBlocks[Index];
        auto Source = BlocksByStableId.find(Partition.PrimarySourceBlockId);
        if(Partition.Action == PartitionAction::Keep)
        {
            if(Source == BlocksByStableId.end())
                AddExactTargetPreflightFailure(
                    AtomicStage::Snapshot,
                    AtomicFailureClass::StaleSnapshot, Index,
                    Partition.PrimarySourceBlockId, Partition.Begin,
                    Partition.Begin, Partition.End, 0, 20);
            else
            {
                RetainedSources.insert(Partition.PrimarySourceBlockId);
                Reuse = Source->second;
            }
        }
        else if(!Reuse && Partition.PrimarySourceBlockId != 0
                && Partition.Begin == Partition.OriginalBlockBegin
                && Source != BlocksByStableId.end()
                && ((Partition.Kind == BlockKind::Code
                     && gtirb::dyn_cast<gtirb::CodeBlock>(Source->second))
                    || (Partition.Kind == BlockKind::Data
                        && gtirb::dyn_cast<gtirb::DataBlock>(Source->second)))
                && RetainedSources.insert(
                       Partition.PrimarySourceBlockId).second)
            Reuse = Source->second;

        auto Interval = IntervalByStableId.find(Partition.IntervalId);
        if(Interval == IntervalByStableId.end() || !Interval->second
           || !Interval->second->getAddress())
            AddExactTargetPreflightFailure(
                AtomicStage::Geometry,
                AtomicFailureClass::GeometryPreparationFailure, Index,
                Partition.IntervalId, Partition.Begin, Partition.Begin,
                Partition.End, 0, 21);
        std::optional<std::string> Encoding;
        if(Partition.HasEncoding)
        {
            auto Value = EncodingByStableId.find(Partition.EncodingId);
            if(Value == EncodingByStableId.end())
                AddExactTargetPreflightFailure(
                    AtomicStage::Geometry,
                    AtomicFailureClass::GeometryPreparationFailure, Index,
                    Partition.EncodingId, Partition.Begin, Partition.Begin,
                    Partition.End, 0, 22);
            else
                Encoding = Value->second;
        }
        PreparedGeometryPartitions.push_back(
            {&Partition,
             Interval == IntervalByStableId.end() ? nullptr : Interval->second,
             Reuse, ReusedZeroPartitions.count(Index) != 0,
             std::move(Encoding)});
        PartitionBlocks[Index] = Reuse;
    }
    for(const BlockSpan &Block : PlannerBlocks)
    {
        auto Node = BlocksByStableId.find(Block.BlockId);
        gtirb::Node *Raw =
            Node == BlocksByStableId.end() ? nullptr : Node->second;
        auto *Code = gtirb::dyn_cast_or_null<gtirb::CodeBlock>(Raw);
        auto *Data = gtirb::dyn_cast_or_null<gtirb::DataBlock>(Raw);
        const bool Matches = Code
            ? Code->getAddress()
                  && static_cast<uint64_t>(*Code->getAddress()) == Block.Begin
                  && Block.Begin + Code->getSize() == Block.End
            : Data && Data->getAddress()
                  && static_cast<uint64_t>(*Data->getAddress()) == Block.Begin
                  && Block.Begin + Data->getSize() == Block.End;
        if(!Matches)
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Snapshot,
                AtomicFailureClass::StaleSnapshot, Block.BlockId, 0,
                Block.Begin, Block.Begin, Block.End, 0, 23);
            continue;
        }
        if(RetainedSources.count(Block.BlockId) == 0)
            PreparedGeometryRemovals.push_back(
                {Raw, Code ? Code->getByteInterval() : Data->getByteInterval()});
    }
    for(size_t Index = 0; Index < ZeroBlocks.size(); ++Index)
    {
        const ZeroBlockSnapshot &Zero = ZeroBlocks[Index];
        auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Zero.Block);
        auto *Data = gtirb::dyn_cast<gtirb::DataBlock>(Zero.Block);
        const bool Matches = Code
            ? Code->getAddress() && Code->getSize() == 0
                  && static_cast<uint64_t>(*Code->getAddress()) == Zero.Address
            : Data && Data->getAddress() && Data->getSize() == 0
                  && static_cast<uint64_t>(*Data->getAddress()) == Zero.Address;
        if(!Matches)
            AddExactTargetPreflightFailure(
                AtomicStage::Snapshot,
                AtomicFailureClass::StaleSnapshot, Index, 0,
                Zero.Address, Zero.Address, Zero.Address, 0, 24);
    }
    for(const SymbolBindingDescriptor &Binding : GeometryPlan.SymbolBindings)
    {
        auto Symbol = SymbolsByStableId.find(Binding.SymbolId);
        if(Symbol == SymbolsByStableId.end()
           || Binding.PartitionIndex >= GeometryPlan.Partitions.size())
            AddExactTargetPreflightFailure(
                AtomicStage::Symbol,
                AtomicFailureClass::SymbolPreparationFailure,
                Binding.SymbolId, Binding.PartitionIndex,
                Binding.EffectiveAddress, Binding.EffectiveAddress,
                Binding.EffectiveAddress, 0, 25);
        else
            PreparedGeometryBindings.push_back(
                {Symbol->second, Binding.PartitionIndex, Binding.AtEnd});
    }
    for(const auto &[SymbolIndex, PartitionIndex] : ZeroSymbolPartition)
    {
        if(SymbolIndex >= ZeroSymbols.size()
           || PartitionIndex >= GeometryPlan.Partitions.size())
            AddExactTargetPreflightFailure(
                AtomicStage::Symbol,
                AtomicFailureClass::AtEndDestinationMissing, SymbolIndex,
                PartitionIndex, 0, 0, 0, 0, 26);
        else
            PreparedGeometryBindings.push_back(
                {ZeroSymbols[SymbolIndex].Symbol, PartitionIndex,
                 ZeroSymbols[SymbolIndex].AtEnd});
    }
    for(const AnchorBindingDescriptor &Binding : GeometryPlan.AnchorBindings)
    {
        if(auto Fallback = FallbackSymbolByAnchorId.find(Binding.AnchorId);
           Fallback != FallbackSymbolByAnchorId.end())
        {
            auto Symbol = SymbolsByStableId.find(Fallback->second);
            auto Descriptor = SymbolDescriptorByStableId.find(Fallback->second);
            if(Symbol == SymbolsByStableId.end()
               || Descriptor == SymbolDescriptorByStableId.end())
                AddExactTargetPreflightFailure(
                    AtomicStage::Symbol,
                    AtomicFailureClass::FallbackMismatch, Binding.AnchorId,
                    Fallback->second, 0, 0, 0, 0, 27);
            else
                PreparedGeometryBindings.push_back(
                    {Symbol->second, Binding.PartitionIndex,
                     Descriptor->second.AtEnd});
        }
        if(auto Target = TargetByAnchorId.find(Binding.AnchorId);
           Target != TargetByAnchorId.end())
            PreparedTargetBindings.push_back(
                {Target->second, Binding.PartitionIndex});
    }

    auto PublishExactTargetGeometry = [&]() noexcept {
        for(const PreparedGeometryRemoval &Removal : PreparedGeometryRemovals)
        {
            if(BlockEncodings)
                BlockEncodings->erase(Removal.Node->getUUID());
            if(BlockAlignments)
                BlockAlignments->erase(Removal.Node->getUUID());
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Removal.Node))
                Removal.Interval->removeBlock(Code);
            else
                Removal.Interval->removeBlock(
                    gtirb::dyn_cast<gtirb::DataBlock>(Removal.Node));
        }
        for(size_t Index = 0; Index < PreparedGeometryPartitions.size(); ++Index)
        {
            const PreparedGeometryPartition &Prepared =
                PreparedGeometryPartitions[Index];
            const PartitionDescriptor &Partition = *Prepared.Descriptor;
            gtirb::Node *Node = Prepared.Reuse;
            if(Node)
            {
                if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node))
                    Code->setSize(Partition.End - Partition.Begin);
                else
                    gtirb::dyn_cast<gtirb::DataBlock>(Node)->setSize(
                        Partition.End - Partition.Begin);
                if(Partition.Action != PartitionAction::Keep
                   && !Prepared.ReusedZero)
                {
                    if(BlockEncodings)
                        BlockEncodings->erase(Node->getUUID());
                    if(BlockAlignments)
                        BlockAlignments->erase(Node->getUUID());
                }
            }
            else if(Partition.Kind == BlockKind::Code)
                Node = Prepared.Interval->addBlock<gtirb::CodeBlock>(
                    Context,
                    Partition.Begin
                        - static_cast<uint64_t>(*Prepared.Interval->getAddress()),
                    Partition.End - Partition.Begin,
                    static_cast<gtirb::DecodeMode>(Partition.DecodeMode));
            else
                Node = Prepared.Interval->addBlock<gtirb::DataBlock>(
                    Context,
                    Partition.Begin
                        - static_cast<uint64_t>(*Prepared.Interval->getAddress()),
                    Partition.End - Partition.Begin);
            PartitionBlocks[Index] = Node;
            if(Partition.Action != PartitionAction::Keep
               && !Prepared.ReusedZero)
            {
                if(Prepared.Encoding && BlockEncodings)
                    (*BlockEncodings)[Node->getUUID()] = *Prepared.Encoding;
                if(Partition.HasAlignment && BlockAlignments)
                    (*BlockAlignments)[Node->getUUID()] = Partition.Alignment;
            }
            if(Partition.Kind == BlockKind::Code
               && Partition.OriginalBlockBegin < Partition.Begin)
                CodeSplits.emplace_back(
                    gtirb::Addr(Partition.OriginalBlockBegin),
                    gtirb::Addr(Partition.Begin));
            if(NeedsExactOwnerHandoff(Partition))
                AnalyzerOwnedBlocks.emplace_back(
                    gtirb::Addr(Partition.Begin),
                    gtirb::Addr(Partition.OwnerId));
        }
        for(const PreparedGeometryBinding &Binding : PreparedGeometryBindings)
        {
            gtirb::Node *Node = PartitionBlocks[Binding.PartitionIndex];
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node))
                Binding.Symbol->setReferent(Code);
            else
                Binding.Symbol->setReferent(
                    gtirb::dyn_cast<gtirb::DataBlock>(Node));
            Binding.Symbol->setAtEnd(Binding.AtEnd);
        }
        for(size_t ZeroIndex : ZeroBlocksToRemove)
        {
            gtirb::Node *Node = ZeroBlocks[ZeroIndex].Block;
            if(BlockEncodings)
                BlockEncodings->erase(Node->getUUID());
            if(BlockAlignments)
                BlockAlignments->erase(Node->getUUID());
            if(auto *Code = gtirb::dyn_cast<gtirb::CodeBlock>(Node))
                Code->getByteInterval()->removeBlock(Code);
            else if(auto *Data = gtirb::dyn_cast<gtirb::DataBlock>(Node))
                Data->getByteInterval()->removeBlock(Data);
        }
        for(const PreparedTargetBinding &Binding : PreparedTargetBindings)
            PlannedExactTargetBlocks[Binding.Target] =
                PartitionBlocks[Binding.PartitionIndex];
        std::sort(CodeSplits.begin(), CodeSplits.end());
        CodeSplits.erase(std::unique(CodeSplits.begin(), CodeSplits.end()),
                         CodeSplits.end());
        std::sort(AnalyzerOwnedBlocks.begin(), AnalyzerOwnedBlocks.end());
        AnalyzerOwnedBlocks.erase(
            std::unique(AnalyzerOwnedBlocks.begin(),
                        AnalyzerOwnedBlocks.end()),
            AnalyzerOwnedBlocks.end());
    };

    using TargetBlock =
        std::variant<std::monostate, gtirb::CodeBlock *, gtirb::DataBlock *>;
    auto EnsureTargetBlock = [&](uint64_t Target) -> TargetBlock {
        if(auto Planned = PlannedExactTargetBlocks.find(Target);
           Planned != PlannedExactTargetBlocks.end())
        {
            if(auto *Code =
                   gtirb::dyn_cast<gtirb::CodeBlock>(Planned->second))
                return Code;
            if(auto *Data =
                   gtirb::dyn_cast<gtirb::DataBlock>(Planned->second))
                return Data;
            return std::monostate{};
        }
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
        const bool PreferCode = IsExactAnalyzerCodeStart(Target);
        if(PreferCode && ExactCode && !AmbiguousExactCode)
            return ExactCode;
        if(!PreferCode && ExactData && !AmbiguousExactData)
            return ExactData;
        if(ExactCode && !AmbiguousExactCode && !ExactData)
            return ExactCode;
        if(!PreferCode && ExactData && !AmbiguousExactData && !ExactCode)
            return ExactData;
        if(PreferCode && !ExactCode && ExactData && !AmbiguousExactData)
            return std::monostate{};

        // Every permitted cut/carve was included in the immutable batch.
        // A target absent from its anchor map is deliberately unresolved;
        // never fall back to order-dependent geometry mutation here.
        return std::monostate{};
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
        if(PlannedExactTargetBlocks.count(Target) == 0)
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

    // Missing short-conditional targets are materialized by the unified
    // recoverAnalyzerX64PcRelativeOperands transaction.  Deferring them
    // keeps exact-target discovery read-only until its prepared commit.

    struct PendingExpression
    {
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
        gtirb::SymbolicExpression Expression;
        uint64_t Target;
        const gtirb::Symbol *NamingBase;
        int64_t NamingAddend;
        enum class Evidence
        {
            ImageRelative,
            ExistingAddend
        } Kind;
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
    std::vector<gtirb::Symbol *> ValidImageBaseSymbols;
    bool InvalidImageBaseSymbol = false;
    for(gtirb::Symbol &Symbol : Module.findSymbols("__ImageBase"))
    {
        const bool ExactAddress = Symbol.getAddress()
            && static_cast<uint64_t>(*Symbol.getAddress()) == ImageBase;
        const bool LinkerProxy = !Symbol.getAddress()
            && Symbol.getReferent<gtirb::ProxyBlock>() != nullptr;
        if(ExactAddress || LinkerProxy)
            ValidImageBaseSymbols.push_back(&Symbol);
        else
            InvalidImageBaseSymbol = true;
    }
    std::sort(
        ValidImageBaseSymbols.begin(), ValidImageBaseSymbols.end(),
        [](const gtirb::Symbol *Left, const gtirb::Symbol *Right) {
            return Left->getUUID() < Right->getUUID();
        });
    if(!InvalidImageBaseSymbol && !ValidImageBaseSymbols.empty())
        ImageBaseSymbol = ValidImageBaseSymbols.front();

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
            if(IsPcRelative)
                continue;

            // PE64 has no absolute one-byte relocation. Do not remove every
            // byte-sized expression: most are operands in alternate block
            // views. Repair only the two shapes which the final MASM data
            // representation actually exposes as `BYTE symbol`.
            bool InvalidNopByte = false;
            std::optional<std::pair<uint64_t, uint64_t>> EmbeddedRva;
            if(Size == 1 && !IsPcRelative)
            {
                const bool CoveredByDataBlock =
                    !Module.findDataBlocksOn(gtirb::Addr(Source)).empty();
                const bool CoveredByCodeBlock =
                    !Module.findCodeBlocksOn(gtirb::Addr(Source)).empty();
                if(!CoveredByDataBlock || CoveredByCodeBlock)
                    goto ExactTargetByteClassificationDone;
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
                    if(TargetIntervals.count(CandidateTarget) == 0)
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
        ExactTargetByteClassificationDone:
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

            const auto Resolved =
                ResolveSemanticTarget(Interval, Offset, Size, Expression);
            if(!Resolved)
                continue;
            const uint64_t Target = Resolved->Target;
            const gtirb::Symbol *NamingBase = Resolved->NamingBase;
            const int64_t NamingAddend = Resolved->NamingAddend;
            const PendingExpression::Evidence Kind = Resolved->ImageRelative
                ? PendingExpression::Evidence::ImageRelative
                : PendingExpression::Evidence::ExistingAddend;
            if(Target >= ImageBase && Target < ImageBase + 0x1000
               && TargetIntervals.count(Target) == 0)
            {
                ++HeaderRvas;
                continue;
            }

            switch(Kind)
            {
            case PendingExpression::Evidence::ImageRelative:
                ++ImageRelative;
                break;
            case PendingExpression::Evidence::ExistingAddend:
                ++ExistingAddends;
                break;
            }
            Pending.push_back(
                {&Interval, Offset, std::move(Expression), Target,
                 NamingBase, NamingAddend, Kind});
        }
    }

    std::set<uint64_t> PlannedTargets;
    for(const AnchorBindingDescriptor &Binding : GeometryPlan.AnchorBindings)
    {
        auto Target = TargetByAnchorId.find(Binding.AnchorId);
        if(Target != TargetByAnchorId.end())
            PlannedTargets.insert(Target->second);
    }
    std::set<uint64_t> PendingTargetAddresses;
    for(const PendingExpression &Item : Pending)
        PendingTargetAddresses.insert(Item.Target);
    for(const RecoveredRvaScalar &Item : RecoveredRvaScalars)
        PendingTargetAddresses.insert(Item.Target);
    std::set<uint64_t> MappedPendingTargets;
    for(uint64_t Target : PendingTargetAddresses)
        if(!Module.findByteIntervalsOn(gtirb::Addr(Target)).empty())
            MappedPendingTargets.insert(Target);
    std::set<uint64_t> PreparedAnchorTargets;
    std::set_intersection(
        MappedPendingTargets.begin(), MappedPendingTargets.end(),
        PlannedTargets.begin(), PlannedTargets.end(),
        std::inserter(PreparedAnchorTargets, PreparedAnchorTargets.end()));
    std::map<uint64_t, bool> InteriorAliasEligibility;
    for(const PendingExpression &Item : Pending)
    {
        if(MappedPendingTargets.count(Item.Target) == 0
           || PreparedAnchorTargets.count(Item.Target) != 0)
            continue;
        size_t CodeAt = 0, CodeOn = 0, DataAt = 0, DataOn = 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Item.Target)))
            CodeAt += Block.getSize() != 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Item.Target)))
            CodeOn += Block.getSize() != 0;
        for(const gtirb::DataBlock &Block :
            Module.findDataBlocksAt(gtirb::Addr(Item.Target)))
            DataAt += Block.getSize() != 0;
        for(const gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Item.Target)))
            DataOn += Block.getSize() != 0;
        const bool ExactAddressAlias = Item.NamingBase
            && Item.NamingAddend == 0 && !Item.NamingBase->getAtEnd()
            && Item.NamingBase->getAddress()
            && static_cast<uint64_t>(*Item.NamingBase->getAddress())
                   == Item.Target;
        const bool Eligible = ExactAddressAlias
            && !AnalyzerInstructionSize(Item.Target).has_value()
            && CodeAt == 0 && CodeOn == 1 && DataAt == 0 && DataOn == 0;
        auto [It, Inserted] =
            InteriorAliasEligibility.emplace(Item.Target, Eligible);
        if(!Inserted)
            It->second = It->second && Eligible;
    }
    std::set<uint64_t> PreparedInteriorAliasTargets;
    for(const auto &[Target, Eligible] : InteriorAliasEligibility)
        if(Eligible)
            PreparedInteriorAliasTargets.insert(Target);
    std::set<uint64_t> PreparedExpressionTargets = PreparedAnchorTargets;
    PreparedExpressionTargets.insert(
        PreparedInteriorAliasTargets.begin(),
        PreparedInteriorAliasTargets.end());
    if(MappedPendingTargets != PreparedExpressionTargets)
        for(uint64_t Target : MappedPendingTargets)
            if(PreparedExpressionTargets.count(Target) == 0)
                AddExactTargetPreflightFailure(
                    AtomicStage::Geometry,
                    AtomicFailureClass::GeometryPreparationFailure,
                    Target, 0, Target, Target, Target, 0, 36);
    std::cerr << "INFO: exact-target required/representation invariant mapped_required="
              << MappedPendingTargets.size() << " prepared_anchors="
              << PreparedAnchorTargets.size() << " prepared_interior_aliases="
              << PreparedInteriorAliasTargets.size() << " equal="
              << (MappedPendingTargets == PreparedExpressionTargets ? 1 : 0)
              << "\n";
    std::cerr << "INFO: exact-target stage sets batch="
              << BatchTargetAddresses.size() << " target_intervals="
              << TargetIntervals.size() << " planner_anchors="
              << PlannerAnchors.size() << " requested_targets="
              << TargetByAnchorId.size() << " anchor_bindings="
              << GeometryPlan.AnchorBindings.size() << " planned_targets="
              << PlannedTargets.size() << " required_minus_prepared="
              << (MappedPendingTargets.size() >= PreparedExpressionTargets.size()
                      ? MappedPendingTargets.size()
                            - PreparedExpressionTargets.size()
                      : 0)
              << "\n";
    std::set<std::pair<gtirb::UUID, uint64_t>> ExpressionEditKeys;
    std::vector<PendingExpression> ValidatedPending;
    std::map<std::string, uint64_t> ProposedSymbolNames;
    auto SymbolNameFor = [&](const gtirb::Symbol *BaseSymbol,
                             int64_t Addend) {
        std::string BaseName = BaseSymbol ? BaseSymbol->getName() : "$L";
        for(char &Character : BaseName)
        {
            const unsigned char Byte =
                static_cast<unsigned char>(Character);
            if(!std::isalnum(Byte) && Character != '_'
               && Character != '$' && Character != '?'
               && Character != '@')
                Character = '_';
        }
        const uint64_t Magnitude = Addend < 0
            ? uint64_t{0} - static_cast<uint64_t>(Addend)
            : static_cast<uint64_t>(Addend);
        std::ostringstream Name;
        Name << BaseName << "_off_" << (Addend < 0 ? 'm' : 'p')
             << std::hex << Magnitude;
        return Name.str();
    };
    auto PreflightSymbolName = [&](uint64_t Target,
                                   const gtirb::Symbol *Base,
                                   int64_t Addend) {
        if(Addend == 0 && ExactSymbols.count(Target) != 0)
            return true;
        const std::string Name = SymbolNameFor(Base, Addend);
        if(auto Existing = Module.findSymbols(Name); !Existing.empty())
        {
            for(const gtirb::Symbol &Symbol : Existing)
                if(!Symbol.getAddress()
                   || static_cast<uint64_t>(*Symbol.getAddress()) != Target)
                    return false;
            return true;
        }
        auto [It, Inserted] = ProposedSymbolNames.emplace(Name, Target);
        return Inserted || It->second == Target;
    };
    std::map<std::pair<gtirb::UUID, uint64_t>,
             std::pair<uint64_t, uint64_t>> PlannedExpressionTargets;
    size_t PreservedInteriorAliasExpressions = 0;
    for(PendingExpression &Item : Pending)
    {
        const gtirb::Offset Key(Item.Interval->getUUID(), Item.Offset);
        if(PlannedTargets.count(Item.Target) == 0)
        {
            if(PreparedInteriorAliasTargets.count(Item.Target) != 0)
            {
                ++PreservedInteriorAliasExpressions;
                continue;
            }
            ++Unresolved;
            const auto *Sac = std::get_if<gtirb::SymAddrConst>(
                &Item.Expression);
            const auto *Saa = std::get_if<gtirb::SymAddrAddr>(
                &Item.Expression);
            UnresolvedTargets.push_back(
                {static_cast<uint64_t>(*Item.Interval->getAddress())
                     + Item.Offset,
                 Item.Target, Sizes->at(Key),
                 Sac ? "SymAddrConst" : "SymAddrAddr",
                 Sac && Sac->Sym ? Sac->Sym->getName()
                     : Saa && Saa->Sym1 ? Saa->Sym1->getName() : "<null>",
                 Sac ? Sac->Offset : Saa ? Saa->Offset : 0});
            continue;
        }
        if(!ExpressionEditKeys.emplace(
               Item.Interval->getUUID(), Item.Offset).second)
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Expression,
                AtomicFailureClass::DuplicateDestination,
                Item.Offset, 0, Item.Target, Item.Offset, Item.Offset,
                0, 11);
            continue;
        }
        if(!PreflightSymbolName(
               Item.Target, Item.NamingBase, Item.NamingAddend))
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Symbol, AtomicFailureClass::SymbolCollision,
                Item.Offset, 0, Item.Target, Item.Offset, Item.Offset,
                0, 12);
            continue;
        }
        PlannedExpressionTargets.emplace(
            std::make_pair(Item.Interval->getUUID(), Item.Offset),
            std::make_pair(Item.Target, Sizes->at(Key)));
        ValidatedPending.push_back(std::move(Item));
    }
    Pending = std::move(ValidatedPending);
    std::set<std::pair<gtirb::UUID, uint64_t>> InvalidByteExpressionKeys;
    for(const auto &[Interval, Offset] : InvalidByteExpressions)
    {
        InvalidByteExpressionKeys.emplace(Interval->getUUID(), Offset);
        if(!ExpressionEditKeys.emplace(
               Interval->getUUID(), Offset).second)
            AddExactTargetPreflightFailure(
                AtomicStage::Expression,
                AtomicFailureClass::DuplicateDestination,
                Offset, 0, 0, Offset, Offset, 0, 13);
    }
    std::vector<RecoveredRvaScalar> ValidatedRecoveredRvas;
    std::set<std::pair<gtirb::UUID, uint64_t>> RecoveredSourceKeys;
    if(!RecoveredRvaScalars.empty() && !ImageBaseSymbol)
        AddExactTargetPreflightFailure(
            AtomicStage::Expression, AtomicFailureClass::MissingImageBase,
            0, 0, ImageBase, 0, 0, 0, 14);
    for(const RecoveredRvaScalar &Item : RecoveredRvaScalars)
    {
        if(PlannedTargets.count(Item.Target) == 0)
        {
            ++Unresolved;
            UnresolvedTargets.push_back(
                {static_cast<uint64_t>(*Item.Interval->getAddress())
                     + Item.ByteExpressionOffset,
                 Item.Target, 4, "RecoveredRva", "__ImageBase",
                 static_cast<int64_t>(Item.Target - ImageBase)});
            continue;
        }
        const std::pair<gtirb::UUID, uint64_t> SourceKey{
            Item.Interval->getUUID(), Item.ByteExpressionOffset};
        const std::pair<gtirb::UUID, uint64_t> DestinationKey{
            Item.Interval->getUUID(), Item.RvaOffset};
        const auto ExistingDestination =
            PlannedExpressionTargets.find(DestinationKey);
        const bool CoalescedWholeRva = DestinationKey != SourceKey
            && ExistingDestination != PlannedExpressionTargets.end()
            && ExistingDestination->second
                   == std::make_pair(Item.Target, uint64_t{4});
        if(CoalescedWholeRva)
        {
            if(ExpressionEditKeys.count(SourceKey) == 0)
            {
                ExpressionEditKeys.insert(SourceKey);
                InvalidByteExpressionKeys.insert(SourceKey);
                InvalidByteExpressions.emplace_back(
                    Item.Interval, Item.ByteExpressionOffset);
            }
            else if(InvalidByteExpressionKeys.count(SourceKey) == 0)
                AddExactTargetPreflightFailure(
                    AtomicStage::Expression,
                    AtomicFailureClass::DuplicateDestination,
                    Item.ByteExpressionOffset, 0, Item.Target,
                    Item.ByteExpressionOffset, Item.RvaOffset, 0, 15);
            continue;
        }
        const bool SourceConflict = ExpressionEditKeys.count(SourceKey) != 0
            && InvalidByteExpressionKeys.count(SourceKey) == 0;
        const bool DestinationConflict = DestinationKey != SourceKey
            && ExpressionEditKeys.count(DestinationKey) != 0;
        const bool KeyConflict = SourceConflict || DestinationConflict;
        if(KeyConflict)
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Expression,
                AtomicFailureClass::DuplicateDestination,
                Item.ByteExpressionOffset, 0, Item.Target,
                Item.ByteExpressionOffset, Item.RvaOffset, 0, 15);
            continue;
        }
        bool DestinationOccupied = false;
        if(Item.RvaOffset != Item.ByteExpressionOffset)
            for(auto Existing :
                Item.Interval->findSymbolicExpressionsAtOffset(Item.RvaOffset))
                DestinationOccupied = DestinationOccupied
                    || Existing.getOffset() == Item.RvaOffset;
        if(DestinationOccupied
           || !PreflightSymbolName(
               Item.Target, ImageBaseSymbol,
               static_cast<int64_t>(Item.Target - ImageBase)))
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Expression,
                AtomicFailureClass::EmbeddedConflict,
                Item.RvaOffset, 0, Item.Target,
                Item.ByteExpressionOffset, Item.RvaOffset, 0, 16);
            continue;
        }
        ExpressionEditKeys.insert(SourceKey);
        ExpressionEditKeys.insert(DestinationKey);
        RecoveredSourceKeys.insert(SourceKey);
        ValidatedRecoveredRvas.push_back(Item);
    }
    RecoveredRvaScalars = std::move(ValidatedRecoveredRvas);
    InvalidByteExpressions.erase(
        std::remove_if(
            InvalidByteExpressions.begin(), InvalidByteExpressions.end(),
            [&](const auto &Item) {
                return RecoveredSourceKeys.count(
                    {Item.first->getUUID(), Item.second}) != 0;
            }),
        InvalidByteExpressions.end());

    struct UnresolvedEvidence
    {
        size_t Intervals{0};
        size_t CodeAt{0};
        size_t CodeOn{0};
        size_t DataAt{0};
        size_t DataOn{0};
        bool HeaderProxy{false};
        bool Mapped{false};
        std::string Classification;
    };
    std::map<uint64_t, UnresolvedEvidence> UnresolvedEvidenceByTarget;
    auto ResolveUnresolvedEvidence = [&](uint64_t Target)
        -> const UnresolvedEvidence & {
        auto [It, Inserted] =
            UnresolvedEvidenceByTarget.emplace(Target, UnresolvedEvidence{});
        if(!Inserted)
            return It->second;
        UnresolvedEvidence &Evidence = It->second;
        for(const gtirb::ByteInterval &Interval :
            Module.findByteIntervalsOn(gtirb::Addr(Target)))
        {
            (void)Interval;
            ++Evidence.Intervals;
        }
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(gtirb::Addr(Target)))
            Evidence.CodeAt += Block.getSize() != 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(gtirb::Addr(Target)))
            Evidence.CodeOn += Block.getSize() != 0;
        for(const gtirb::DataBlock &Block :
            Module.findDataBlocksAt(gtirb::Addr(Target)))
            Evidence.DataAt += Block.getSize() != 0;
        for(const gtirb::DataBlock &Block :
            Module.findDataBlocksOn(gtirb::Addr(Target)))
            Evidence.DataOn += Block.getSize() != 0;
        Evidence.HeaderProxy = Evidence.Intervals == 0
            && Target >= ImageBase && Target < ImageBase + 0x1000;
        Evidence.Mapped = Evidence.Intervals != 0;
        if(Evidence.Intervals == 1)
            Evidence.Classification = "mapped_unique_interval";
        else if(Evidence.Intervals > 1)
            Evidence.Classification = "mapped_ambiguous_intervals";
        else if(Evidence.HeaderProxy)
            Evidence.Classification = "header_proxy";
        else
            Evidence.Classification = "external_unmapped";
        return Evidence;
    };

    size_t MappedUnresolved = 0;
    size_t HeaderProxyUnresolved = 0;
    size_t ExternalUnmapped = 0;
    for(const UnresolvedTarget &Item : UnresolvedTargets)
    {
        const UnresolvedEvidence &Evidence =
            ResolveUnresolvedEvidence(Item.Target);
        if(Evidence.Mapped)
        {
            ++MappedUnresolved;
            const uint64_t End = Item.Source
                    <= std::numeric_limits<uint64_t>::max() - Item.Size
                ? Item.Source + Item.Size
                : std::numeric_limits<uint64_t>::max();
            AddExactTargetPreflightFailure(
                AtomicStage::Geometry,
                AtomicFailureClass::GeometryPreparationFailure,
                Item.Source, Item.Source, Item.Target, Item.Source, End, 0,
                35);
        }
        else if(Evidence.HeaderProxy)
            ++HeaderProxyUnresolved;
        else
            ++ExternalUnmapped;
    }

    const char *UnresolvedLedgerVariable =
        std::getenv("DDISASM_EXACT_TARGET_LEDGER");
    const std::filesystem::path UnresolvedLedgerPath =
        UnresolvedLedgerVariable && *UnresolvedLedgerVariable
        ? std::filesystem::path(UnresolvedLedgerVariable)
        : std::filesystem::path("exact-target-unresolved.tsv");
    {
        std::ofstream Ledger(
            UnresolvedLedgerPath, std::ios::binary | std::ios::trunc);
        if(!Ledger)
            throw std::runtime_error(
                "cannot open exact-target unresolved ledger before commit");
        Ledger << "source\ttarget\texpression_size\tkind\tbase_symbol\taddend"
                  "\tclassification\tintervals\tcode_at\tcode_on\tdata_at"
                  "\tdata_on\tallowed\n";
        for(const UnresolvedTarget &Item : UnresolvedTargets)
        {
            const UnresolvedEvidence &Evidence =
                ResolveUnresolvedEvidence(Item.Target);
            Ledger << "0x" << std::hex << Item.Source << "\t0x"
                   << Item.Target << std::dec << '\t' << Item.Size << '\t'
                   << Item.Kind << '\t' << Item.BaseSymbol << '\t'
                   << Item.Addend << '\t' << Evidence.Classification << '\t'
                   << Evidence.Intervals << '\t' << Evidence.CodeAt << '\t'
                   << Evidence.CodeOn << '\t' << Evidence.DataAt << '\t'
                   << Evidence.DataOn << '\t'
                   << (Evidence.Mapped ? "no" : "yes") << '\n';
        }
        if(!Ledger)
            throw std::runtime_error(
                "failed writing exact-target unresolved ledger before commit");
    }
    std::cerr << "INFO: exact-target unresolved precommit records="
              << UnresolvedTargets.size() << " mapped=" << MappedUnresolved
              << " header_proxy=" << HeaderProxyUnresolved
              << " external_unmapped=" << ExternalUnmapped << " ledger="
              << UnresolvedLedgerPath.string() << "\n";

    std::map<uint64_t, size_t> TargetPartitionByAddress;
    for(const AnchorBindingDescriptor &Binding :
        GeometryPlan.AnchorBindings)
    {
        auto Target = TargetByAnchorId.find(Binding.AnchorId);
        if(Target != TargetByAnchorId.end())
            TargetPartitionByAddress.emplace(
                Target->second, Binding.PartitionIndex);
    }
    struct PreparedExactSymbol
    {
        gtirb::Symbol *Existing;
        size_t PartitionIndex;
        uint64_t Target;
        std::string Name;
        gtirb::Symbol *Published;
    };
    std::vector<PreparedExactSymbol> PreparedExactSymbols;
    std::map<std::pair<uint64_t, std::string>, size_t>
        PreparedExactSymbolIndex;
    auto PrepareNamedExactSymbol = [&]
        (uint64_t Target, std::string Name,
         std::optional<size_t> ForcedPartition)
        -> std::optional<size_t> {
        std::optional<size_t> DestinationIndex = ForcedPartition;
        if(!DestinationIndex)
        {
            auto Destination = TargetPartitionByAddress.find(Target);
            if(Destination != TargetPartitionByAddress.end())
                DestinationIndex = Destination->second;
        }
        if(!DestinationIndex
           || *DestinationIndex >= GeometryPlan.Partitions.size())
            return std::nullopt;
        gtirb::Symbol *Symbol = nullptr;
        auto Exact = ExactSymbols.find(Target);
        if(Exact != ExactSymbols.end()
           && Exact->second && Exact->second->getName() == Name)
            Symbol = Exact->second;
        if(!Symbol)
        {
            std::vector<gtirb::Symbol *> Candidates;
            for(gtirb::Symbol &Candidate : Module.findSymbols(Name))
                if(Candidate.getAddress()
                   && static_cast<uint64_t>(*Candidate.getAddress())
                          == Target)
                    Candidates.push_back(&Candidate);
            std::sort(Candidates.begin(), Candidates.end(),
                      [](const gtirb::Symbol *Left,
                         const gtirb::Symbol *Right) {
                          return Left->getUUID() < Right->getUUID();
                      });
            if(!Candidates.empty())
                Symbol = Candidates.front();
        }
        const auto Key = std::make_pair(Target, Name);
        if(auto Existing = PreparedExactSymbolIndex.find(Key);
           Existing != PreparedExactSymbolIndex.end())
            return Existing->second;
        const size_t Index = PreparedExactSymbols.size();
        PreparedExactSymbols.push_back(
            {Symbol, *DestinationIndex, Target, std::move(Name), nullptr});
        PreparedExactSymbolIndex.emplace(Key, Index);
        return Index;
    };
    auto PrepareExactSymbol = [&](uint64_t Target,
                                  const gtirb::Symbol *BaseSymbol,
                                  int64_t Addend) -> std::optional<size_t> {
        if(Addend == 0)
        {
            auto Exact = ExactSymbols.find(Target);
            if(Exact != ExactSymbols.end() && Exact->second)
                return PrepareNamedExactSymbol(
                    Target, Exact->second->getName(), std::nullopt);
        }
        return PrepareNamedExactSymbol(
            Target, SymbolNameFor(BaseSymbol, Addend), std::nullopt);
    };
    std::vector<std::pair<gtirb::ByteInterval *, uint64_t>>
        ExactTargetMarkerCleanup;
    ExactTargetMarkerCleanup.reserve(Pending.size());
    struct PreparedPendingExpression
    {
        PendingExpression Item;
        size_t SymbolIndex;
        bool Rewrite;
        StableId PlanId;
    };
    std::vector<PreparedPendingExpression> PreparedPendingExpressions;
    PreparedPendingExpressions.reserve(Pending.size());
    for(const PendingExpression &Item : Pending)
    {
        auto SymbolIndex = PrepareExactSymbol(
            Item.Target, Item.NamingBase, Item.NamingAddend);
        if(!SymbolIndex)
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Symbol,
                AtomicFailureClass::SymbolPreparationFailure,
                Item.Offset, 0, Item.Target, Item.Offset, Item.Offset,
                0, 18);
            continue;
        }
        ExactTargetMarkerCleanup.emplace_back(
            Item.Interval, Item.Offset);
        const gtirb::Symbol *Existing =
            PreparedExactSymbols[*SymbolIndex].Existing;
        bool Rewrite = Existing == nullptr;
        if(const auto *Value =
               std::get_if<gtirb::SymAddrConst>(&Item.Expression))
            Rewrite = Rewrite || Value->Sym != Existing || Value->Offset != 0;
        else if(const auto *Value =
                    std::get_if<gtirb::SymAddrAddr>(&Item.Expression))
            Rewrite = Rewrite || Value->Sym1 != Existing || Value->Offset != 0;
        else
            Rewrite = true;
        PreparedPendingExpressions.push_back(
            {Item, *SymbolIndex, Rewrite, 0});
    }
    std::vector<size_t> RecoveredTargetSymbolIndices;
    RecoveredTargetSymbolIndices.reserve(RecoveredRvaScalars.size());
    for(const RecoveredRvaScalar &Item : RecoveredRvaScalars)
    {
        auto SymbolIndex = PrepareExactSymbol(
            Item.Target, ImageBaseSymbol,
            static_cast<int64_t>(Item.Target - ImageBase));
        if(!SymbolIndex || !ImageBaseSymbol)
        {
            AddExactTargetPreflightFailure(
                AtomicStage::Symbol,
                AtomicFailureClass::SymbolPreparationFailure,
                Item.RvaOffset, 0, Item.Target,
                Item.ByteExpressionOffset, Item.RvaOffset, 0, 19);
            RecoveredTargetSymbolIndices.push_back(
                std::numeric_limits<size_t>::max());
        }
        else
            RecoveredTargetSymbolIndices.push_back(*SymbolIndex);
    }

    std::map<uint64_t, size_t> PreparedFunctionSymbolIndex;
    for(uint64_t Entry : PlannedAnalyzerFunctions)
    {
        std::ostringstream NameBuilder;
        NameBuilder << "FUN_" << std::hex << Entry;
        const auto Partitions = PositiveEntryPartitions.find(Entry);
        const std::optional<size_t> EntryPartition =
            Partitions != PositiveEntryPartitions.end()
                && Partitions->second.size() == 1
            ? std::optional<size_t>(Partitions->second.front())
            : std::nullopt;
        auto SymbolIndex = PrepareNamedExactSymbol(
            Entry, NameBuilder.str(), EntryPartition);
        if(!SymbolIndex)
            AddExactTargetPreflightFailure(
                AtomicStage::Function,
                AtomicFailureClass::SymbolPreparationFailure, Entry, 0,
                Entry, Entry, Entry, Entry, 28);
        else
            PreparedFunctionSymbolIndex.emplace(Entry, *SymbolIndex);
    }

    FinalizationRequests FinalRequests;
    StableId NextFinalPlanId = 1;
    StableId NextFinalNameId = 1;
    std::map<std::string, StableId> FinalNameIds;
    auto FinalNameId = [&](const std::string &Name) {
        auto [It, Inserted] = FinalNameIds.emplace(Name, NextFinalNameId);
        if(Inserted)
            ++NextFinalNameId;
        return It->second;
    };
    std::vector<StableId> PreparedSymbolPlanIds(
        PreparedExactSymbols.size(), 0);
    for(size_t Index = 0; Index < PreparedExactSymbols.size(); ++Index)
    {
        const PreparedExactSymbol &Prepared = PreparedExactSymbols[Index];
        const StableId PlanId = NextFinalPlanId++;
        PreparedSymbolPlanIds[Index] = PlanId;
        FinalRequests.Symbols.push_back(
            {PlanId, Index + 1, FinalNameId(Prepared.Name), Prepared.Target,
             false, Prepared.PartitionIndex,
             Prepared.PartitionIndex < GeometryPlan.Partitions.size(), false,
             Prepared.Target, Prepared.Existing == nullptr});
    }
    std::map<gtirb::UUID, StableId> FinalIntervalIds;
    for(const IntervalSnapshot &Snapshot : AllIntervals)
        FinalIntervalIds.emplace(Snapshot.Interval->getUUID(), Snapshot.Id);
    std::vector<StableId> PreparedPendingExpressionPlanIds(
        PreparedPendingExpressions.size(), 0);
    for(size_t PreparedIndex = 0;
        PreparedIndex < PreparedPendingExpressions.size(); ++PreparedIndex)
    {
        PreparedPendingExpression &Prepared =
            PreparedPendingExpressions[PreparedIndex];
        if(!Prepared.Rewrite)
            continue;
        const gtirb::Offset Key(
            Prepared.Item.Interval->getUUID(), Prepared.Item.Offset);
        auto Size = Sizes->find(Key);
        const uint64_t Width = Size == Sizes->end() ? 0 : Size->second;
        const StableId IntervalId =
            FinalIntervalIds[Prepared.Item.Interval->getUUID()];
        const ExpressionOperation Operation =
            std::holds_alternative<gtirb::SymAddrConst>(
                Prepared.Item.Expression)
            ? ExpressionOperation::RewriteSymAddrConst
            : ExpressionOperation::RewriteSymAddrAddr;
        const StableId PlanId = NextFinalPlanId++;
        Prepared.PlanId = PlanId;
        PreparedPendingExpressionPlanIds[PreparedIndex] = PlanId;
        FinalRequests.Expressions.push_back(
            {PlanId, IntervalId,
             static_cast<uint64_t>(*Prepared.Item.Interval->getAddress())
                 + Prepared.Item.Offset,
             Prepared.Item.Target, Prepared.Item.Offset,
             Prepared.Item.Offset, Width, Prepared.Item.NamingAddend, 0,
             PreparedSymbolPlanIds[Prepared.SymbolIndex], Operation, true,
             Width != 0
                 && Prepared.Item.Offset + Width
                        <= Prepared.Item.Interval->getSize(),
             false, true, false});
    }
    std::vector<StableId> InvalidByteExpressionPlanIds;
    InvalidByteExpressionPlanIds.reserve(InvalidByteExpressions.size());
    for(const auto &[Interval, Offset] : InvalidByteExpressions)
    {
        const StableId PlanId = NextFinalPlanId++;
        InvalidByteExpressionPlanIds.push_back(PlanId);
        FinalRequests.Expressions.push_back(
            {PlanId, FinalIntervalIds[Interval->getUUID()],
             static_cast<uint64_t>(*Interval->getAddress()) + Offset, 0,
             Offset, Offset, 1, 0, 0, 0, ExpressionOperation::Remove, true,
             Offset < Interval->getSize(), false, true, false});
    }
    std::vector<StableId> RecoveredRvaExpressionPlanIds;
    RecoveredRvaExpressionPlanIds.reserve(RecoveredRvaScalars.size());
    for(size_t Index = 0; Index < RecoveredRvaScalars.size(); ++Index)
    {
        const RecoveredRvaScalar &Item = RecoveredRvaScalars[Index];
        const size_t SymbolIndex = RecoveredTargetSymbolIndices[Index];
        const StableId PlanId = NextFinalPlanId++;
        RecoveredRvaExpressionPlanIds.push_back(PlanId);
        FinalRequests.Expressions.push_back(
            {PlanId, FinalIntervalIds[Item.Interval->getUUID()],
             static_cast<uint64_t>(*Item.Interval->getAddress())
                 + Item.ByteExpressionOffset,
             Item.Target, Item.ByteExpressionOffset, Item.RvaOffset, 4,
             static_cast<int64_t>(Item.ByteExpressionOffset),
             static_cast<int64_t>(Item.RvaOffset),
             SymbolIndex < PreparedSymbolPlanIds.size()
                 ? PreparedSymbolPlanIds[SymbolIndex] : 0,
             ExpressionOperation::RecoverRva, true,
             Item.ByteExpressionOffset < Item.Interval->getSize()
                 && Item.RvaOffset + 4 <= Item.Interval->getSize(),
             true, ImageBaseSymbol != nullptr, false});
    }
    std::set<std::pair<gtirb::UUID, uint64_t>> FinalMarkerKeys;
    struct PreparedMarkerErase
    {
        StableId PlanId;
        gtirb::ByteInterval *Interval;
        uint64_t Offset;
    };
    std::vector<PreparedMarkerErase> PreparedMarkerErases;
    auto AddFinalMarker = [&](gtirb::ByteInterval *Interval, uint64_t Offset,
                              uint64_t Width) {
        if(!FinalMarkerKeys.emplace(Interval->getUUID(), Offset).second)
            return;
        const StableId PlanId = NextFinalPlanId++;
        FinalRequests.Markers.push_back(
            {PlanId, FinalIntervalIds[Interval->getUUID()],
             Offset, Offset, std::max<uint64_t>(Width, 1), true, true, true});
        PreparedMarkerErases.push_back({PlanId, Interval, Offset});
    };
    for(const auto &[Interval, Offset] : ExactTargetMarkerCleanup)
        AddFinalMarker(Interval, Offset, 1);
    for(const auto &[Interval, Offset] : InvalidByteExpressions)
        AddFinalMarker(Interval, Offset, 1);
    for(const RecoveredRvaScalar &Item : RecoveredRvaScalars)
    {
        AddFinalMarker(Item.Interval, Item.ByteExpressionOffset, 4);
        AddFinalMarker(Item.Interval, Item.RvaOffset, 4);
    }
    std::vector<std::pair<uint64_t, uint64_t>> CodePartitionRanges;
    CodePartitionRanges.reserve(GeometryPlan.Partitions.size());
    for(const PartitionDescriptor &Partition : GeometryPlan.Partitions)
        if(Partition.Kind == BlockKind::Code
           && Partition.Begin < Partition.End)
            CodePartitionRanges.emplace_back(
                Partition.Begin, Partition.End);
    std::sort(CodePartitionRanges.begin(), CodePartitionRanges.end());
    std::vector<uint64_t> CodePartitionPrefixMaxEnd;
    CodePartitionPrefixMaxEnd.reserve(CodePartitionRanges.size());
    uint64_t MaximumEnd = 0;
    for(const auto &[Begin, End] : CodePartitionRanges)
    {
        (void)Begin;
        MaximumEnd = std::max(MaximumEnd, End);
        CodePartitionPrefixMaxEnd.push_back(MaximumEnd);
    }
    const auto IsNestedFunctionEntry = [&](uint64_t Entry) {
        const auto It = std::lower_bound(
            CodePartitionRanges.begin(), CodePartitionRanges.end(), Entry,
            [](const auto &Range, uint64_t Address) {
                return Range.first < Address;
            });
        if(It == CodePartitionRanges.begin())
            return false;
        const size_t Previous =
            static_cast<size_t>(It - CodePartitionRanges.begin() - 1);
        return CodePartitionPrefixMaxEnd[Previous] > Entry;
    };
    for(uint64_t Entry : PlannedAnalyzerFunctions)
    {
        const auto Partitions = PositiveEntryPartitions.find(Entry);
        const auto Evidence = AnalyzerSelfOwnedEntrySizes.find(Entry);
        const size_t PartitionIndex =
            Partitions != PositiveEntryPartitions.end()
                && Partitions->second.size() == 1
            ? Partitions->second.front()
            : GeometryPlan.Partitions.size();
        if(PartitionIndex < GeometryPlan.Partitions.size()
           && Evidence != AnalyzerSelfOwnedEntrySizes.end())
        {
            PartitionDescriptor &EntryPartition =
                GeometryPlan.Partitions[PartitionIndex];
            if(EntryPartition.HasOwner
               && EntryPartition.OwnerId != Entry)
                AddExactTargetPreflightFailure(
                    AtomicStage::Function,
                    AtomicFailureClass::FunctionPreparationFailure,
                    PartitionIndex, EntryPartition.OwnerId, Entry,
                    EntryPartition.Begin, EntryPartition.End, Entry, 34);
            else
            {
                EntryPartition.HasOwner = true;
                EntryPartition.OwnerId = Entry;
            }
        }
        std::ostringstream NameBuilder;
        NameBuilder << "FUN_" << std::hex << Entry;
        const std::string Name = NameBuilder.str();
        gtirb::Symbol *ExistingName =
            findSymbol(Module, gtirb::Addr(Entry), Name);
        bool NameConflict = false;
        if(!ExistingName)
            for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
                NameConflict = NameConflict || !Symbol.getAddress()
                    || static_cast<uint64_t>(*Symbol.getAddress()) != Entry;
        const bool Nested = IsNestedFunctionEntry(Entry);
        const auto FunctionSymbol = PreparedFunctionSymbolIndex.find(Entry);
        const StableId FunctionSymbolPlanId =
            FunctionSymbol == PreparedFunctionSymbolIndex.end()
            ? 0 : PreparedSymbolPlanIds[FunctionSymbol->second];
        FinalRequests.Functions.push_back(
            {NextFinalPlanId++, Entry, PartitionIndex, FinalNameId(Name),
             FunctionSymbolPlanId,
             FunctionSymbol != PreparedFunctionSymbolIndex.end()
                 && PreparedExactSymbols[FunctionSymbol->second].Existing
                        == nullptr,
             AnalyzerFunctionEntries.count(Entry) != 0,
             Evidence != AnalyzerSelfOwnedEntrySizes.end(), !NameConflict,
             !Nested, PartitionIndex < GeometryPlan.Partitions.size()
                 && GeometryPlan.Partitions[PartitionIndex].HasOwner,
             PartitionIndex < GeometryPlan.Partitions.size()
                 ? GeometryPlan.Partitions[PartitionIndex].OwnerId : 0,
             Evidence == AnalyzerSelfOwnedEntrySizes.end()
                 ? 0 : Evidence->second.first,
             Evidence == AnalyzerSelfOwnedEntrySizes.end()
                 ? 0 : Evidence->second.second});
    }
    GeometryPlan = finalizeExactTargetPlan(
        std::move(GeometryPlan), FinalRequests);
    for(const Failure &Failure : GeometryPlan.Failures)
        AddExactTargetPreflightFailure(
            AtomicStage::Geometry,
            AtomicFailureClass::GeometryPreparationFailure, Failure.ItemId,
            Failure.OtherId, Failure.Begin, Failure.Begin, Failure.End, 0,
            100 + static_cast<uint64_t>(Failure.Class));
    AnalyzerFunctionsToMaterialize = GeometryPlan.PlannedFunctions;
    std::map<StableId, size_t> PreparedSymbolIndexByPlanId;
    for(size_t Index = 0; Index < PreparedSymbolPlanIds.size(); ++Index)
        PreparedSymbolIndexByPlanId.emplace(
            PreparedSymbolPlanIds[Index], Index);
    std::vector<std::pair<StableId, size_t>>
        PreparedFunctionPublications;
    for(const PlannedFunctionEntry &Function :
        AnalyzerFunctionsToMaterialize)
    {
        auto Symbol = PreparedSymbolIndexByPlanId.find(
            Function.ExistingSymbolId);
        if(Symbol == PreparedSymbolIndexByPlanId.end())
            AddExactTargetPreflightFailure(
                AtomicStage::Function,
                AtomicFailureClass::SymbolPreparationFailure,
                Function.PlanId, Function.ExistingSymbolId,
                Function.Entry, Function.Entry, Function.Entry,
                Function.OwnerId, 29);
        else
            PreparedFunctionPublications.emplace_back(
                Function.ExistingSymbolId, Symbol->second);
    }
    std::vector<size_t> PreparedSymbolPublishOrder;
    for(const PlannedSymbol &Symbol : GeometryPlan.PlannedSymbols)
    {
        auto Prepared = PreparedSymbolIndexByPlanId.find(Symbol.PlanId);
        if(Prepared == PreparedSymbolIndexByPlanId.end())
            AddExactTargetPreflightFailure(
                AtomicStage::Symbol,
                AtomicFailureClass::SymbolPreparationFailure,
                Symbol.PlanId, Symbol.SymbolId, Symbol.EffectiveAddress,
                Symbol.EffectiveAddress, Symbol.EffectiveAddress, 0, 30);
        else
            PreparedSymbolPublishOrder.push_back(Prepared->second);
    }
    enum class PreparedExpressionKind : uint8_t
    {
        Pending,
        InvalidByte,
        RecoveredRva,
    };
    struct PreparedExpressionPublish
    {
        StableId PlanId;
        PreparedExpressionKind Kind;
        size_t Index;
    };
    std::map<StableId, PreparedExpressionPublish> PreparedExpressionsByPlan;
    for(size_t Index = 0;
        Index < PreparedPendingExpressionPlanIds.size(); ++Index)
        if(PreparedPendingExpressionPlanIds[Index] != 0)
            PreparedExpressionsByPlan.emplace(
                PreparedPendingExpressionPlanIds[Index],
                PreparedExpressionPublish{
                    PreparedPendingExpressionPlanIds[Index],
                    PreparedExpressionKind::Pending, Index});
    for(size_t Index = 0; Index < InvalidByteExpressionPlanIds.size(); ++Index)
        PreparedExpressionsByPlan.emplace(
            InvalidByteExpressionPlanIds[Index],
            PreparedExpressionPublish{
                InvalidByteExpressionPlanIds[Index],
                PreparedExpressionKind::InvalidByte, Index});
    for(size_t Index = 0; Index < RecoveredRvaExpressionPlanIds.size(); ++Index)
        PreparedExpressionsByPlan.emplace(
            RecoveredRvaExpressionPlanIds[Index],
            PreparedExpressionPublish{
                RecoveredRvaExpressionPlanIds[Index],
                PreparedExpressionKind::RecoveredRva, Index});
    std::vector<PreparedExpressionPublish> PreparedExpressionPublishOrder;
    for(const PlannedExpression &Expression : GeometryPlan.PlannedExpressions)
    {
        auto Prepared = PreparedExpressionsByPlan.find(Expression.PlanId);
        if(Prepared == PreparedExpressionsByPlan.end())
            AddExactTargetPreflightFailure(
                AtomicStage::Expression,
                AtomicFailureClass::ExpressionPreparationFailure,
                Expression.PlanId, Expression.SymbolPlanId,
                Expression.Target, Expression.SourceOffset,
                Expression.DestinationOffset, 0, 31);
        else
            PreparedExpressionPublishOrder.push_back(Prepared->second);
    }
    std::map<StableId, PreparedMarkerErase> PreparedMarkersByPlan;
    for(const PreparedMarkerErase &Marker : PreparedMarkerErases)
        PreparedMarkersByPlan.emplace(Marker.PlanId, Marker);
    std::vector<PreparedMarkerErase> PreparedMarkerPublishOrder;
    for(const PlannedMarker &Marker : GeometryPlan.PlannedMarkers)
    {
        auto Prepared = PreparedMarkersByPlan.find(Marker.PlanId);
        if(Prepared == PreparedMarkersByPlan.end())
            AddExactTargetPreflightFailure(
                AtomicStage::Marker,
                AtomicFailureClass::MarkerPreparationFailure,
                Marker.PlanId, Marker.IntervalId, 0,
                Marker.SourceOffset, Marker.DestinationOffset, 0, 32);
        else
            PreparedMarkerPublishOrder.push_back(Prepared->second);
    }
    const bool FinalCountsMatch =
        GeometryPlan.Finalization.PlannedFunctions
                == PreparedFunctionPublications.size()
        && GeometryPlan.Finalization.PlannedSymbols
                == PreparedSymbolPublishOrder.size()
        && GeometryPlan.Finalization.PlannedExpressions
                == PreparedExpressionPublishOrder.size()
        && GeometryPlan.Finalization.PlannedMarkers
                == PreparedMarkerPublishOrder.size();
    if(!FinalCountsMatch)
        AddExactTargetPreflightFailure(
            AtomicStage::Commit,
            AtomicFailureClass::FunctionPreparationFailure,
            GeometryPlan.Finalization.PlannedFunctions,
            PreparedFunctionPublications.size(), 0,
            GeometryPlan.Finalization.PlannedSymbols,
            PreparedSymbolPublishOrder.size(), 0, 33);

    ddisasm::exact_target::atomic::ImmutableMutationPlan AtomicMutationPlan;
    StableId AtomicItemId = 1;
    for(const auto &Failure : ExactTargetPreflightFailures)
        AtomicMutationPlan.Checks.push_back({false, Failure});
    for(const PartitionDescriptor &Partition : GeometryPlan.Partitions)
        AtomicMutationPlan.Geometry.push_back(
            {Partition.IntervalId, AtomicItemId, AtomicItemId,
             Partition.PrimarySourceBlockId, Partition.Begin,
             Partition.End, static_cast<uint8_t>(Partition.Kind),
             Partition.Begin == Partition.End, true}),
        ++AtomicItemId;
    for(const PlannedSymbol &Symbol : GeometryPlan.PlannedSymbols)
    {
        AtomicMutationPlan.Symbols.push_back(
            {AtomicItemId, Symbol.SymbolId, Symbol.NameId,
             Symbol.DestinationPartitionIndex + 1,
             Symbol.EffectiveAddress, Symbol.AtEnd, true, false, 0}),
        ++AtomicItemId;
    }
    for(const PlannedExpression &Item : GeometryPlan.PlannedExpressions)
        AtomicMutationPlan.Expressions.push_back(
            {Item.IntervalId, AtomicItemId, Item.PlanId, Item.Source,
             Item.Target, Item.OldOffset, Item.NewOffset, Item.Width,
             Item.SymbolPlanId,
             Item.Operation == ExpressionOperation::RecoverRva, true, false}),
        ++AtomicItemId;
    for(const PlannedMarker &Marker : GeometryPlan.PlannedMarkers)
        AtomicMutationPlan.Markers.push_back(
            {AtomicItemId, Marker.PlanId, Marker.IntervalId,
             Marker.DestinationOffset}),
        ++AtomicItemId;
    for(const PlannedFunctionEntry &Entry : GeometryPlan.PlannedFunctions)
        AtomicMutationPlan.Functions.push_back(
            {AtomicItemId, Entry.PlanId, Entry.Entry, true, Entry.OwnerId}),
        ++AtomicItemId;
    if(AtomicMutationPlan.Functions.empty())
        AtomicMutationPlan.Functions.push_back(
            {AtomicItemId, AtomicItemId, 0, true, 0});
    ExactTargetPreflightFailures =
        ddisasm::exact_target::atomic::preflightAtomicPlan(
            AtomicMutationPlan);
    const char *AtomicLedgerVariable =
        std::getenv("DDISASM_EXACT_TARGET_PREFLIGHT_LEDGER");
    const std::filesystem::path AtomicLedgerPath =
        AtomicLedgerVariable && *AtomicLedgerVariable
        ? std::filesystem::path(AtomicLedgerVariable)
        : std::filesystem::path(
            "exact_target_preflight_failures.tmp.tsv");
    {
        std::ofstream Ledger(
            AtomicLedgerPath, std::ios::binary | std::ios::trunc);
        if(!Ledger)
            throw std::runtime_error(
                "exact target diagnostic unavailable");
        Ledger << "stage\tfailure_class\tinterval\titem\tother"
                  "\tsource\ttarget\tbegin\tend\towner\told_offset"
                  "\tnew_offset\twidth\tsymbol\tname\teffective"
                  "\tat_end\tsnapshot_block\tdetail\n";
        for(const auto &Failure : ExactTargetPreflightFailures)
            Ledger << static_cast<unsigned>(Failure.FailureStage) << '\t'
                   << static_cast<unsigned>(Failure.Class) << '\t'
                   << Failure.IntervalId << '\t' << Failure.ItemId << '\t'
                   << Failure.OtherId << "\t0x" << std::hex
                   << Failure.Source << "\t0x" << Failure.Target
                   << "\t0x" << Failure.Begin << "\t0x" << Failure.End
                   << "\t0x" << Failure.OwnerId << std::dec << '\t'
                   << Failure.OldOffset << '\t' << Failure.NewOffset << '\t'
                   << Failure.Width << '\t' << Failure.SymbolId << '\t'
                   << Failure.NameId << "\t0x" << std::hex
                   << Failure.EffectiveAddress << std::dec << '\t'
                   << Failure.AtEnd << '\t' << Failure.SnapshotBlockId
                   << '\t' << Failure.DetailCode << '\n';
        if(!Ledger)
            throw std::runtime_error(
                "exact target diagnostic incomplete");
    }
    if(!ExactTargetPreflightFailures.empty())
    {
        std::ostringstream Message;
        Message << "exact target transaction rejected failures="
                << ExactTargetPreflightFailures.size() << " ledger="
                << AtomicLedgerPath.string();
        throw std::runtime_error(Message.str());
    }

    /* Obsolete incremental publisher retained temporarily for audit history.
    struct ExactPublishState
    {
        bool GeometryPublished{false};
        bool SymbolsPublished{false};
        bool ExpressionsPublished{false};
    } ExactPublish;
    std::vector<std::pair<gtirb::ByteInterval *, uint64_t>>
        ExactTargetMarkerCleanup;
    ExactTargetMarkerCleanup.reserve(Pending.size());
    std::vector<PendingExpression> FinalPending;
    FinalPending.reserve(Pending.size());
    std::vector<gtirb::Symbol *> RecoveredTargetSymbols(
        RecoveredRvaScalars.size(), nullptr);
    size_t RemovedMarkers = 0;
    auto AtomicExecution =
        ddisasm::exact_target::atomic::executeAtomicPlan(
            ExactPublish, AtomicMutationPlan,
            [](const ExactPublishState &) { return uint64_t{0}; },
            [](const auto &) { return true; },
            [](const auto &, const auto &) { return true; },
            [&](ExactPublishState &State, const auto &, size_t,
                auto &) {
                if(!State.GeometryPublished)
                {
                    PublishExactTargetGeometry();
                    State.GeometryPublished = true;
                }
                return true;
            },
            [&](ExactPublishState &State, const auto &, size_t,
                auto &Failure) {
                if(State.SymbolsPublished)
                    return true;
                for(PendingExpression &Item : Pending)
                {
                    ExactTargetMarkerCleanup.emplace_back(
                        Item.Interval, Item.Offset);
                    gtirb::Symbol *Symbol = ExactSymbol(
                        Item.Target, Item.NamingBase, Item.NamingAddend);
                    if(!Symbol)
                    {
                        Failure =
                            ddisasm::exact_target::atomic::baseFailure(
                                AtomicStage::Symbol,
                                AtomicFailureClass::SymbolPreparationFailure,
                                Item.Offset);
                        return false;
                    }
                    if(auto *Value = std::get_if<gtirb::SymAddrConst>(
                           &Item.Expression))
                    {
                        if(Value->Sym == Symbol && Value->Offset == 0)
                            continue;
                        Value->Sym = Symbol;
                        Value->Offset = 0;
                    }
                    else if(auto *Value = std::get_if<gtirb::SymAddrAddr>(
                                &Item.Expression))
                    {
                        if(Value->Sym1 == Symbol && Value->Offset == 0)
                            continue;
                        Value->Sym1 = Symbol;
                        Value->Offset = 0;
                    }
                    FinalPending.push_back(std::move(Item));
                }
                Pending = std::move(FinalPending);
                for(size_t Index = 0;
                    Index < RecoveredRvaScalars.size(); ++Index)
                {
                    const RecoveredRvaScalar &Item =
                        RecoveredRvaScalars[Index];
                    RecoveredTargetSymbols[Index] = ExactSymbol(
                        Item.Target, ImageBaseSymbol,
                        static_cast<int64_t>(Item.Target - ImageBase));
                    if(!RecoveredTargetSymbols[Index] || !ImageBaseSymbol)
                    {
                        Failure =
                            ddisasm::exact_target::atomic::baseFailure(
                                AtomicStage::Symbol,
                                AtomicFailureClass::SymbolPreparationFailure,
                                Item.RvaOffset);
                        return false;
                    }
                }
                State.SymbolsPublished = true;
                return true;
            },
            [&](ExactPublishState &State, const auto &, size_t,
                auto &) {
                if(State.ExpressionsPublished)
                    return true;
                auto *ImageRelativeAddends = Module.getAuxData<
                    gtirb::schema::MasmImageRelativeAddends>();
                if(ImageRelativeAddends)
                    for(const auto &[Interval, Offset] :
                        ExactTargetMarkerCleanup)
                        RemovedMarkers += ImageRelativeAddends->erase(
                            gtirb::Offset(Interval->getUUID(), Offset));
                for(const auto &[Interval, Offset] :
                    InvalidByteExpressions)
                {
                    Interval->removeSymbolicExpression(Offset);
                    Sizes->erase(
                        gtirb::Offset(Interval->getUUID(), Offset));
                    if(ImageRelativeAddends)
                        RemovedMarkers += ImageRelativeAddends->erase(
                            gtirb::Offset(Interval->getUUID(), Offset));
                }
                for(size_t Index = 0;
                    Index < RecoveredRvaScalars.size(); ++Index)
                {
                    const RecoveredRvaScalar &Item =
                        RecoveredRvaScalars[Index];
                    Item.Interval->removeSymbolicExpression(
                        Item.ByteExpressionOffset);
                    Sizes->erase(gtirb::Offset(
                        Item.Interval->getUUID(),
                        Item.ByteExpressionOffset));
                    if(ImageRelativeAddends)
                    {
                        RemovedMarkers += ImageRelativeAddends->erase(
                            gtirb::Offset(Item.Interval->getUUID(),
                                          Item.ByteExpressionOffset));
                        if(Item.RvaOffset != Item.ByteExpressionOffset)
                            RemovedMarkers += ImageRelativeAddends->erase(
                                gtirb::Offset(Item.Interval->getUUID(),
                                              Item.RvaOffset));
                    }
                    Item.Interval->addSymbolicExpression<
                        gtirb::SymAddrAddr>(
                        Item.RvaOffset, 1, 0,
                        RecoveredTargetSymbols[Index], ImageBaseSymbol,
                        gtirb::SymAttributeSet{});
                    (*Sizes)[gtirb::Offset(Item.Interval->getUUID(),
                                           Item.RvaOffset)] = 4;
                }
                for(const PendingExpression &Item : Pending)
                {
                    Item.Interval->removeSymbolicExpression(Item.Offset);
                    Item.Interval->addSymbolicExpression(
                        Item.Offset, Item.Expression);
                    if(ImageRelativeAddends)
                        RemovedMarkers += ImageRelativeAddends->erase(
                            gtirb::Offset(Item.Interval->getUUID(),
                                          Item.Offset));
                }
                State.ExpressionsPublished = true;
                return true;
            },
            [](ExactPublishState &, const auto &, size_t, auto &) {
                return true;
            },
            [](ExactPublishState &, const auto &, size_t, auto &) {
                return true;
            });
    */

    auto *PreparedImageRelativeAddends =
        Module.getAuxData<gtirb::schema::MasmImageRelativeAddends>();
    size_t RemovedMarkers = 0;
    auto CommitPreparedExactTargetTransaction = [&]() noexcept {
        PublishExactTargetGeometry();
        for(size_t SymbolIndex : PreparedSymbolPublishOrder)
        {
            PreparedExactSymbol &Prepared =
                PreparedExactSymbols[SymbolIndex];
            Prepared.Published = Prepared.Existing
                ? Prepared.Existing
                : Module.addSymbol(
                      Context, gtirb::Addr(Prepared.Target), Prepared.Name);
            CreatedSymbols += Prepared.Existing == nullptr;
            gtirb::Node *Destination =
                PartitionBlocks[Prepared.PartitionIndex];
            if(auto *Code =
                   gtirb::dyn_cast<gtirb::CodeBlock>(Destination))
                Prepared.Published->setReferent(Code);
            else
                Prepared.Published->setReferent(
                    gtirb::dyn_cast<gtirb::DataBlock>(Destination));
            Prepared.Published->setAtEnd(false);
        }
        for(const auto &[PlanId, SymbolIndex] :
            PreparedFunctionPublications)
            AnalyzerFunctionSymbols.emplace(
                PlanId, PreparedExactSymbols[SymbolIndex].Published);
        if(PreparedImageRelativeAddends)
            for(const PreparedMarkerErase &Marker :
                PreparedMarkerPublishOrder)
                RemovedMarkers += PreparedImageRelativeAddends->erase(
                    gtirb::Offset(
                        Marker.Interval->getUUID(), Marker.Offset));
        for(const PreparedExpressionPublish &Publish :
            PreparedExpressionPublishOrder)
        {
            if(Publish.Kind == PreparedExpressionKind::InvalidByte)
            {
                const auto &[Interval, Offset] =
                    InvalidByteExpressions[Publish.Index];
                Interval->removeSymbolicExpression(Offset);
                Sizes->erase(gtirb::Offset(Interval->getUUID(), Offset));
                continue;
            }
            if(Publish.Kind == PreparedExpressionKind::RecoveredRva)
            {
                const RecoveredRvaScalar &Item =
                    RecoveredRvaScalars[Publish.Index];
                Item.Interval->removeSymbolicExpression(
                    Item.ByteExpressionOffset);
                Sizes->erase(gtirb::Offset(
                    Item.Interval->getUUID(), Item.ByteExpressionOffset));
                Item.Interval->addSymbolicExpression<gtirb::SymAddrAddr>(
                    Item.RvaOffset, 1, 0,
                    PreparedExactSymbols[
                        RecoveredTargetSymbolIndices[Publish.Index]].Published,
                    ImageBaseSymbol, gtirb::SymAttributeSet{});
                (*Sizes)[gtirb::Offset(Item.Interval->getUUID(),
                                       Item.RvaOffset)] = 4;
                continue;
            }
            const PreparedPendingExpression &Prepared =
                PreparedPendingExpressions[Publish.Index];
            const PendingExpression &Item = Prepared.Item;
            gtirb::SymbolicExpression Expression = Item.Expression;
            gtirb::Symbol *Symbol =
                PreparedExactSymbols[Prepared.SymbolIndex].Published;
            if(auto *Value =
                   std::get_if<gtirb::SymAddrConst>(&Expression))
            {
                Value->Sym = Symbol;
                Value->Offset = 0;
            }
            else if(auto *Value =
                        std::get_if<gtirb::SymAddrAddr>(&Expression))
            {
                Value->Sym1 = Symbol;
                Value->Offset = 0;
            }
            Item.Interval->removeSymbolicExpression(Item.Offset);
            Item.Interval->addSymbolicExpression(Item.Offset, Expression);
        }
    };
    CommitPreparedExactTargetTransaction();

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
               << " fixed header RVAs, unresolved " << Unresolved
               << " (mapped " << MappedUnresolved << ", header/proxy "
               << HeaderProxyUnresolved << ", external/unmapped "
               << ExternalUnmapped << "), preserved interior aliases "
               << PreservedInteriorAliasExpressions << "\n";
    /* Legacy post-commit diagnostic removed: the unified immutable
       ExactTargetPreflightFailure ledger is emitted before commit.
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
        // This diagnostic is intentionally limited to edges retained for
        // PC-relative code targets.  A complete incoming-edge audit is
        // available from the immutable analyzer xrefs TSV offline.
        for(auto &Tuple : *Program.getRelation("analyzer_pcrel_intra_code_edge"))
        {
            gtirb::Addr Source, TargetAddress;
            uint64_t Size;
            Tuple >> Source >> Size >> TargetAddress;
            (void)Size;
            const uint64_t Target = static_cast<uint64_t>(TargetAddress);
            if(Targets.count(Target) != 0)
                Incoming[Target].insert(static_cast<uint64_t>(Source));
        }

        std::ofstream Ledger(LedgerPath, std::ios::binary | std::ios::trunc);
        if(!Ledger)
            throw std::runtime_error("cannot open exact-target diagnostic ledger");
        Ledger << "source\ttarget\texpression_size\tkind\tbase_symbol\taddend"
                  "\tanalyzer_instruction_size\tanalyzer_owners"
                  "\tincoming_pcrel_sources"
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
    */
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
        size_t FunctionNameCount = 0;
        for(gtirb::Symbol *Symbol : Symbols)
        {
            if(FunctionNameSymbols.count(Symbol->getUUID()) != 0)
            {
                ++FunctionNameCount;
                Canonical = Symbol;
            }
        }
        if(FunctionNameCount > 1)
            continue;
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
        const size_t FunctionNameCount = static_cast<size_t>(
            std::count_if(
                Symbols.begin(), Symbols.end(),
                [&](const gtirb::Symbol *Symbol) {
                    return FunctionNameSymbols.count(
                               Symbol->getUUID()) != 0;
                }));
        if(FunctionNameCount > 1)
            continue;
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

    const auto ReplaceUuidVector = [&](auto *Values) {
        if(!Values)
            return;
        for(gtirb::UUID &Value : *Values)
            Value = ReplacementUuid(Value);
    };
    ReplaceUuidVector(Module.getAuxData<gtirb::schema::PeImportedSymbols>());
    ReplaceUuidVector(Module.getAuxData<gtirb::schema::PeExportedSymbols>());

    const auto ReplaceUuidMap = [&](auto *Values, const char *Name) {
        if(!Values)
            return;
        using Map = std::decay_t<decltype(*Values)>;
        Map Rewritten;
        for(const auto &[Key, Value] : *Values)
        {
            const gtirb::UUID NewKey = ReplacementUuid(Key);
            const gtirb::UUID NewValue = ReplacementUuid(Value);
            auto [Existing, Inserted] =
                Rewritten.emplace(NewKey, NewValue);
            if(!Inserted && Existing->second != NewValue)
                throw std::runtime_error(
                    std::string("deduplicateMasmLocalSymbols ") + Name
                    + " key-remap collision");
        }
        *Values = std::move(Rewritten);
    };
    ReplaceUuidMap(
        Module.getAuxData<gtirb::schema::SymbolForwarding>(),
        "symbolForwarding");
    ReplaceUuidMap(
        Module.getAuxData<gtirb::schema::MasmAddressAliases>(),
        "masmAddressAliases");
    ReplaceUuidMap(
        Module.getAuxData<gtirb::schema::MasmPCRelativeAliases>(),
        "masmPCRelativeAliases");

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
    enum CFGBlockRole : uint8_t
    {
        EdgeSource = 1,
        EdgeDestination = 2,
        TopSource = 4,
        SymbolSource = 8,
    };
    std::map<gtirb::Addr, uint8_t> RequiredBlocks;
    std::map<std::string, std::set<gtirb::Addr>> RequiredExternalSymbols;
    for(auto &Output : *Program.getRelation("cfg_edge"))
    {
        gtirb::Addr Source, Destination;
        std::string Conditional, Indirect, Type;
        Output >> Source >> Destination >> Conditional >> Indirect >> Type;
        RequiredBlocks[Source] |= EdgeSource;
        RequiredBlocks[Destination] |= EdgeDestination;
    }
    for(auto &Output : *Program.getRelation("cfg_edge_to_top"))
    {
        gtirb::Addr Source;
        std::string Conditional, Type;
        Output >> Source >> Conditional >> Type;
        RequiredBlocks[Source] |= TopSource;
    }
    for(auto &Output : *Program.getRelation("cfg_edge_to_symbol"))
    {
        gtirb::Addr Source;
        std::string Name, Conditional, Indirect, Type;
        Output >> Source >> Name >> Conditional >> Indirect >> Type;
        RequiredBlocks[Source] |= SymbolSource;
        RequiredExternalSymbols[Name].insert(Source);
    }
    struct CFGBlockResolutionFailure
    {
        gtirb::Addr Address;
        uint8_t Roles;
        bool Ambiguous;
    };
    std::vector<CFGBlockResolutionFailure> ResolutionFailures;
    std::map<gtirb::Addr, const gtirb::CodeBlock *> ResolvedBlocks;
    size_t SkippedNonMaterialCfgAddresses = 0;
    for(const auto &[Address, Roles] : RequiredBlocks)
    {
        const gtirb::CodeBlock *Resolved = nullptr;
        size_t ExactCount = 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksAt(Address))
        {
            if(Block.getSize() == 0)
                continue;
            ++ExactCount;
            Resolved = &Block;
        }
        if(ExactCount == 1)
        {
            ResolvedBlocks.emplace(Address, Resolved);
            continue;
        }
        if(ExactCount > 1)
        {
            ResolutionFailures.push_back({Address, Roles, true});
            continue;
        }
        size_t ContainingCount = 0;
        for(const gtirb::CodeBlock &Block :
            Module.findCodeBlocksOn(Address))
        {
            if(!Block.getAddress() || Block.getSize() == 0)
                continue;
            const gtirb::Addr Begin = *Block.getAddress();
            if(!(Begin <= Address
                 && Address < Begin + Block.getSize()))
                continue;
            ++ContainingCount;
            Resolved = &Block;
        }
        if(ContainingCount == 1)
            ResolvedBlocks.emplace(Address, Resolved);
        else if(ContainingCount == 0)
            ++SkippedNonMaterialCfgAddresses;
        else
            ResolutionFailures.push_back({Address, Roles, true});
    }
    if(SkippedNonMaterialCfgAddresses != 0)
        std::cerr << "INFO: Skipped " << SkippedNonMaterialCfgAddresses
                  << " CFG addresses without a material positive CodeBlock\n";
    struct CFGSymbolResolutionFailure
    {
        std::string Name;
        size_t NamedSymbols;
        size_t ProxySymbols;
    };
    std::vector<CFGSymbolResolutionFailure> SymbolResolutionFailures;
    std::map<std::string, gtirb::Symbol *> ResolvedExternalSymbols;
    for(const auto &[Name, Sources] : RequiredExternalSymbols)
    {
        (void)Sources;
        size_t NamedSymbols = 0;
        std::vector<gtirb::Symbol *> ProxySymbols;
        for(gtirb::Symbol &Symbol : Module.findSymbols(Name))
        {
            ++NamedSymbols;
            if(Symbol.getReferent<gtirb::ProxyBlock>())
                ProxySymbols.push_back(&Symbol);
        }
        if(ProxySymbols.size() == 1)
            ResolvedExternalSymbols.emplace(Name, ProxySymbols.front());
        else
            SymbolResolutionFailures.push_back(
                {Name, NamedSymbols, ProxySymbols.size()});
    }
    if(!ResolutionFailures.empty() || !SymbolResolutionFailures.empty())
    {
        size_t Missing = 0, Ambiguous = 0;
        for(const CFGBlockResolutionFailure &Failure : ResolutionFailures)
        {
            Missing += !Failure.Ambiguous;
            Ambiguous += Failure.Ambiguous;
            std::cerr << "CFG_BLOCK_RESOLUTION_ERROR address="
                      << Failure.Address << " roles="
                      << static_cast<unsigned>(Failure.Roles)
                      << " class="
                      << (Failure.Ambiguous ? "ambiguous" : "missing")
                      << '\n';
        }
        size_t MissingSymbols = 0, AmbiguousSymbols = 0;
        for(const CFGSymbolResolutionFailure &Failure :
            SymbolResolutionFailures)
        {
            MissingSymbols += Failure.ProxySymbols == 0;
            AmbiguousSymbols += Failure.ProxySymbols > 1;
            std::cerr << "CFG_SYMBOL_RESOLUTION_ERROR name="
                      << Failure.Name << " named=" << Failure.NamedSymbols
                      << " proxies=" << Failure.ProxySymbols << " class="
                      << (Failure.ProxySymbols > 1 ? "ambiguous_proxy"
                                                   : "missing_proxy")
                      << '\n';
        }
        std::ostringstream Message;
        Message << "CFG block resolution failures="
                << ResolutionFailures.size() << " missing=" << Missing
                << " ambiguous=" << Ambiguous
                << " symbol_failures=" << SymbolResolutionFailures.size()
                << " symbol_missing=" << MissingSymbols
                << " symbol_ambiguous=" << AmbiguousSymbols;
        throw std::runtime_error(Message.str());
    }
    auto FindSourceBlock = [&](gtirb::Addr Address) -> const gtirb::CodeBlock * {
        auto Block = ResolvedBlocks.find(Address);
        return Block == ResolvedBlocks.end() ? nullptr : Block->second;
    };
    for(auto &Output : *Program.getRelation("cfg_edge"))
    {
        gtirb::Addr SrcAddr, DestAddr;
        std::string Conditional, Indirect, Type;
        Output >> SrcAddr >> DestAddr >> Conditional >> Indirect >> Type;

        const gtirb::CodeBlock *Src = FindSourceBlock(SrcAddr);
        auto DestBlock = ResolvedBlocks.find(DestAddr);
        if(!Src || DestBlock == ResolvedBlocks.end())
        {
            continue;
        }
        const gtirb::CodeBlock *Dest = DestBlock->second;

        auto IsConditional = Conditional == "true" ? gtirb::ConditionalEdge::OnTrue
                                                   : gtirb::ConditionalEdge::OnFalse;
        auto IsIndirect =
            Indirect == "true" ? gtirb::DirectEdge::IsIndirect : gtirb::DirectEdge::IsDirect;
        gtirb::EdgeType edgeType = getEdgeType(Type);

        auto E = addEdge(Src, Dest, Cfg);
        Cfg[*E] = std::make_tuple(IsConditional, IsIndirect, edgeType);
    }
    auto *TopBlock = Module.addProxyBlock(Context);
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
        auto Symbol = ResolvedExternalSymbols.find(Name);
        if(Symbol == ResolvedExternalSymbols.end())
            continue;
        gtirb::CfgNode *ExternalBlock =
            Symbol->second->getReferent<gtirb::ProxyBlock>();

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
                              Context, Module, Program, true, false);
                      });
    runTransformStage("recoverAnalyzerConditionalBranchTargetBlocks",
                      [&] {
                          recoverAnalyzerMissingFunctions(
                              Context, Module, Program, true);
                      });
    runTransformStage("canonicalizePeImageBaseSymbol",
                      [&] {
                          canonicalizePeImageBaseSymbol(Context, Module);
                      });
    std::vector<std::pair<gtirb::Addr, gtirb::Addr>> ExactTargetCodeSplits;
    std::vector<std::pair<gtirb::Addr, gtirb::Addr>> AnalyzerOwnedTransformBlocks;
    std::vector<gtirb::Addr> AnalyzerOwnerlessTransformBlocks;
    std::vector<ddisasm::exact_target::PlannedFunctionEntry>
        AnalyzerFunctionsToMaterialize;
    std::map<ddisasm::exact_target::StableId, gtirb::Symbol *>
        AnalyzerFunctionSymbols;
    runTransformStage("materializeExactPeSymbolicTargets",
                      [&] {
                          materializeExactPeSymbolicTargets(
                               Context, Module, Program,
                               ExactTargetCodeSplits,
                               AnalyzerOwnedTransformBlocks,
                               AnalyzerFunctionsToMaterialize,
                               AnalyzerFunctionSymbols);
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
    runTransformStage("materializeAnalyzerConditionalTargets",
                      [&] {
                           recoverAnalyzerX64PcRelativeOperands(
                                Context, Module, Program,
                                AnalyzerOwnedTransformBlocks,
                                AnalyzerOwnerlessTransformBlocks,
                                AnalyzerFunctionsToMaterialize,
                                AnalyzerFunctionSymbols);
                      });
    runTransformStage("recoverValidatedInlineRvaScalarData",
                      [&] {
                          recoverValidatedInlineRvaTableData(
                              Context, Module, Program, false, true);
                      });
    // These full analyzer relations have three late consumers above:
    // conditional-RET recovery, exact-target materialization, and the PCREL
    // planner.  Release them only after the last consumer has completed.
    runTransformStage("buildFunctions",
                      [&] {
                          buildFunctions(
                               Context, Module, Program, ExactTargetCodeSplits,
                               AnalyzerOwnedTransformBlocks,
                               AnalyzerOwnerlessTransformBlocks,
                               AnalyzerFunctionsToMaterialize,
                               AnalyzerFunctionSymbols);
                      });
    runTransformStage("purgeAnalyzerTransformRelations", [&] {
        purgeRelations(
            Program,
            {"analyzer_code_block",
             "analyzer_code_block_owner",
             "analyzer_instruction_extent",
             "analyzer_instruction_owner",
             "analyzer_conditional_branch",
             "analyzer_pcrel_input_summary",
             "analyzer_pcrel_target_instruction",
             "analyzer_intra_code_edge",
             "analyzer_exact_instruction",
             "analyzer_ghidra_instruction",
             "analyzer_alignment_data",
             "analyzer_pcrel_operand",
             "analyzer_pcrel_operand_final",
             "analyzer_pcrel_exact_instruction",
             "analyzer_pcrel_intra_code_edge",
             "analyzer_pcrel_runtime_function",
             "analyzer_conditional_branch_target_block_evidence"});
    });
    // This should be done after creating all the symbols.
    runTransformStage("connectSymbolsToBlocks",
                      [&] { connectSymbolsToBlocks(Context, Module, Program); });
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
    runTransformStage("finalizePeImageBaseSymbol",
                      [&] {
                          canonicalizePeImageBaseSymbol(Context, Module);
                      });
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
