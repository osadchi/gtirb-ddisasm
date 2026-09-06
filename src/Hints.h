//===- Hints.h --------------------------------------------------*- C++ -*-===//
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
#ifndef _HINTS_H_
#define _HINTS_H_
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

#include "gtirb-decoder/DatalogIO.h"

class HintsLoader
{
public:
    /**
    Load hints file from disk.
    */
    void read(const std::string& FileName, const std::set<std::string>& Namespaces);
    void readAnalyzerCodeBlocks(const std::string& FileName);
    void readAnalyzerInstructions(const std::string& FileName);
    // The full procedure lattice is consumed only by IA32 recovery. Other
    // listing evidence (including rel32 instruction runs) is always retained.
    void readAnalyzerIdaListing(const std::string& FileName,
                                bool EmitProcedureLattice = true);
    void readAnalyzerDataUnits(const std::string& FileName);
    void readAnalyzerStructuredData(const std::string& FileName);
    void readAnalyzerPtrSlots(const std::string& FileName);
    void readAnalyzerXrefs(const std::string& FileName);
    void readAnalyzerImports(const std::string& FileName);
    /**
    Inserts loaded hints into a souffle program

    Has no effect if read() was never called.
    */
    void insert(souffle::SouffleProgram& Program, const std::string& Namespace,
                bool Consume = false);

    /**
    Releases analyzer-only lookup tables after all analyzer files have been read.

    These tables are used to correlate the input files while loading hints and
    are not consulted by the analysis passes themselves.
    */
    void releaseAnalyzerScratch();

private:
    struct AnalyzerInstruction
    {
        uint64_t Va;
        uint64_t Size;
        uint32_t MnemonicId;
        bool InFunction;
        uint64_t FunctionOwner;
    };

    void addTuple(const std::string& Namespace, const std::string& RelationName,
                  uint32_t LineNumber, const std::string& Tuple);
    const AnalyzerInstruction* findAnalyzerInstruction(uint64_t Va) const;

    // map of (namespace -> map(relation name -> vector(pair(lineno, tuple text))))
    // Analyzer exports routinely contribute millions of tuples.  Contiguous
    // storage avoids one allocator node per textual tuple while the hints are
    // waiting to be copied into Souffle relations.
    std::unordered_map<std::string,
                       std::unordered_map<std::string,
                                          std::vector<std::pair<uint32_t, std::string>>>>
        HintsTable;
    // Analyzer exports can contain tens of millions of instructions.  Keep
    // their fixed-width lookup data contiguous instead of allocating one
    // unordered_map node (and a duplicate function-membership node) per row.
    std::vector<AnalyzerInstruction> AnalyzerInstructions;
    std::unordered_map<std::string, uint32_t> AnalyzerMnemonicIds;
    // Exact starts exported by the analyzer.  Function ownership only needs
    // to be materialized for these starts; emitting it for every instruction
    // needlessly duplicates millions of rows on large binaries.
    std::set<uint64_t> AnalyzerCodeBlockStarts;
    // Section names which the analyzer actually populated with code blocks.
    std::set<std::string> AnalyzerCodeSections;
    // Largest analyzer-populated code section.  IDA-only recovery is reserved
    // for secondary code sections where recursive analyzers are less complete.
    std::string AnalyzerPrimaryCodeSection;
    // Addresses that IDA rendered as individual numeric DB directives.  A
    // later Ghidra data-unit pass uses contiguous runs as strong anti-pointer
    // evidence without relying on program-specific addresses.
    std::set<uint64_t> AnalyzerIdaByteData;
};

#endif /* _HINTS_H_ */
