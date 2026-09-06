#pragma once

#include <gtirb/gtirb.hpp>
#include <cstdint>

namespace ddisasm
{
struct PeCodeOperandStats
{
    uint64_t ConvertedDifferences = 0;
    uint64_t RetypedBranchTargets = 0;
    uint64_t ReanchoredOperands = 0;
    uint64_t FilledBranches = 0;
    uint64_t FilledRipOperands = 0;
    uint64_t OffsetAliases = 0;
    uint64_t CfgEdges = 0;
    uint64_t CfgConflicts = 0;
    uint64_t BranchWidths = 0;
    uint64_t Conflicts = 0;
    uint64_t Unresolved = 0;
    uint64_t IncompleteBlocks = 0;
};

// Final, native PE32+ instruction-operand reconciliation. Consumes only live
// selected CodeBlocks, their raw bytes and symbols/CFG already in the Module.
// Does not change bytes, blocks, function ownership or existing valid operands.
PeCodeOperandStats repairPeX64CodeOperands(gtirb::Context &Context,
                                         gtirb::Module &Module);
}
