#pragma once
#include "PeCodeOperands.h"
#include <gtirb/gtirb.hpp>
#include <cstdint>

namespace ddisasm
{
struct PeControlEntryRecoveryStats
{
    uint64_t Candidates=0, Groups=0, Calls=0, Traps=0, ReboundSymbols=0;
    uint64_t ReanchoredExpressions=0, RejectedGeometry=0, RejectedEntries=0;
    uint64_t RecoveredFunctionEntries=0;
    uint64_t RejectedSymbols=0, RejectedFields=0;
    uint64_t PreservedDataEncodings=0;
};

// Repair selected native entries that previous block ownership cut apart.
// The bounded initial class is an INT3 entry or a complete direct CALL to an
// INT3 entry, surrounded only by fully decoded NOP/INT3 padding. No address
// list, analyzer type, return assumption, or reference IR is used.
PeControlEntryRecoveryStats recoverPeNativeControlEntries(gtirb::Context &,
                                                         gtirb::Module &);

struct PeNativeCodeRecoveryStats
{
    PeCodeOperandStats Operands, FinalOperands;
    PeControlEntryRecoveryStats Entries;
    uint64_t PromotedCodeAliases=0;
};

// Reconcile existing native operand expressions before planning ownership
// changes. An old target-source expression can otherwise veto its own target's
// repair. Revisit operands/CFG only if recovery actually changed ownership.
PeNativeCodeRecoveryStats repairPeNativeCode(gtirb::Context &, gtirb::Module &);
}
