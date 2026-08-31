//===- PeUnwindMetadata.cpp ------------------------------------*- C++ -*-===//

#include "PeUnwindMetadata.h"

#include "../AuxDataSchema.h"

#include <capstone/capstone.h>

#include <algorithm>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <tuple>
#include <vector>

namespace ddisasm
{
namespace
{
constexpr uint64_t MaxCanonicalPrologSize = 0xff;

struct IntervalView
{
    uint64_t Begin{0};
    uint64_t End{0};
    gtirb::ByteInterval *Interval{nullptr};
};

class MutableByteReader
{
  public:
    explicit MutableByteReader(gtirb::Module &Module)
    {
        for(gtirb::ByteInterval &Interval : Module.byte_intervals())
        {
            if(!Interval.getAddress() || Interval.getInitializedSize() == 0)
            {
                continue;
            }
            const uint64_t Begin = static_cast<uint64_t>(*Interval.getAddress());
            const uint64_t Size = Interval.getInitializedSize();
            if(Begin <= std::numeric_limits<uint64_t>::max() - Size)
            {
                Views.push_back({Begin, Begin + Size, &Interval});
            }
        }
        std::sort(Views.begin(), Views.end(),
                  [](const auto &Left, const auto &Right) {
                      return std::tie(Left.Begin, Left.End)
                           < std::tie(Right.Begin, Right.End);
                  });
    }

    std::optional<uint64_t> read(uint64_t Address, uint64_t Size) const
    {
        const IntervalView *View = find(Address, Size);
        if(!View || Size == 0 || Size > 8)
        {
            return std::nullopt;
        }
        const uint8_t *Bytes = View->Interval->rawBytes<const uint8_t>()
                             + (Address - View->Begin);
        uint64_t Value = 0;
        for(uint64_t Index = 0; Index < Size; ++Index)
        {
            Value |= uint64_t{Bytes[Index]} << (8 * Index);
        }
        return Value;
    }

    std::optional<std::pair<gtirb::ByteInterval *, uint64_t>> location(
        uint64_t Address) const
    {
        const IntervalView *View = find(Address, 1);
        if(!View)
        {
            return std::nullopt;
        }
        return std::make_pair(View->Interval, Address - View->Begin);
    }

    std::vector<uint8_t> bytes(uint64_t Address, uint64_t Size) const
    {
        const IntervalView *View = find(Address, Size);
        if(!View)
        {
            return {};
        }
        const uint8_t *Begin = View->Interval->rawBytes<const uint8_t>()
                             + (Address - View->Begin);
        return std::vector<uint8_t>(Begin, Begin + Size);
    }

  private:
    const IntervalView *find(uint64_t Address, uint64_t Size) const
    {
        if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
        {
            return nullptr;
        }
        auto It = std::upper_bound(
            Views.begin(), Views.end(), Address,
            [](uint64_t Value, const IntervalView &View) {
                return Value < View.Begin;
            });
        if(It == Views.begin())
        {
            return nullptr;
        }
        --It;
        return It->Begin <= Address && Address + Size <= It->End ? &*It
                                                                  : nullptr;
    }

    std::vector<IntervalView> Views;
};

bool redundantRexPush(const MutableByteReader &Reader, uint64_t Address)
{
    const auto Bytes = Reader.read(Address, 2);
    if(!Bytes)
    {
        return false;
    }
    const uint8_t Rex = static_cast<uint8_t>(*Bytes);
    const uint8_t Opcode = static_cast<uint8_t>(*Bytes >> 8);
    return Rex >= 0x40 && Rex <= 0x4f && (Rex & 1) == 0
        && Opcode >= 0x50 && Opcode <= 0x57;
}

uint64_t unwindSlotWidth(uint8_t Version, uint8_t Opcode, uint8_t OpInfo)
{
    if(Opcode == 1)
    {
        return OpInfo == 0 ? 2 : OpInfo == 1 ? 3 : 0;
    }
    if(Opcode == 4 || Opcode == 8)
    {
        return 2;
    }
    if(Opcode == 5 || Opcode == 9)
    {
        return 3;
    }
    if(Opcode == 6 && Version >= 2)
    {
        return 1;
    }
    return Opcode == 0 || Opcode == 2 || Opcode == 3 || Opcode == 10 ? 1
                                                                      : 0;
}

bool safeCanonicalProlog(csh Handle, const MutableByteReader &Reader,
                         uint64_t Address, uint64_t Size)
{
    const std::vector<uint8_t> Bytes = Reader.bytes(Address, Size);
    if(Bytes.size() != Size)
    {
        return false;
    }
    cs_insn *RawInstructions = nullptr;
    const size_t Count = cs_disasm(Handle, Bytes.data(), Bytes.size(), Address,
                                   0, &RawInstructions);
    if(Count == 0 || !RawInstructions
       || RawInstructions[0].id != X86_INS_PUSH
       || RawInstructions[0].size != 2)
    {
        if(RawInstructions)
        {
            cs_free(RawInstructions, Count);
        }
        return false;
    }

    uint64_t Covered = 0;
    bool Safe = true;
    for(size_t Index = 0; Index < Count; ++Index)
    {
        const cs_insn &Instruction = RawInstructions[Index];
        if(Instruction.address != Address + Covered || !Instruction.detail)
        {
            Safe = false;
            break;
        }
        Covered += Instruction.size;
        if(Index == 0)
        {
            continue;
        }

        const cs_x86 &X86 = Instruction.detail->x86;
        for(uint8_t Prefix : X86.prefix)
        {
            if(Prefix != 0)
            {
                Safe = false;
            }
        }
        if(X86.rex == 0x40
           || ((Instruction.id == X86_INS_PUSH
                || Instruction.id == X86_INS_POP)
               && X86.rex != 0 && (X86.rex & 1) == 0))
        {
            Safe = false;
        }
        if(!Safe)
        {
            break;
        }

        const bool IsJump =
            cs_insn_group(Handle, &Instruction, CS_GRP_JUMP);
        const bool IsCall =
            cs_insn_group(Handle, &Instruction, CS_GRP_CALL);
        const bool IsReturn =
            cs_insn_group(Handle, &Instruction, CS_GRP_RET);
        if(IsJump || IsCall)
        {
            if(X86.op_count != 1 || X86.operands[0].type != X86_OP_IMM)
            {
                Safe = false;
                break;
            }
            if(IsCall)
            {
                Safe = Instruction.size == 5 && Instruction.bytes[0] == 0xe8;
            }
            else
            {
                const uint64_t Target = X86.operands[0].imm;
                const bool LocalTarget =
                    Address <= Target && Target <= Address + Size;
                const bool Rel8 =
                    Instruction.size == 2
                    && (Instruction.bytes[0] == 0xeb
                        || (Instruction.bytes[0] >= 0x70
                            && Instruction.bytes[0] <= 0x7f));
                const bool Rel32 =
                    (Instruction.size == 5 && Instruction.bytes[0] == 0xe9)
                    || (Instruction.size == 6
                        && Instruction.bytes[0] == 0x0f
                        && Instruction.bytes[1] >= 0x80
                        && Instruction.bytes[1] <= 0x8f);
                Safe = LocalTarget && (Rel8 || Rel32);
            }
        }
        else if(IsReturn)
        {
            Safe = (Instruction.size == 1 && Instruction.bytes[0] == 0xc3)
                || (Instruction.size == 3 && Instruction.bytes[0] == 0xc2);
        }
        if(!Safe)
        {
            break;
        }
    }
    cs_free(RawInstructions, Count);
    return Safe && Covered == Size;
}

struct BytePatch
{
    gtirb::ByteInterval *Interval{nullptr};
    uint64_t Offset{0};
    uint8_t Value{0};
};

} // namespace

PeUnwindRepairStats repairPeX64CanonicalUnwindMetadata(gtirb::Module &Module)
{
    PeUnwindRepairStats Stats;
    if(Module.getFileFormat() != gtirb::FileFormat::PE
       || Module.getISA() != gtirb::ISA::X64)
    {
        Stats.Diagnostic = "canonical unwind repair requires PE32+ x64";
        return Stats;
    }
    const auto *Directories =
        Module.getAuxData<gtirb::schema::PeDataDirectories>();
    if(!Directories)
    {
        Stats.Diagnostic = "PE data directories are absent";
        return Stats;
    }

    std::optional<std::pair<uint64_t, uint64_t>> ExceptionDirectory;
    for(const auto &[Type, Address, Size] : *Directories)
    {
        if(Type != "EXCEPTION_TABLE")
        {
            continue;
        }
        if(ExceptionDirectory)
        {
            Stats.Diagnostic = "multiple PE exception directories";
            return Stats;
        }
        ExceptionDirectory = std::make_pair(Address, Size);
    }
    if(!ExceptionDirectory || ExceptionDirectory->second == 0
       || ExceptionDirectory->second % 12 != 0)
    {
        Stats.Diagnostic = "invalid PE exception directory";
        return Stats;
    }

    MutableByteReader Reader(Module);
    const uint64_t ImageBase =
        static_cast<uint64_t>(Module.getPreferredAddr());
    std::map<uint32_t, std::vector<uint64_t>> Owners;
    for(uint64_t Offset = 0; Offset < ExceptionDirectory->second; Offset += 12)
    {
        const auto BeginRva =
            Reader.read(ExceptionDirectory->first + Offset, 4);
        const auto EndRva =
            Reader.read(ExceptionDirectory->first + Offset + 4, 4);
        const auto UnwindRva =
            Reader.read(ExceptionDirectory->first + Offset + 8, 4);
        if(!BeginRva || !EndRva || !UnwindRva || *BeginRva >= *EndRva
           || *UnwindRva == 0
           || *BeginRva > std::numeric_limits<uint32_t>::max()
           || *UnwindRva > std::numeric_limits<uint32_t>::max())
        {
            Stats.Diagnostic = "invalid RUNTIME_FUNCTION row";
            return Stats;
        }
        Owners[static_cast<uint32_t>(*UnwindRva) & ~uint32_t{3}].push_back(
            ImageBase + *BeginRva);
        ++Stats.RuntimeFunctions;
    }

    csh Handle = 0;
    if(cs_open(CS_ARCH_X86, CS_MODE_64, &Handle) != CS_ERR_OK)
    {
        Stats.Diagnostic = "cannot initialize x64 decoder";
        return Stats;
    }
    cs_option(Handle, CS_OPT_DETAIL, CS_OPT_ON);

    std::vector<BytePatch> Patches;
    std::set<std::pair<gtirb::UUID, uint64_t>> PatchedLocations;
    for(const auto &[UnwindRva, RecordOwners] : Owners)
    {
        size_t RedundantOwners = 0;
        for(uint64_t Owner : RecordOwners)
        {
            RedundantOwners += redundantRexPush(Reader, Owner) ? 1 : 0;
        }
        if(RedundantOwners == 0)
        {
            continue;
        }
        Stats.CandidateUses += RedundantOwners;
        ++Stats.CandidateRecords;
        if(RedundantOwners != RecordOwners.size())
        {
            ++Stats.SkippedMixedOwners;
            continue;
        }

        const uint64_t Address = ImageBase + UnwindRva;
        const auto VersionFlags = Reader.read(Address, 1);
        const auto PrologSize = Reader.read(Address + 1, 1);
        const auto CodeCount = Reader.read(Address + 2, 1);
        if(!VersionFlags || !PrologSize || !CodeCount
           || (*VersionFlags & 7) != 1 || *PrologSize == 0
           || *PrologSize > MaxCanonicalPrologSize)
        {
            ++Stats.SkippedShape;
            continue;
        }

        bool EncodingSafe = true;
        for(uint64_t Owner : RecordOwners)
        {
            EncodingSafe &=
                safeCanonicalProlog(Handle, Reader, Owner, *PrologSize);
        }
        if(!EncodingSafe)
        {
            ++Stats.SkippedEncoding;
            continue;
        }

        struct Edit
        {
            uint64_t Address;
            uint8_t Value;
        };
        std::vector<Edit> RecordEdits = {
            {Address + 1, static_cast<uint8_t>(*PrologSize - 1)}};
        uint64_t Slot = 0;
        uint64_t PreviousCodeOffset =
            std::numeric_limits<uint64_t>::max();
        while(Slot < *CodeCount)
        {
            const auto CodeOffset = Reader.read(Address + 4 + Slot * 2, 1);
            const auto Packed = Reader.read(Address + 5 + Slot * 2, 1);
            if(!CodeOffset || !Packed || *CodeOffset == 0
               || *CodeOffset > *PrologSize
               || *CodeOffset > PreviousCodeOffset)
            {
                EncodingSafe = false;
                break;
            }
            PreviousCodeOffset = *CodeOffset;
            const uint8_t Opcode = static_cast<uint8_t>(*Packed) & 0xf;
            const uint8_t OpInfo = static_cast<uint8_t>(*Packed) >> 4;
            const uint64_t Width = unwindSlotWidth(1, Opcode, OpInfo);
            if(Width == 0 || Slot + Width > *CodeCount)
            {
                EncodingSafe = false;
                break;
            }
            RecordEdits.push_back(
                {Address + 4 + Slot * 2,
                 static_cast<uint8_t>(*CodeOffset - 1)});
            Slot += Width;
        }
        if(!EncodingSafe)
        {
            ++Stats.SkippedShape;
            continue;
        }

        std::vector<BytePatch> Planned;
        for(const Edit &Item : RecordEdits)
        {
            const auto Location = Reader.location(Item.Address);
            if(!Location
               || !PatchedLocations
                       .insert({Location->first->getUUID(), Location->second})
                       .second)
            {
                EncodingSafe = false;
                break;
            }
            Planned.push_back(
                {Location->first, Location->second, Item.Value});
        }
        if(!EncodingSafe)
        {
            ++Stats.SkippedShape;
            for(const BytePatch &Item : Planned)
            {
                PatchedLocations.erase(
                    {Item.Interval->getUUID(), Item.Offset});
            }
            continue;
        }
        Patches.insert(Patches.end(), Planned.begin(), Planned.end());
        ++Stats.PatchedRecords;
    }
    cs_close(&Handle);

    for(const BytePatch &Patch : Patches)
    {
        Patch.Interval->rawBytes<uint8_t>()[Patch.Offset] = Patch.Value;
    }
    Stats.PatchedBytes = Patches.size();
    Stats.Applied = true;
    std::ostringstream Message;
    Message << "repaired canonical x64 unwind metadata: records="
            << Stats.PatchedRecords << " bytes=" << Stats.PatchedBytes;
    Stats.Diagnostic = Message.str();
    return Stats;
}

} // namespace ddisasm
