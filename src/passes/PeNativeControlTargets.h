#pragma once

#include "BlockIntervalQuery.h"
#include <capstone/capstone.h>
#include <gtirb/gtirb.hpp>
#include <stdexcept>
#include <vector>

namespace ddisasm
{
struct PeNativeDirectControl
{
    const gtirb::CodeBlock *Owner;
    uint64_t Instruction, Next, Target;
    bool Call, Conditional;
    uint64_t Field;
    uint8_t Width;
};

struct PeNativeTerminal
{
    const gtirb::CodeBlock *Owner;
    uint64_t Instruction, Next;
    bool Fallthrough;
};

// Native incoming control evidence, independent of whether an earlier pass
// managed to create the corresponding CFG edge. Decode each selected owner
// once and publish nothing from partially decoded or ambiguous owners.
template<class Visitor, class TerminalVisitor>
void visitPeNativeDirectControls(const gtirb::Module &M, Visitor Visit,
                                 TerminalVisitor VisitTerminal)
{
    if(M.getISA()!=gtirb::ISA::X64 || M.getFileFormat()!=gtirb::FileFormat::PE) return;
    struct Decoder
    {
        csh D{0}; cs_insn *I{nullptr};
        Decoder()
        {
            if(cs_open(CS_ARCH_X86,CS_MODE_64,&D)!=CS_ERR_OK)
                throw std::runtime_error("native control decoder initialization");
            cs_option(D,CS_OPT_DETAIL,CS_OPT_ON); I=cs_malloc(D);
            if(!I) { cs_close(&D); throw std::bad_alloc(); }
        }
        ~Decoder() { cs_free(I,1); cs_close(&D); }
    } D;
    std::vector<PeNativeDirectControl> Found;
    for(auto &S:M.sections())
    {
        if(!S.isFlagSet(gtirb::SectionFlag::Executable)) continue;
        for(auto &B:S.code_blocks())
        {
            auto *BI=B.getByteInterval();
            if(!BI || !B.getAddress() || !B.getSize()
               || B.getDecodeMode()!=gtirb::DecodeMode::Default
               || B.getOffset()>BI->getInitializedSize()
               || B.getSize()>BI->getInitializedSize()-B.getOffset()) continue;
            const uint64_t Start=static_cast<uint64_t>(*B.getAddress());
            if(Start>UINT64_MAX-B.getSize()) continue;
            // Query the indexes directly. This also permits a const module and
            // avoids allocating two temporary owner vectors per instruction block.
            auto ambiguous=[&](auto Range) {
                for(const auto &Other:Range)
                    if(Other.getSize() && static_cast<const gtirb::Node*>(&Other)!=&B)
                        return true;
                return false;
            };
            if(ambiguous(BI->findCodeBlocksOn(gtirb::Addr(Start)))
               || ambiguous(BI->findCodeBlocksAt(gtirb::Addr(Start),gtirb::Addr(Start+B.getSize())))
               || ambiguous(BI->findDataBlocksOn(gtirb::Addr(Start)))
               || ambiguous(BI->findDataBlocksAt(gtirb::Addr(Start),gtirb::Addr(Start+B.getSize())))) continue;
            const uint8_t *Bytes=BI->template rawBytes<const uint8_t>()+B.getOffset();
            size_t Left=B.getSize(); uint64_t PC=Start; Found.clear();
            PeNativeTerminal Terminal{&B,Start,Start,false};
            while(Left && cs_disasm_iter(D.D,&Bytes,&Left,&PC,D.I))
            {
                const auto &X=D.I->detail->x86;
                const bool Call=cs_insn_group(D.D,D.I,CS_GRP_CALL);
                const bool Jump=cs_insn_group(D.D,D.I,CS_GRP_JUMP);
                if((Call || Jump) && X.op_count==1 && X.operands[0].type==X86_OP_IMM
                   && (X.encoding.imm_size==1 || X.encoding.imm_size==4))
                    Found.push_back({&B,D.I->address,PC,static_cast<uint64_t>(X.operands[0].imm),
                        Call,Jump && D.I->id!=X86_INS_JMP,
                        D.I->address+X.encoding.imm_offset,X.encoding.imm_size});
                Terminal={&B,D.I->address,PC,
                    !cs_insn_group(D.D,D.I,CS_GRP_RET) && D.I->id!=X86_INS_JMP
                    && D.I->id!=X86_INS_UD2 && D.I->id!=X86_INS_INT3};
            }
            if(!Left)
            {
                for(const auto &Control:Found) Visit(Control);
                VisitTerminal(Terminal);
            }
        }
    }
}

template<class Visitor>
void visitPeNativeDirectControls(const gtirb::Module &M, Visitor Visit)
{
    visitPeNativeDirectControls(M,Visit,[](const PeNativeTerminal &) {});
}
} // namespace ddisasm
