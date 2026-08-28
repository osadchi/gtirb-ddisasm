#include <gtest/gtest.h>
#include <souffle/CompiledSouffle.h>
#include <souffle/SouffleInterface.h>

#include <array>
#include <cstdlib>
#include <memory>
#include <sstream>
#include <string>
#include <utility>

#include "../gtirb-decoder/DatalogIO.h"
#include "../passes/DatalogAnalysisPass.h"
#include "../passes/Disassembler.h"

namespace
{
    class AnalyzerLifecyclePass final : public DatalogAnalysisPass
    {
    public:
        AnalyzerLifecyclePass()
        {
            Program.reset(souffle::ProgramFactory::newInstance("souffle_disasm_x86_64"));
        }

        std::string getName() const override
        {
            return "analyzer relation lifecycle test";
        }

    protected:
        std::string getSourceFilename() const override
        {
            return "src/datalog/main.dl";
        }

        void loadImpl(AnalysisPassResult &, const gtirb::Context &, const gtirb::Module &,
                      AnalysisPass *) override
        {
        }
    };

    std::string errors(const AnalysisPassResult &Result)
    {
        std::ostringstream Stream;
        for(const std::string &Error : Result.Errors)
            Stream << Error << '\n';
        return Stream.str();
    }
} // namespace

TEST(Unit_AnalyzerRelationLifecycle, ProductionPassKeepsAnalyzerInputsThroughTransform)
{
    gtirb::Context Context;
    gtirb::IR *Ir = gtirb::IR::Create(Context);
    gtirb::Module *Module = Ir->addModule(Context, "lifecycle-test");
    Module->setFileFormat(gtirb::FileFormat::PE);
    Module->setISA(gtirb::ISA::X64);
    Module->setByteOrder(gtirb::ByteOrder::Little);

    AnalyzerLifecyclePass Pass;
    souffle::SouffleProgram &Program = Pass.getProgram();

    const std::array<std::pair<const char *, const char *>, 12> Facts = {{
        {"analyzer_code_block", "0x140001000\t2\n"},
        {"analyzer_code_block_owner", "0x140001000\t2\t0x140001000\n"},
        {"analyzer_instruction_extent", "0x140001000\t2\n"},
        {"analyzer_instruction_owner", "0x140001000\t2\t0x140001000\n"},
        {"analyzer_conditional_branch",
         "0x140001000\t2\t0x140001001\t1\t0x140001004\t0x75\t0x140001000\n"},
        {"analyzer_pcrel_input_summary", "1\t1\t1\n"},
        {"analyzer_pcrel_target_instruction", "0x140001004\t1\n"},
        {"analyzer_intra_code_edge", "0x140001000\t0x140001004\n"},
        {"analyzer_exact_instruction", "0x140001000\t2\n"},
        {"analyzer_ghidra_instruction", "0x140001000\t2\n"},
        {"analyzer_alignment_data", "0x140001004\t4\t.text\t204\n"},
        {"analyzer_pcrel_operand", "0x140001001\t0x140001004\t0x140001000\t2\tjcc8\n"},
    }};

    for(const auto &[Name, Text] : Facts)
    {
        souffle::Relation *Relation = Program.getRelation(Name);
        ASSERT_NE(Relation, nullptr) << Name;
        ASSERT_TRUE(DatalogIO::insertTuple(Text, Program, Relation)) << Name;
        ASSERT_EQ(Relation->size(), 1u) << Name;
    }

    // DatalogAnalysisPass selects runAll(..., prune=true) because neither
    // debug relations nor SouffleOutputs are enabled. This also covers the
    // analysis-to-transform lifecycle around the generated program.
    const AnalysisPassResult Analysis = Pass.analyze(*Module);
    ASSERT_TRUE(Analysis.Errors.empty()) << errors(Analysis);
    const AnalysisPassResult Transform = Pass.transform(Context, *Module);
    ASSERT_TRUE(Transform.Errors.empty()) << errors(Transform);

    for(const auto &[Name, Text] : Facts)
    {
        const souffle::Relation *Relation = Program.getRelation(Name);
        ASSERT_NE(Relation, nullptr) << Name;
        EXPECT_EQ(Relation->size(), 1u)
            << Name << " was unavailable after DatalogAnalysisPass transform";
    }
}

TEST(Unit_AnalyzerRelationLifecycle,
     PcRelativeLastPrepareFaultLeavesProductionModuleByteIdentical)
{
    gtirb::Context Context;
    gtirb::IR *Ir = gtirb::IR::Create(Context);
    gtirb::Module *Module = Ir->addModule(Context, "pcrel-fault");
    Module->setFileFormat(gtirb::FileFormat::PE);
    Module->setISA(gtirb::ISA::X64);
    Module->setByteOrder(gtirb::ByteOrder::Little);
    Module->setPreferredAddr(gtirb::Addr(0x1000));
    gtirb::Section *Section = Module->addSection(Context, ".text");
    const std::array<uint8_t, 0x20> Bytes = {
        0x48, 0x8d, 0x05, 0x09, 0x00, 0x00, 0x00,
    };
    gtirb::ByteInterval *Interval = Section->addByteInterval(
        Context, gtirb::Addr(0x1000), Bytes.begin(), Bytes.end(),
        Bytes.size(), Bytes.size());
    Section->addFlag(gtirb::SectionFlag::Loaded);
    Section->addFlag(gtirb::SectionFlag::Readable);
    Section->addFlag(gtirb::SectionFlag::Executable);
    Section->addFlag(gtirb::SectionFlag::Initialized);
    gtirb::CodeBlock *Code =
        Interval->addBlock<gtirb::CodeBlock>(Context, 0, 0x10);
    gtirb::DataBlock *Data =
        Interval->addBlock<gtirb::DataBlock>(Context, 0x10, 0x10);
    gtirb::Symbol *Function =
        Module->addSymbol(Context, gtirb::Addr(0x1000), "FUN_1000");
    Function->setReferent(Code);
    gtirb::Symbol *ImageBase =
        Module->addSymbol(Context, gtirb::Addr(0x1000), "__ImageBase");
    gtirb::Symbol *Target =
        Module->addSymbol(Context, gtirb::Addr(0x1010), "target_data");
    Target->setReferent(Data);
    (void)ImageBase;

    AnalyzerLifecyclePass Pass;
    souffle::SouffleProgram &Program = Pass.getProgram();
    const std::array<std::pair<const char *, const char *>, 8> Facts = {{
        {"analyzer_pcrel_operand_final",
         "0x1003\t0x1010\t0x1000\t7\tdata\n"},
        {"analyzer_pcrel_input_summary", "1\t0\t0\n"},
        {"analyzer_pcrel_exact_instruction", "0x1000\t7\n"},
        {"analyzer_exact_instruction", "0x1000\t7\n"},
        {"analyzer_instruction_extent", "0x1000\t7\n"},
        {"analyzer_instruction_owner", "0x1000\t7\t0x1000\n"},
        {"analyzer_code_block_owner", "0x1000\t16\t0x1000\n"},
        {"analyzer_code_block", "0x1000\t16\n"},
    }};
    for(const auto &[Name, Text] : Facts)
    {
        souffle::Relation *Relation = Program.getRelation(Name);
        ASSERT_NE(Relation, nullptr) << Name;
        ASSERT_TRUE(DatalogIO::insertTuple(Text, Program, Relation)) << Name;
    }
    souffle::Relation *FunctionNames =
        Program.getRelation("function_inference.function_entry_name");
    ASSERT_NE(FunctionNames, nullptr);
    ASSERT_TRUE(DatalogIO::insertTuple(
        "0x1000\tFUN_1000\n", Program, FunctionNames));

    std::ostringstream BeforeStream(std::ios::binary);
    Ir->save(BeforeStream);
    const std::string Before = BeforeStream.str();
#if defined(_WIN32)
    _putenv_s("DDISASM_PCREL_PREPARE_FAULT_INDEX",
              "18446744073709551615");
#else
    setenv("DDISASM_PCREL_PREPARE_FAULT_INDEX",
           "18446744073709551615", 1);
#endif
    std::vector<std::pair<gtirb::Addr, gtirb::Addr>> OwnedBlocks;
    EXPECT_THROW(
        recoverAnalyzerX64PcRelativeOperandsForTest(
            Context, *Module, Program, OwnedBlocks),
        std::runtime_error);
#if defined(_WIN32)
    _putenv_s("DDISASM_PCREL_PREPARE_FAULT_INDEX", "");
#else
    unsetenv("DDISASM_PCREL_PREPARE_FAULT_INDEX");
#endif
    std::ostringstream AfterStream(std::ios::binary);
    Ir->save(AfterStream);
    EXPECT_EQ(AfterStream.str(), Before);
    EXPECT_TRUE(OwnedBlocks.empty());
}
