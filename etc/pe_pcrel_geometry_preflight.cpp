#include "../src/AuxDataSchema.h"
#include "../src/passes/PcRelativePreflight.h"

#include <gtirb/gtirb.hpp>

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <limits>
#include <map>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace
{
struct Span
{
    uint64_t Begin;
    uint64_t End;
};

class RangeIndex
{
public:
    explicit RangeIndex(std::vector<Span> Values) : Spans(std::move(Values))
    {
        std::sort(Spans.begin(), Spans.end(), [](const Span &Left, const Span &Right) {
            return std::tie(Left.Begin, Left.End) < std::tie(Right.Begin, Right.End);
        });
        uint64_t Maximum = 0;
        Prefix.reserve(Spans.size());
        for(const Span &Value : Spans)
        {
            Maximum = std::max(Maximum, Value.End);
            Prefix.push_back(Maximum);
        }
    }

    size_t containing(uint64_t Begin, uint64_t End) const
    {
        size_t High = static_cast<size_t>(std::upper_bound(
            Spans.begin(), Spans.end(), Begin,
            [](uint64_t Value, const Span &Item) { return Value < Item.Begin; })
            - Spans.begin());
        size_t Count = 0;
        while(High != 0 && Prefix[High - 1] >= End)
        {
            const Span &Item = Spans[--High];
            Count += Item.Begin <= Begin && Item.End >= End;
        }
        return Count;
    }

    size_t exactStart(uint64_t Address) const
    {
        const auto Low = std::lower_bound(
            Spans.begin(), Spans.end(), Address,
            [](const Span &Item, uint64_t Value) { return Item.Begin < Value; });
        const auto High = std::upper_bound(
            Spans.begin(), Spans.end(), Address,
            [](uint64_t Value, const Span &Item) { return Value < Item.Begin; });
        return static_cast<size_t>(High - Low);
    }

    size_t overlap(uint64_t Begin, uint64_t End) const
    {
        size_t High = static_cast<size_t>(std::lower_bound(
            Spans.begin(), Spans.end(), End,
            [](const Span &Item, uint64_t Value) { return Item.Begin < Value; })
            - Spans.begin());
        size_t Count = 0;
        while(High != 0 && Prefix[High - 1] > Begin)
        {
            const Span &Item = Spans[--High];
            Count += Item.Begin < End && Begin < Item.End;
        }
        return Count;
    }

    bool materializable(uint64_t Address, uint64_t Size) const
    {
        if(Size == 0 || Address > std::numeric_limits<uint64_t>::max() - Size)
            return false;
        const uint64_t End = Address + Size;
        const size_t Exact = exactStart(Address);
        if(Exact > 1)
            return false;
        if(Exact == 1)
            return containing(Address, End) == 1;
        const size_t Containing = containing(Address, End);
        if(Containing > 1)
            return false;
        if(Containing == 1)
            return true;
        // Exact analyzer bytes/boundary permit the production pass to
        // repartition stale CodeBlock boundaries atomically.
        return true;
    }

private:
    std::vector<Span> Spans;
    std::vector<uint64_t> Prefix;
};

uint64_t parseInteger(const std::string &Text)
{
    size_t Used = 0;
    const uint64_t Value = std::stoull(Text, &Used, 0);
    if(Used != Text.size())
        throw std::runtime_error("invalid integer in fact cache: " + Text);
    return Value;
}

std::vector<std::string> split(const std::string &Line)
{
    std::vector<std::string> Result;
    std::stringstream Stream(Line);
    std::string Field;
    while(std::getline(Stream, Field, '\t'))
        Result.push_back(std::move(Field));
    if(!Line.empty() && Line.back() == '\t')
        Result.emplace_back();
    return Result;
}

bool isCodeTarget(const std::string &Kind)
{
    return Kind == "call" || Kind == "jump" || Kind == "jcc8"
        || Kind == "jcc32";
}

gtirb::ByteInterval *findInterval(gtirb::Module &Module,
                                  uint64_t Address, uint64_t Size)
{
    gtirb::ByteInterval *Result = nullptr;
    for(gtirb::ByteInterval &Interval :
        Module.findByteIntervalsOn(gtirb::Addr(Address)))
    {
        if(!Interval.getAddress()
           || Address + Size
                  > static_cast<uint64_t>(*Interval.getAddress())
                        + Interval.getSize())
            continue;
        if(Result && Result != &Interval)
            return nullptr;
        Result = &Interval;
    }
    return Result;
}

} // namespace

int main(int Argc, char **Argv)
{
    if(Argc != 5)
    {
        std::cerr << "usage: pe_pcrel_geometry_preflight FACTS GTIRB LEDGER SUMMARY\n";
        return 1;
    }
    const std::string FactsPath = Argv[1];
    const std::string GtirbPath = Argv[2];
    const std::string LedgerPath = Argv[3];
    const std::string SummaryPath = Argv[4];

    gtirb::AuxDataContainer::registerAuxDataType<
        gtirb::schema::SymbolicExpressionSizes>();
    gtirb::Context Context;
    std::ifstream Input(GtirbPath, std::ios::binary);
    if(!Input)
        throw std::runtime_error("cannot open saved GTIRB");
    auto Loaded = gtirb::IR::load(Context, Input);
    if(!Loaded)
        throw std::runtime_error("cannot load saved GTIRB");
    gtirb::IR *Ir = *Loaded;
    if(std::distance(Ir->modules().begin(), Ir->modules().end()) != 1)
        throw std::runtime_error("saved GTIRB must contain one module");
    gtirb::Module &Module = *Ir->modules().begin();

    std::vector<Span> CodeSpans, DataSpans, IntervalSpans;
    for(gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(!Interval.getAddress())
            continue;
        const uint64_t Base = static_cast<uint64_t>(*Interval.getAddress());
        IntervalSpans.push_back({Base, Base + Interval.getSize()});
        for(gtirb::CodeBlock &Block : Interval.code_blocks())
        {
            if(Block.getAddress() && Block.getSize() != 0)
            {
                const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
                CodeSpans.push_back({Begin, Begin + Block.getSize()});
            }
        }
        for(gtirb::DataBlock &Block : Interval.data_blocks())
        {
            if(Block.getAddress() && Block.getSize() != 0)
            {
                const uint64_t Begin = static_cast<uint64_t>(*Block.getAddress());
                DataSpans.push_back({Begin, Begin + Block.getSize()});
            }
        }
    }
    const RangeIndex Code(std::move(CodeSpans));
    const RangeIndex Data(std::move(DataSpans));
    const RangeIndex Intervals(std::move(IntervalSpans));
    uint64_t FirstMappedAddress = std::numeric_limits<uint64_t>::max();
    for(const gtirb::ByteInterval &Interval : Module.byte_intervals())
    {
        if(Interval.getAddress())
            FirstMappedAddress = std::min(
                FirstMappedAddress,
                static_cast<uint64_t>(*Interval.getAddress()));
    }
    const auto *Sizes =
        Module.getAuxData<gtirb::schema::SymbolicExpressionSizes>();
    bool HasImageBaseSymbol = false;
    for(const gtirb::Symbol &Symbol : Module.findSymbols("__ImageBase"))
        HasImageBaseSymbol = true;
    std::cerr << "PCREL geometry image base: preferred=0x" << std::hex
              << static_cast<uint64_t>(Module.getPreferredAddr()) << std::dec
              << " symbol=" << HasImageBaseSymbol
              << " symexpr_sizes=" << (Sizes ? Sizes->size() : 0) << "\n";

    std::ifstream Facts(FactsPath);
    std::ofstream Ledger(LedgerPath, std::ios::binary | std::ios::trunc);
    if(!Facts || !Ledger)
        throw std::runtime_error("cannot open facts/ledger");
    std::string Line;
    std::getline(Facts, Line);
    Ledger << "source\tsize\toperand\twidth\ttarget\towner\tfailure_class"
              "\tsource_code_exact\tsource_code_containing\tsource_code_overlap"
              "\ttarget_code_exact\ttarget_code_containing\ttarget_code_overlap"
              "\ttarget_data_containing\n";
    uint64_t Total = 0, Create = 0, Replace = 0, Keep = 0, Failures = 0;
    std::map<std::string, uint64_t> FailureCounts;
    while(std::getline(Facts, Line))
    {
        if(Line.empty())
            continue;
        const auto Fields = split(Line);
        if(Fields.size() != 9)
            throw std::runtime_error("invalid fact-cache row");
        const uint64_t Source = parseInteger(Fields[0]);
        const uint64_t Size = parseInteger(Fields[1]);
        const uint64_t Operand = parseInteger(Fields[2]);
        const uint64_t Width = parseInteger(Fields[3]);
        const uint64_t Target = parseInteger(Fields[4]);
        const std::string &Kind = Fields[5];
        const uint64_t TargetSize = parseInteger(Fields[7]);
        const std::string &Owner = Fields[8];
        ++Total;

        std::vector<std::string> Classes;
        if(Intervals.containing(Operand, Operand + Width) != 1)
            Classes.emplace_back("operand_interval_invalid");
        if(!Code.materializable(Source, Size))
            Classes.emplace_back("source_span_not_materializable");
        const bool CodeTarget = isCodeTarget(Kind);
        if(CodeTarget)
        {
            if(TargetSize == 0)
                Classes.emplace_back("target_missing_instruction_boundary");
            else if(!Code.materializable(Target, TargetSize))
                Classes.emplace_back("target_span_not_materializable");
        }
        else if(Data.containing(Target, Target + 1) != 1
                && Code.containing(Target, Target + 1) != 1
                && !(HasImageBaseSymbol
                     && Target >= static_cast<uint64_t>(Module.getPreferredAddr())
                     && Target < FirstMappedAddress))
            Classes.emplace_back("target_anchor_not_materializable");

        ddisasm::pcrel::ExistingExpressionEvidence Expression;
        gtirb::ByteInterval *Interval = findInterval(Module, Operand, Width);
        if(Interval && Interval->getAddress())
        {
            const uint64_t Offset =
                Operand - static_cast<uint64_t>(*Interval->getAddress());
            size_t Count = 0;
            for(auto Element : Interval->findSymbolicExpressionsAtOffset(Offset))
            {
                if(Element.getOffset() != Offset)
                    continue;
                ++Count;
                Expression.Exists = true;
                const auto *Value = std::get_if<gtirb::SymAddrConst>(
                    &Element.getSymbolicExpression());
                Expression.SymAddrConst = Value != nullptr;
                if(!Value || !Value->Sym || !Value->Sym->getAddress())
                    continue;
                Expression.ExactAnchor =
                    static_cast<uint64_t>(*Value->Sym->getAddress())
                        + Value->Offset
                    == Target;
                Expression.ExpectedAddend =
                    !CodeTarget || Value->Offset == 0;
                Expression.OnlyPcRelAttribute =
                    Value->Attributes.size() == 1
                    && Value->Attributes.count(gtirb::SymAttribute::PCREL) != 0;
                const gtirb::Offset Key(Interval->getUUID(), Offset);
                Expression.ExpectedWidth =
                    Sizes && Sizes->count(Key) != 0
                    && Sizes->at(Key) == Width;
                const auto *TargetBlock =
                    Value->Sym->getReferent<gtirb::CodeBlock>();
                Expression.ExactCodeReferent =
                    !Value->Sym->getAtEnd() && TargetBlock
                    && TargetBlock->getAddress()
                    && static_cast<uint64_t>(*TargetBlock->getAddress()) == Target;
            }
            Expression.Single = Count == 1;
        }
        switch(ddisasm::pcrel::expressionAction(Expression, CodeTarget))
        {
        case ddisasm::pcrel::ExpressionAction::Create: ++Create; break;
        case ddisasm::pcrel::ExpressionAction::Replace: ++Replace; break;
        case ddisasm::pcrel::ExpressionAction::Keep: ++Keep; break;
        }

        for(const std::string &Failure : Classes)
        {
            ++Failures;
            ++FailureCounts[Failure];
            Ledger << Fields[0] << '\t' << Fields[1] << '\t' << Fields[2]
                   << '\t' << Fields[3] << '\t' << Fields[4] << '\t'
                   << Owner << '\t' << Failure << '\t'
                   << Code.exactStart(Source) << '\t'
                   << Code.containing(Source, Source + Size) << '\t'
                   << Code.overlap(Source, Source + Size) << '\t'
                   << Code.exactStart(Target) << '\t'
                   << Code.containing(Target, Target + std::max<uint64_t>(1, TargetSize))
                   << '\t'
                   << Code.overlap(Target, Target + std::max<uint64_t>(1, TargetSize))
                   << '\t' << Data.containing(Target, Target + 1) << '\n';
        }
    }
    std::ofstream Summary(SummaryPath, std::ios::binary | std::ios::trunc);
    if(!Summary)
        throw std::runtime_error("cannot open summary");
    Summary << "{\n  \"unique_pcrel\": " << Total
            << ",\n  \"expression_plan\": {\"create\": " << Create
            << ", \"replace\": " << Replace << ", \"keep\": " << Keep
            << "},\n  \"failure_records\": " << Failures
            << ",\n  \"failure_classes\": {";
    bool First = true;
    for(const auto &[Name, Count] : FailureCounts)
    {
        if(!First)
            Summary << ", ";
        First = false;
        Summary << "\"" << Name << "\": " << Count;
    }
    Summary << "},\n  \"unresolved\": " << Failures
            << "\n}\n";
    std::cout << "PCREL geometry preflight: total=" << Total
              << " create=" << Create << " replace=" << Replace
              << " keep=" << Keep << " failures=" << Failures << "\n";
    for(const auto &[Name, Count] : FailureCounts)
        std::cout << "  " << Name << "=" << Count << "\n";
    return Failures == 0 ? 0 : 2;
}
