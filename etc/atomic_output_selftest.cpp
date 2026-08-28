#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>

#include "../src/AtomicOutput.h"

namespace
{
namespace fs = std::filesystem;
using namespace ddisasm::atomic_output;

size_t Checks = 0;

void check(bool Condition, const char *Message)
{
    ++Checks;
    if(!Condition)
        throw std::runtime_error(Message);
}

std::string read(const fs::path &Path)
{
    std::ifstream Input(Path, std::ios::binary);
    std::ostringstream Bytes(std::ios::out | std::ios::binary);
    Bytes << Input.rdbuf();
    return Bytes.str();
}

void write(const fs::path &Path, const std::string &Bytes)
{
    std::ofstream Output(Path, std::ios::binary | std::ios::trunc);
    Output.write(Bytes.data(), static_cast<std::streamsize>(Bytes.size()));
    if(!Output)
        throw std::runtime_error("fixture write failed");
}

void expectFailurePreserves(const fs::path &Final, FaultPoint Fault,
                            const std::string &Sentinel)
{
    bool Failed = false;
    try
    {
        writeAtomically(
            Final, true, [](std::ostream &Out) { Out << "replacement"; },
            [](const fs::path &) {}, Fault);
    }
    catch(const std::exception &)
    {
        Failed = true;
    }
    check(Failed, "injected failure succeeded");
    check(read(Final) == Sentinel, "injected failure changed sentinel bytes");
}

} // namespace

int main()
{
    const fs::path Root = fs::temp_directory_path()
        / ("ddisasm-atomic-output-selftest-" + makeRunId());
    try
    {
        fs::create_directories(Root);
        const fs::path Final = Root / "sentinel.gtirb";
        const std::string Sentinel("sentinel\0canonical\xff", 19);
        write(Final, Sentinel);

        checkPathIsWritable(Final);
        check(read(Final) == Sentinel, "writability probe changed sentinel");
        expectFailurePreserves(Final, FaultPoint::Startup, Sentinel);
        expectFailurePreserves(Final, FaultPoint::Write, Sentinel);
        expectFailurePreserves(Final, FaultPoint::Validation, Sentinel);

        fs::path Validated;
        writeAtomically(
            Final, true, [](std::ostream &Out) { Out << "replacement"; },
            [&](const fs::path &Temporary) {
                Validated = Temporary;
                check(Temporary.parent_path() == Final.parent_path(),
                      "temporary output is not a sibling");
                check(read(Temporary) == "replacement",
                      "validator saw wrong temporary bytes");
            });
        check(read(Final) == "replacement", "atomic publish did not replace");
        check(!fs::exists(Validated), "temporary output survived publish");

        const fs::path HardLink = Root / "input-hardlink.exe";
        fs::create_hard_link(Final, HardLink);
        bool AliasRejected = false;
        try
        {
            requireDistinctPaths(Final, {{"ir", HardLink}});
        }
        catch(const std::exception &)
        {
            AliasRejected = true;
        }
        check(AliasRejected, "hard-link alias was accepted");

        std::error_code Ignored;
        fs::remove_all(Root, Ignored);
        std::cout << "atomic-output-selftest: PASS checks=" << Checks
                  << " sentinel_failures=3 same_directory=1 hardlink_guard=1\n";
        return 0;
    }
    catch(const std::exception &Error)
    {
        std::error_code Ignored;
        fs::remove_all(Root, Ignored);
        std::cerr << "atomic-output-selftest: FAIL checks=" << Checks
                  << " error=" << Error.what() << '\n';
        return 1;
    }
}
