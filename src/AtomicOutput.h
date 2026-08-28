//===- AtomicOutput.h ------------------------------------------*- C++ -*-===//
//
// Same-directory, validate-before-publish output support for the CLI driver.
//
//===----------------------------------------------------------------------===//

#ifndef DDISASM_ATOMICOUTPUT_H
#define DDISASM_ATOMICOUTPUT_H

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cctype>
#include <cerrno>
#include <cstdint>
#include <cwctype>
#include <filesystem>
#include <fstream>
#include <functional>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <system_error>
#include <tuple>
#include <utility>
#include <vector>

#if defined(_WIN32)
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <fcntl.h>
#include <unistd.h>
#endif

namespace ddisasm::atomic_output
{

namespace fs = std::filesystem;

enum class FaultPoint
{
    None,
    Startup,
    Write,
    Validation,
};

inline std::string makeRunId()
{
    static std::atomic<uint64_t> Sequence{0};
    const uint64_t Time = static_cast<uint64_t>(
        std::chrono::system_clock::now().time_since_epoch().count());
#if defined(_WIN32)
    const uint64_t Process = static_cast<uint64_t>(GetCurrentProcessId());
#else
    const uint64_t Process = static_cast<uint64_t>(getpid());
#endif
    std::ostringstream Text;
    Text << std::hex << Time << '-' << Process << '-'
         << Sequence.fetch_add(1, std::memory_order_relaxed);
    return Text.str();
}

inline bool isSafeRunId(const std::string &RunId) noexcept
{
    return !RunId.empty()
        && std::all_of(RunId.begin(), RunId.end(), [](unsigned char C) {
               return std::isalnum(C) || C == '.' || C == '_' || C == '-';
           })
        && RunId != "." && RunId != "..";
}

inline fs::path absoluteNormalized(const fs::path &Path)
{
    std::error_code Error;
    fs::path Absolute = fs::absolute(Path, Error);
    if(Error)
        throw std::system_error(Error, "cannot make output path absolute");
    fs::path Parent = Absolute.parent_path();
    fs::path CanonicalParent = fs::weakly_canonical(Parent, Error);
    if(Error)
        throw std::system_error(Error, "cannot canonicalize output parent");
    fs::path Result = (CanonicalParent / Absolute.filename()).lexically_normal();
#if defined(_WIN32)
    std::wstring Native = Result.native();
    std::transform(Native.begin(), Native.end(), Native.begin(),
                   [](wchar_t C) { return static_cast<wchar_t>(std::towlower(C)); });
    Result = fs::path(std::move(Native));
#endif
    return Result;
}

inline bool pathsEquivalent(const fs::path &Left, const fs::path &Right)
{
    std::error_code LeftError, RightError;
    const bool LeftExists = fs::exists(Left, LeftError);
    const bool RightExists = fs::exists(Right, RightError);
    if(LeftError)
        throw std::system_error(LeftError, "cannot inspect first path");
    if(RightError)
        throw std::system_error(RightError, "cannot inspect second path");
    if(LeftExists && RightExists)
    {
#if defined(_WIN32)
        auto FileIdentity = [](const fs::path &Path)
            -> std::optional<std::tuple<DWORD, DWORD, DWORD>> {
            HANDLE File = CreateFileW(
                Path.c_str(), 0,
                FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                nullptr, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, nullptr);
            if(File == INVALID_HANDLE_VALUE)
                return std::nullopt;
            BY_HANDLE_FILE_INFORMATION Information{};
            const BOOL Status = GetFileInformationByHandle(File, &Information);
            CloseHandle(File);
            if(!Status)
                return std::nullopt;
            return std::make_tuple(
                Information.dwVolumeSerialNumber,
                Information.nFileIndexHigh, Information.nFileIndexLow);
        };
        const auto LeftIdentity = FileIdentity(Left);
        const auto RightIdentity = FileIdentity(Right);
        if(LeftIdentity && RightIdentity
           && *LeftIdentity == *RightIdentity)
            return true;
#endif
        std::error_code EquivalentError;
        const bool Equivalent = fs::equivalent(Left, Right, EquivalentError);
        if(EquivalentError)
            throw std::system_error(EquivalentError, "cannot compare paths");
        if(Equivalent)
            return true;
    }
    return absoluteNormalized(Left) == absoluteNormalized(Right);
}

struct NamedPath
{
    std::string Role;
    fs::path Path;
};

inline void requireDistinctPaths(const fs::path &Input,
                                 const std::vector<NamedPath> &Outputs)
{
    for(const NamedPath &Output : Outputs)
    {
        if(pathsEquivalent(Input, Output.Path))
            throw std::runtime_error(
                "refusing to overwrite input binary through " + Output.Role
                + " output: " + Output.Path.string());
    }
    for(size_t I = 0; I < Outputs.size(); ++I)
        for(size_t J = I + 1; J < Outputs.size(); ++J)
            if(pathsEquivalent(Outputs[I].Path, Outputs[J].Path))
                throw std::runtime_error(
                    "output paths alias each other: " + Outputs[I].Role
                    + " and " + Outputs[J].Role + " ("
                    + Outputs[I].Path.string() + ")");
}

inline void reserveEmptyFile(const fs::path &Path)
{
#if defined(_WIN32)
    HANDLE File = CreateFileW(
        Path.c_str(), GENERIC_WRITE, 0, nullptr, CREATE_NEW,
        FILE_ATTRIBUTE_TEMPORARY, nullptr);
    if(File == INVALID_HANDLE_VALUE)
        throw std::system_error(
            static_cast<int>(GetLastError()), std::system_category(),
            "cannot reserve temporary output " + Path.string());
    CloseHandle(File);
#else
    const int File = ::open(Path.c_str(), O_WRONLY | O_CREAT | O_EXCL, 0600);
    if(File < 0)
        throw std::system_error(
            errno, std::generic_category(),
            "cannot reserve temporary output " + Path.string());
    ::close(File);
#endif
}

inline fs::path reserveTemporarySibling(const fs::path &Final,
                                        const std::string &Tag)
{
    const fs::path Parent = Final.has_parent_path()
        ? Final.parent_path() : fs::current_path();
    for(uint64_t Attempt = 0; Attempt != 1024; ++Attempt)
    {
        fs::path Temporary = Parent
            / ("." + Final.filename().string() + ".ddisasm-" + Tag + "-"
               + std::to_string(Attempt) + ".tmp");
        try
        {
            reserveEmptyFile(Temporary);
            return Temporary;
        }
        catch(const std::system_error &Error)
        {
#if defined(_WIN32)
            if(Error.code().value() != ERROR_FILE_EXISTS
               && Error.code().value() != ERROR_ALREADY_EXISTS)
                throw;
#else
            if(Error.code().value() != EEXIST)
                throw;
#endif
        }
    }
    throw std::runtime_error("cannot allocate unique temporary output beside "
                             + Final.string());
}

inline void removeNoThrow(const fs::path &Path) noexcept
{
    std::error_code Ignored;
    fs::remove(Path, Ignored);
}

inline void flushFileToDisk(const fs::path &Path)
{
#if defined(_WIN32)
    HANDLE File = CreateFileW(Path.c_str(), GENERIC_READ | GENERIC_WRITE,
                              FILE_SHARE_READ, nullptr, OPEN_EXISTING,
                              FILE_ATTRIBUTE_NORMAL, nullptr);
    if(File == INVALID_HANDLE_VALUE)
        throw std::system_error(
            static_cast<int>(GetLastError()), std::system_category(),
            "cannot reopen temporary output for flush");
    const BOOL Flushed = FlushFileBuffers(File);
    const DWORD Error = Flushed ? ERROR_SUCCESS : GetLastError();
    CloseHandle(File);
    if(!Flushed)
        throw std::system_error(
            static_cast<int>(Error), std::system_category(),
            "cannot flush temporary output");
#else
    const int File = ::open(Path.c_str(), O_RDONLY);
    if(File < 0)
        throw std::system_error(errno, std::generic_category(),
                                "cannot reopen temporary output for flush");
    const int Status = ::fsync(File);
    const int Error = errno;
    ::close(File);
    if(Status != 0)
        throw std::system_error(Error, std::generic_category(),
                                "cannot flush temporary output");
#endif
}

inline void atomicPublish(const fs::path &Temporary, const fs::path &Final)
{
#if defined(_WIN32)
    std::error_code ExistsError;
    const bool Exists = fs::exists(Final, ExistsError);
    if(ExistsError)
        throw std::system_error(ExistsError, "cannot inspect final output");
    if(Exists)
    {
        if(ReplaceFileW(Final.c_str(), Temporary.c_str(), nullptr,
                        REPLACEFILE_WRITE_THROUGH, nullptr, nullptr))
            return;
        const DWORD ReplaceError = GetLastError();
        std::error_code TempError;
        if(!fs::exists(Temporary, TempError) || TempError)
            throw std::system_error(
                static_cast<int>(ReplaceError), std::system_category(),
                "atomic ReplaceFileW failed");
    }
    if(!MoveFileExW(Temporary.c_str(), Final.c_str(),
                    MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH))
        throw std::system_error(
            static_cast<int>(GetLastError()), std::system_category(),
            "atomic MoveFileExW failed");
#else
    if(::rename(Temporary.c_str(), Final.c_str()) != 0)
        throw std::system_error(errno, std::generic_category(),
                                "atomic rename failed");
#endif
}

inline void checkPathIsWritable(const fs::path &Final)
{
    const fs::path Absolute = fs::absolute(Final);
    const fs::path Parent = Absolute.has_parent_path()
        ? Absolute.parent_path() : fs::current_path();
    std::error_code Error;
    if(!fs::exists(Parent, Error) || Error || !fs::is_directory(Parent, Error))
        throw std::runtime_error("output parent is not a directory: "
                                 + Parent.string());
    if(fs::exists(Absolute, Error))
    {
        if(Error || fs::is_directory(Absolute, Error))
            throw std::runtime_error("output is not a writable file: "
                                     + Absolute.string());
#if defined(_WIN32)
        const DWORD Attributes = GetFileAttributesW(Absolute.c_str());
        if(Attributes == INVALID_FILE_ATTRIBUTES
           || (Attributes & FILE_ATTRIBUTE_READONLY) != 0)
            throw std::runtime_error("output is read-only: "
                                     + Absolute.string());
#endif
    }
    const fs::path Probe = reserveTemporarySibling(
        Absolute, "probe-" + makeRunId());
    removeNoThrow(Probe);
}

class AtomicFile
{
public:
    AtomicFile(fs::path FinalPath, bool Binary, std::string RunId)
        : Final(std::move(FinalPath)),
          Temporary(reserveTemporarySibling(Final, std::move(RunId)))
    {
        std::ios::openmode Mode = std::ios::out | std::ios::trunc;
        if(Binary)
            Mode |= std::ios::binary;
        Stream.open(Temporary, Mode);
        if(!Stream)
        {
            removeNoThrow(Temporary);
            throw std::runtime_error("cannot open temporary output: "
                                     + Temporary.string());
        }
    }

    AtomicFile(const AtomicFile &) = delete;
    AtomicFile &operator=(const AtomicFile &) = delete;

    ~AtomicFile()
    {
        if(Stream.is_open())
            Stream.close();
        if(!Published)
            removeNoThrow(Temporary);
    }

    std::ostream &stream() noexcept
    {
        return Stream;
    }

    const fs::path &temporaryPath() const noexcept
    {
        return Temporary;
    }

    template <typename Validator>
    void commit(Validator &&Validate)
    {
        Stream.flush();
        if(!Stream)
            throw std::runtime_error("failed flushing temporary output: "
                                     + Temporary.string());
        Stream.close();
        if(Stream.fail())
            throw std::runtime_error("failed closing temporary output: "
                                     + Temporary.string());
        flushFileToDisk(Temporary);
        Validate(Temporary);
        atomicPublish(Temporary, Final);
        Published = true;
    }

private:
    fs::path Final;
    fs::path Temporary;
    std::ofstream Stream;
    bool Published{false};
};

template <typename Writer, typename Validator>
void writeAtomically(const fs::path &Final, bool Binary, Writer &&Write,
                     Validator &&Validate,
                     FaultPoint Inject = FaultPoint::None,
                     std::optional<std::string> RunId = std::nullopt)
{
    if(Inject == FaultPoint::Startup)
        throw std::runtime_error("injected atomic-output startup failure");
    checkPathIsWritable(Final);
    AtomicFile Output(Final, Binary, RunId.value_or(makeRunId()));
    Write(Output.stream());
    if(Inject == FaultPoint::Write)
        throw std::runtime_error("injected atomic-output write failure");
    Output.commit([&](const fs::path &Temporary) {
        if(Inject == FaultPoint::Validation)
            throw std::runtime_error(
                "injected atomic-output validation failure");
        Validate(Temporary);
    });
}

} // namespace ddisasm::atomic_output

#endif // DDISASM_ATOMICOUTPUT_H
