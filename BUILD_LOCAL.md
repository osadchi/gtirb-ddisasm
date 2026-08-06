# Local Windows build

Use the existing configured build tree on this machine. Do not create another
ddisasm build directory.

```text
source: Y:\ddisasm
build:  C:\msys64\home\user\build-ddisasm-msvc-9950x-md
binary: C:\msys64\home\user\build-ddisasm-msvc-9950x-md\bin\ddisasm.exe
```

## Build

Run from PowerShell:

```powershell
$vs = 'C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\Common7\Tools\VsDevCmd.bat'
$line = '"' + $vs + '" -no_logo -arch=x64 -host_arch=x64 && cmake --build . --target ddisasm -j 32'
cmd.exe /d /s /c $line
```

Use `C:\msys64\home\user\build-ddisasm-msvc-9950x-md` as the working
directory for that command. A short caller timeout does not mean the build
failed: check the `cmake`, `ninja`, `cl`, and `link` processes and wait for the
linker to finish.

The configured cache uses Release + Ninja + MSVC x64 and these important
dependencies:

```text
Souffle: C:\msys64\home\user\build-souffle-openmp\src\souffle.exe
LIEF:    C:\msys64\home\user\vcpkg\installed\x64-windows-static-md\share\lief
GTIRB:   Y:\pprinter\gtirb-build
pprinter:Y:\pprinter\gtirb-pprinter-build
libehp:  C:\msys64\home\user\build-libelehp-static
```

## Runtime DLL path

Before invoking the native executable from PowerShell, prepend:

```powershell
$env:PATH = 'C:\msys64\home\user\build-ddisasm-msvc-9950x-md\bin;' +
            'Y:\pprinter\gtirb-pprinter-build\bin;' +
            'Y:\pprinter\gtirb-build\bin;' +
            'C:\msys64\home\user\vcpkg\installed\x64-windows\bin;' +
            $env:PATH
```

Without this, Windows exits with `0xC0000135` before ddisasm starts.

## Analyzer inputs

The current executable accepts the following universal Ghidra/IDA evidence:

```text
--analyzer-code-blocks <project_gtirb_code_blocks.tsv>
--analyzer-instructions <project_gtirb_instructions.tsv>
--analyzer-ida-listing <project_ida.lst or project.lst>
--analyzer-data-units <project_gtirb_data_units.tsv>
--analyzer-structured-data <project_gtirb_data_units.tsv>
--analyzer-ptr-slots <project_gtirb_ptr_slots.tsv>
--analyzer-xrefs <project_gtirb_xrefs.tsv>
--analyzer-imports <project_gtirb_imports.tsv>
```

These facts feed the ddisasm analysis and GTIRB construction directly. They
are not post-ASM edits.
