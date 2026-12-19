# Replaying archived exports

Use Bash in a fresh directory containing all assets of [R130 RC4](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/r130-rc4). The following commands only check file integrity. They require GNU coreutils and Zstandard.

```bash
set -e
sha256sum -c SHA256SUMS
zstd -d *.ndjson.zst
sha256sum -c proof.sha256
```

The challenge contains intentional placeholders. Only the solution goes to the kernels. For optional, resource-intensive replay on a suitably provisioned Linux host, put the matching Lean toolchain on PATH and run each command separately from the asset directory. Lake Comparator requires bubblewrap. Its comparison configuration uses the builtin Lean checker. Nanoda runs separately with 38 workers in the archived configuration.

```bash
sha256sum "$(command -v nanoda_bin)" | cut -d" " -f1 | cmp - <(cut -d" " -f1 tool.sha)
nanoda_bin R130.json
leanchecker --from-export Solution130.ndjson
lake comparator --config=comparator.json --challenge-from-export Challenge130.ndjson --solution-from-export Solution130.ndjson
```

The Nanoda log records checks of both the executable and the solution before and after replay. For Windows records, extract logs.rar into this directory and check `sha256sum -c original.sha256`. Public text copies use normalized line endings, encoding and trailing spaces. The Windows input manifest covers the original replay package, including executables. Only their hashes are distributed.

## Obtain the tools

Use the [official Linux x64 archive](https://github.com/leanprover/lean4/releases/download/v4.35.0-rc2/lean-4.35.0-rc2-linux.tar.zst) or the [Windows x64 archive](https://github.com/leanprover/lean4/releases/download/v4.35.0-rc2/lean-4.35.0-rc2-windows.zip). Extract the archive and put its bin directory first on PATH. With Elan on Linux the equivalent setup is

```bash
elan toolchain install leanprover/lean4:v4.35.0-rc2
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
export PATH="$(lean --print-prefix)/bin:$PATH"
nanoda_bin --help
sha256sum "$(command -v nanoda_bin)" "$(command -v leanchecker)"
```

The Linux Nanoda hash must match [tool.sha](evidence/nanoda/tool.sha) to identify the archived binary. On Windows, from the extracted toolchain root, compare `(Get-FileHash .\bin\leanchecker.exe -Algorithm SHA256).Hash` in PowerShell with the first line of [windows.sha256](evidence/split/windows.sha256). The other entries include project inputs outside the toolchain.

To build the pinned Nanoda source separately with Git and Rust/Cargo, use a fresh directory.

```bash
git clone https://github.com/ammkrn/nanoda_lib.git
cd nanoda_lib
git checkout --detach 4c544ed4099c8227f07d5de77ad1e69fb0740a27
cargo build --release --locked
sha256sum target/release/nanoda_bin
```

Compiler and linker choices can change the digest. Record the new hash for a separate build. This recipe has not been independently compiled here.

## Provenance

The pinned [Banthia checkout](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89) has Git tree `1abfd410e8e794e02c829166249d39a7a6fca525` and toolchain `leanprover/lean4:v4.35.0-rc2`. The solution and challenge use lean4export 3.1.0. The [Lean build definition](https://github.com/leanprover/lean4/blob/11acb17ec6b07a8f9e9173e6845197929540936b/src/CMakeLists.txt) pins [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27). The matching Linux binary reports 0.4.17 via `nanoda_bin --help`. Compare the actual executable against tool.sha. No independent rebuild of this executable is claimed.

The source reference is r130-rc2 (bd9b527). RC3 (f8ff5ff) retained the proof inputs. RC4 adds the archived exports, receipts and reproduction changes. The records describe a split verification. See [VERIFY.md](VERIFY.md) for the exact limits and the separate source rebuild procedure.
