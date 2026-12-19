# R130 verification record

**19 December 2026 RC4.** Windows Lean and Linux Nanoda accepted the same solution export. Repository CI checks archived evidence and arithmetic only.

[Download and check the archived exports](EXPORTS.md). The [original file hashes](evidence/split/original.sha256) cover the raw Windows archive and its five logs.

## Full solution replay

The [Nanoda record](evidence/nanoda/) links the log, exit code, configuration and hashes. The 15 December export audit recorded 149,068 theorems and no missing requested declarations. The replay used the same Solution130 SHA-256 digest, `76f4363b762ddbbddf308ef49d9ed7cde630968f4fdf0094fa013e4cc72260cd`. The checker rejected any axiom outside the permitted set of `propext`, `Classical.choice` and `Quot.sound`.

The Linux [snapshot](evidence/split/snapshot.txt) shows the Comparator command, the running Lean checker and the export hashes. Machine-specific home and service paths are abbreviated. Under [Lake 4.35.0-rc2](https://github.com/leanprover/lean4/blob/v4.35.0-rc2/src/lake/Lake/CLI/Check.lean#L515-L527), reaching [kernel replay](evidence/split/comparator.log) implies that statement comparison and axiom checks returned successfully for the [three configured targets](evidence/split/comparator.json). This is an inference from control flow. Those stages produced no individual receipts.

Windows text records use UTF-8 and LF here. The [Windows manifest](evidence/split/windows.sha256) matches both exports and the configuration. The [wrapper log](evidence/split/run.log) records both manifest checks and the [Lean acceptance](evidence/split/kernel.log) is accompanied by zero exit codes. The Windows replay ran outside Linux bubblewrap. We stopped the redundant Linux replay on 19 December after archiving the evidence. We claim split verification only. No successful end-to-end Comparator exit is recorded.

## Completed checks

- [Frozen manifest](SOURCE-SHA256) covers 55 Lean sources and six data or log files. Each matches the internal review snapshot. The SHA-256 of the full historical archive is `725d4a32a2d18bc924b2c388841b3e391ed13dc0fd8fce1fb32e5d5fb3701290`. The smaller public supplement has its own manifest.
- All [13 final modules](sources/R130/replay.log) compiled and passed per-module Lean replay using existing dependencies. [Audit log](evidence/Audit130.log) reports 16 statements using only propext, Classical.choice and Quot.sound. See also the [affine](evidence/Affine130.log) and [sparse](evidence/Sparse130.log) lemmas.
- [Three expanded statements](checks/Solution130.lean) compiled and passed [module replay](evidence/Solution130.check). [Statement axioms](evidence/Solution130.log) and [auxiliary axioms](evidence/roots.log) were checked separately. The [challenge](checks/Challenge130.lean) contains three intentional proof holes. It is compiled separately and never imported by the solution. Both statements come from [Audit130](sources/R130/Audit130.lean), so their intended mathematical meaning still requires human review.
- [Integer checks](sources/R130/numeric.log) and [exact rational bounds](evidence/low_budget.log) can be reproduced without Lean. The manuscript check compares both numerical tables with the Markdown and the sweep totals with the archived arithmetic log. The [text comparison](sources/R130/compare.log) checks 15 theorem signatures and five definitions against the pinned source. Text equality alone does not verify elaborated terms.

## Fast checks

From this directory on Linux with Bash, GNU coreutils and Python 3.11 or later, run

```bash
bash check.sh
```

To include the upstream comparison, use a fresh checkout outside this repository.

```bash
up=$(mktemp -d)
git init "$up"
git -C "$up" fetch --depth=1 https://github.com/anotb/collatz-density-local.git 11411b546e6fe269463730e0ff381ae435297b89
git -C "$up" checkout --detach 11411b546e6fe269463730e0ff381ae435297b89
bash check.sh "$up"
```

## Check the host before a long run

Run this from the supplement directory on the machine that will do the rebuild.

```bash
NANODA_THREADS=12 bash rebuild.sh --preflight
```

This checks tool availability, Python 3.11+, a worker count of 1–38, at least 10 GiB of available memory, the comparator command and an actual bubblewrap namespace launch. It stops before creating an output directory or building any module. The full command runs the same checks automatically. If the namespace test fails, use a host that permits bubblewrap. The preflight cannot predict peak memory, network availability or proof acceptance.

## Full verification procedure, pending end-to-end testing

Use the version in [lean-toolchain](lean-toolchain) with matching leanexport, leanchecker, Lake and nanoda_bin. The script also uses Elan, Git, bubblewrap, util-linux, GNU time and Python. The upstream checkout and output directory are distinct. The output directory must not exist yet. The host must allow bubblewrap to create namespaces. It downloads dependencies and Mathlib cache data. This is a long, memory-intensive run.

```bash
out="$HOME/r130-rebuild-$(date +%s)"
NANODA_THREADS=12 bash rebuild.sh "$up" "$out"
```

The script builds upstream dependencies and the 55 local modules, exports the challenge and solution separately, checks the solution declaration list and permitted axioms, and invokes Lake comparator and Nanoda on the same hashed solution export. The comparator checks the three main targets. Additional declarations are included in the solution export for replay. The closure checks cover 19 private ledger entries and four passage lemmas. The archived export audit reports no missing requested names. RC4 distributes both archived exports.

The two engines run sequentially. RC4 stops before replay if the regenerated digest list differs from the archive. A mismatch calls for investigation and does not by itself invalidate a proof. The output directory records guarded command exits in stages.tsv and separate logs and status files for Comparator and Nanoda when reached.

The default NANODA_AS_GIB=19 is a conservative virtual address limit that may prevent completion. Set it explicitly for a larger host, for example NANODA_AS_GIB=96 on a suitably provisioned server. This example has not been tested end to end. The independent 38-worker Nanoda run reached about 58 GiB RSS. Virtual address usage can exceed RSS. Retain headroom and a host or cgroup memory limit. The guard checks available memory and stops a monitored stage below 3 GiB. This is a polling safeguard, not a hard system-wide limit. Use a new output directory for each attempt. Please report failures with the repository commit, toolchain, stage and first error.
