# Verification records

## R130 · Prescribed first entries

[**Research prerelease**](FirstEntries/) · [PDF](FirstEntries/Paper.pdf) · [Paper](FirstEntries/Paper.md) · [Verification status](FirstEntries/VERIFY.md) · [中文导读](FirstEntries/ZH.md)

For general prescribed targets, R130 gives explicit bounds with onset exponent **764137** and denominator exponent **425280**. The three statements distinguish first accelerated entry, first ordinary entry and visits without a first-entry condition.

**Full independent verification is pending.** The 13 final modules passed Lean compilation and per-module replay with existing dependencies. The clean rebuild and full Lean comparator and Nanoda checks remain open.

## Earlier records

This repository hosts papers, evidence and the R70 sources. The [Lean fork](https://github.com/aaddbda/CollatzPositiveDensity) hosts the Basic, E146 and E135 proofs. Use the complete blocks in [REPLAY](REPLAY.md). In the table, comparator filenames are relative to the indicated checkout.

| Scope | Source and working directory | Declaration pair or interface | Check and archived output | Source binding |
|---|---|---|---|---|
| Basic | Lean fork root at `6c16177` | Challenge.Basic → Solution.Basic, 4 | `lake comparator --config=Comparator/comparator.json` · [log](../verification/comparator_basic.log) | [Run note](../verification/comparator_status.md) |
| E146 | Lean fork root at `6c16177` | Challenge.E146 → Solution.E146, 5 | `lake comparator --config=Comparator/comparator_e146.json` · [log](../verification/comparator_e146.log) | Same run note |
| E135 | Lean fork root at `2e44079` | Challenge.E135 → Solution.E135, 5 | [24-worker wrapper](E135/replay.py) · [log](E135/full-e135.log) · [exit](E135/full-e135.exit) | [Run note](README.md#explicit-bound-for-each-target), tag e135-v1 changes only formalization.yaml |
| R70 | Paper repo, research/CollatzSections | Challenge.Comparison → Solution.Comparison, [11](DECLARATIONS.md) | `python3 scripts/verify.py --threads 24` · [log](CollatzSections/verification/comparison.log) | [Source hashes](CollatzSections/verification/source.sha256) and [Git manifest](manifest.tsv) |
| R99 | Original multi-directory project | Audit99.joint, height, projected and 39 supporting declarations | [Review branch and record](https://github.com/aaddbda/collatz-explicit-density-e146/tree/review-r99-finite-mass/research/FiniteMass) | Historical export digest and module hashes. No original Git commit in the log |
| R114 | [Independent source](https://github.com/aaddbda/collatz-support-841/tree/v1.0.0) | Support113.checked, support841, project841 and launch841 | [Kernel replay](https://github.com/aaddbda/collatz-support-841/blob/v1.0.0/VERIFY.md) | [Export and release hashes](https://github.com/aaddbda/collatz-support-841/releases/tag/v1.0.0) |
| Synchronized counting | [Transfer.lean](SynchronizedPaths/Transfer.lean) | Five abstract lemmas, including transfer | [Local Lean check](SynchronizedPaths/lean.log) | No second kernel. Excludes the proposed fixed-target application |

## What the records establish

[Transcript digests](records.sha256) identify the archived files. They cannot retrospectively certify a source checkout. The comparator logs record acceptance by Lean and Nanoda using Lean v4.35.0-rc2 as the project toolchain. The Basic and E146 logs omit worker counts. E135 and R70 report 24 Nanoda workers. Original absolute directories, host specifications, per-binary hashes, peak memory and elapsed times are unavailable in these four transcripts. Job counts vary across builds. Challenge files intentionally use placeholder proofs for the statements. The comparator checks the solutions.

An external reviewer reported warm-cache Linux x86-64 wall times of 51m01s for Basic, 51m36s for E146 and 62m55s for E135. These are planning estimates from separate runs. The reported Lake memory figures do not bound concurrent checker memory. No R70 time estimate is available. The R99 archive reports elapsed times from one common start, 1000.4s for Nanoda and 1078.6s for Lean, with overlapping execution.

## Recording future runs

Set PAPER to the absolute paper repository root. From the prepared Lean fork with the toolchain on PATH, use GNU time on Linux and save the transcript outside the checkout.

```bash
set -o pipefail
NANODA_WORKERS=default bash "$PAPER/research/record.sh" lake comparator --config=Comparator/comparator_e146.json 2>&1 | tee "$(mktemp)"
```

The wrapper records the revision, worktree changes, directory, command, tool fingerprints, requested workers, host, wall time, maximum reported RSS and exit status. Maximum RSS does not measure combined simultaneous memory. Keep logs local until paths and host details have been reviewed for publication.
