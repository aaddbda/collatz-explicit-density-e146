# R99 · Two-branch mass bounds in a finite Collatz model

**Finite model only. No Collatz density claim.**

**For more than 99.99% of the starting residues in one finite space, both branches reach mass strictly above 0.086.** The same set of starts works for both branches. The result allows exceptions, including a prescribed start. It gives no natural-density bound for integers reaching 1.

[English technical report](report/report.pdf) · [TeX source](report/report.tex) · [Namespace map](NAMESPACES.md) · [Lean statements](Statements.lean) · [Proof outline](PROOF.md) · [Axiom output](verification/statements.log) · [Dual-kernel record](verification/full.log) · [Source provenance](NOTICE.md)

## What the two bounds measure

Write X(d) for the integers modulo 3^d. Set h = 3518810501581751276887196528, k = 408, D = h + k + 22 and n = (2^167 − D)/2.

| Theorem | Domain | Guarantee |
|---|---|---|
| `Audit99.height` | Depth parameters | D + 2n = 2^167. The modulus at entry is 3^(2^167). |
| `Audit99.projected` | Every x in X(D), each branch separately | The route expectation of the mass averaged over the high digits with 408 low digits fixed is at least 521/1000. |
| `Audit99.joint` | One S in X(D+2n) with 10000·card(S) > 9999·3^(D+2n) | For every x in S and each branch b there exist y,z with `reaches D n x y`, `(route (h+k) b).path y z` and `actual h k z > 43/500`. |

The projection averages over the high digits before applying the route. The joint theorem tests the actual mass at one reachable endpoint per branch. Both witnesses can depend on the branch. The statement neither forces a shared intermediate point nor requires distinct endpoints. The finite mass is the function defined in [Joint93](Joint93.lean). The proportion in this theorem and the target proportion in [R70](../CollatzSections/) have different denominators.

## Quick review

Use a checkout of this repository, including the sibling CollatzSections directory. From the repository root, on Linux with Bash, coreutils and Python 3.11 or later, run

    cd research/FiniteMass
    bash quick.sh

The script checks file hashes, copies and verifies the shared sources locally, checks the declaration inventory and compares 432 + 486 reduced cases with the archived output. It uses rational arithmetic for counting and a floating-point DFT as a diagnostic. It does not check Lean proofs.

## Inspect before building

Run `bash kernels_fresh.sh --dry-run` for the [42 names](verification/export_names.json) and [historical SHA256](verification/export.sha256). The export file itself is absent. This preview checks source metadata and reads the archived evidence without starting Lean. The previous `kernels.sh` name forwards arguments for compatibility.

The tracked copy of CollatzPosDens and its root import live in the sibling CollatzSections directory. The ignored copy here is prepared by `prepare.sh`, compared with `diff -qr` and checked against upstream.sha256.

## Eight-module foundation check

After fetching the locked Mathlib cache, run `lake env bash foundation.sh` on Linux for an isolated build, or `lake env bash foundation.sh --dual` for that build followed by two sequential export checks. Preview the selection with `bash foundation.sh --dry-run`. GNU time, util-linux, coreutils and the relevant Lean tools must be available. The script reserves a temporary directory, requires 16 GiB available before each stage and caps each process at 10 GiB of address space.

[Measured run](verification/foundation.log) at `759b221` compiled eight local modules from source with an empty output directory. Only external packages from a matching toolchain and dependency lock were on the initial Lean path. The recorded invocation was `bash foundation.sh --dual` in this directory. Tool paths in the log are reduced to basenames. The two roots are `R91.joined` and `R97.firstBound`. Both kernels accepted the same 159972251-byte export. Maximum reported RSS across stages was 3480112 KiB. The driver reports cumulative elapsed seconds. This stage does not check the 42-declaration export or any of the three Audit99 results.

## Building and checking the proofs

With elan and network access for the locked dependencies, run from this directory

    bash prepare.sh
    lake exe cache get
    lake build Statements
    lake env lean Statements.lean

The last command prints the public definitions and axiom dependencies. The [archived run](verification/full.log) records 42 selected declarations and their dependencies in a single 384130737-byte export checked by Lean and Nanoda. The axiom inventory is propext, Classical.choice and Quot.sound. This was a local export check, separate from the upstream challenge comparator.

**High-memory operation.** A full rebuild and especially export replay can exhaust a 32 GiB workstation. The quick check does neither. For a new export check after building, use a suitable high-memory host with leanexport, leanchecker and nanoda_bin available in the Lake environment, then run `set -o pipefail` followed by `bash kernels_fresh.sh 2>&1 | tee "$(mktemp)"` on Linux with GNU time and Git. This produces a new record with host and revision metadata. The historical check ran concurrently with eight Nanoda workers. The new run uses Lean first and then Nanoda with two workers. Elapsed times in the driver start before export. The export is temporary. The driver checks its digest before and after the two sequential runs. Build layout and tool changes may affect the digest.

For this release, the source and reduced checks were rerun and Statements was re-elaborated against the original cached dependencies. The new single-directory layout has not been cold-built or independently replayed through both kernels. The historical record is preserved separately.

Rebuild the four-page report with `cd report && tectonic report.tex`. The report links to the proof snapshot at `07d8e01`.
