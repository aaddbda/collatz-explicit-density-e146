# Collatz research after E146

## Finite inverse-tree estimate

[Uniform tolerance 0.001 from depth 6000](InverseTreeFinite/) for all integer targets coprime to three. Run `bash research/InverseTreeFinite/check.sh` from the repository root to regenerate both positive vectors and check all unit residues.

## R130 · Prescribed first entries

[**Research prerelease**](FirstEntries/) · [PDF](FirstEntries/Paper.pdf) · [Paper](FirstEntries/Paper.md) · [Verification status](FirstEntries/VERIFY.md) · [中文导读](FirstEntries/ZH.md)

For general prescribed targets, R130 gives explicit bounds with onset exponent **764137** and denominator exponent **425280**. The three statements distinguish first accelerated entry, first ordinary entry and visits without a first-entry condition.

**Windows Lean (`leanchecker`) and Linux Nanoda accepted the same R130 export.** We infer the three statement comparisons and axiom checks from Linux Comparator reaching kernel replay. No individual stage receipts or successful end-to-end exit are available. [RC4 downloads](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/r130-rc4)

## Earlier work

[Compare inverse sections, finite mass and uniform support](SynchronizedPaths/) · [中文导读](SynchronizedPaths/中文导读.md) · [R114 proof and replay asset](https://github.com/aaddbda/collatz-support-841/releases/tag/v1.0.0)

For each prescribed positive target coprime to three, the review version is [E135, tag e135-v1](https://github.com/aaddbda/CollatzPositiveDensity/tree/e135-v1) at `b85933d`. The R70 double exponential bound covers **more than a fraction 2⁻¹¹⁹** in each specified progression. **It does not guarantee i = 0.** Its density constant depends on the selected u through u^(25/11).

[Evidence index](EVIDENCE.md) · [Reproduction costs](REPLAY.md) · [Lean fork](https://github.com/aaddbda/CollatzPositiveDensity)

| Result | Scope for a prescribed target |
|---|---|
| E146 | Earlier explicit bound, submitted in PR #6 |
| E135 | Stronger bound for every eligible target |
| R70 | Double exponential bound for a positive fraction in specified progressions |
| [R99](https://github.com/aaddbda/collatz-explicit-density-e146/tree/review-r99-finite-mass/research/FiniteMass) | Finite residues only. No new integer density result |

Run these lightweight CI checks from the paper repository root on Linux with Python 3.11+. Supply the CollatzPositiveDensity history fork. The collatz-density-local checkout belongs to the separate R130 rebuild.

```bash
git clone --no-checkout https://github.com/aaddbda/CollatzPositiveDensity.git ../CollatzPositiveDensity
bash research/review.sh ../CollatzPositiveDensity
```

The fork must contain the e135-v1 tag, its history and the separate improve-tower-e146 history. This does not invoke Lean.

| Review task | Start here |
|---|---|
| Check E135 against the earlier [E146 paper](../paper/) | [Parameters, margins and arithmetic script](E135/TABLE.md) |
| Inspect the eleven R70 results | [Paper to Lean crosswalk](DECLARATIONS.md) |
| Repeat the kernel checks | [Commands and working directories](REPLAY.md) |
| Separate upstream sources from changes | [Four review commits and modified files](NOTICE.md) · [Path manifest](manifest.tsv) |

## Explicit bound for each target

The [E135 branch](https://github.com/aaddbda/CollatzPositiveDensity/tree/b85933d191c99774e059a963785a32c6e2c8f3c8) replaces the exponent 146 by 135 in the triple exponential denominator. The history bound uses parity to double the spacing. The log-time coefficients 10.46 and 3.4881 are unchanged. The [challenge](https://github.com/aaddbda/CollatzPositiveDensity/blob/b85933d191c99774e059a963785a32c6e2c8f3c8/Challenge/E135.lean) includes a strict comparison with the upstream density constant. The upstream Basic challenge remains unchanged.

The [comparison log](E135/full-e135.log), [exit code](E135/full-e135.exit) and [axiom audit](E135/e135_axioms.log) document the local run on [2e44079](https://github.com/aaddbda/CollatzPositiveDensity/commit/2e44079dc37a47361e9029629f334421e69bdbd7). Both Nanoda and Lean accepted the E135 solution. The subsequent commit only updates formalization.yaml. For reproduction, use the pinned toolchain on that branch and run `lake comparator --config=Comparator/comparator_e135.json`. The five placeholders in the challenge state the comparison tasks.

## Common depth and finite windows

[Read the working paper](CollatzSections/paper/main.pdf) · [Lean project and replay instructions](CollatzSections/) · [Eleven statements](CollatzSections/Challenge/Comparison.lean) · [Comparator log](CollatzSections/verification/comparison.log)

For each m ≥ 15, a common depth 2j with 2^j ≤ m works for every admissible starting value and every requested residue modulo 3^m. Each path costs at most 24 · 3^floor((m+8)/2) in total exponent. An exact-depth counting obstruction complements the construction.

For the separate schedules in the paper, more than a fraction 2^(-119) of targets in each indicated finite progression satisfy a predecessor density bound with double exponential denominator 2^(2^353) and target factor u^(25/11). The good set works simultaneously for all counting cutoffs. It need not contain the initial target. The snapshot reproduces the R70 source tree with Git tree ID `0f76d190663dd4a868e9f4a34140df415fa572aa`. See [attribution and scope](CollatzSections/NOTICE.md).

## Work in progress

These notes are in Chinese. The fixed-target double exponential bound remains open in this work.

- [R70 conditional argument](R70_review_notes/FIXED_TARGET.md) and [variable depth](R70_review_notes/VARIABLE_DEPTH.md) describe sufficient routing hypotheses.
- [R71](R71/MIXING.md) and [R72](ROUND_72_HANDOFF.md) develop mixing and prefix estimates. See the [additional R72 checks](R72_review/RESPONSE.md). The stopping estimate and uniform short-window bound remain unproved.
- [R73](ROUND_73_HANDOFF.md) studies zero runs and weighted mass. [R74](ROUND_74_HANDOFF.md) measures first crossing costs. For the scaled case N=2, k=15, the worst single start needs exponent 44 to reach 1/32. Allowing either of two consecutive starts lowers that cost to 36. A separate example at N=3, k=12 shows why a two-start rule cannot be assumed in general.
- [LogBridge](R74/LogBridge.lean) and [Endpoint](R74/Endpoint.lean) derive a local version of the logarithmic density subgoal [R6.H2](https://github.com/lefttosolve2/open-math-agents/blob/f87dc2bb2406f778dd05aba47275d8040dd7097e/reductions/CollatzConjecture.collatz_conjecture.R6.lean) using the upstream endpoint theorem. The [Lean log](R74/lean.log) covers the local statements. Platform integration is separate.

Run `bash R73/replay.sh` and `bash R74/replay.sh` from this directory for the quick checks. Add `--full` for the OpenMP recomputations. For the local endpoint proof, build CollatzSections including CollatzPosDens.Main.EndpointNotThreeDvd first, then run `bash R74/replay.sh --lean`.

The research drafts, code and checks were developed with AI assistance. Local verification records do not imply upstream acceptance or peer review.
