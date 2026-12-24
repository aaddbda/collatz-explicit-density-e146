# Explicit Collatz predecessor bounds and inverse paths

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25600854.svg)](https://doi.org/10.5281/zenodo.25600854)

[简体中文](README.zh-CN.md)

| Result | Archived evidence | Open check |
|---|---|---|
| [R130 RC4](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/r130-rc4) | Same-host Windows Lean + statement/axiom audit + 16-thread Nanoda, plus Linux Nanoda | Clean third-party rebuild & Linux bwrap Comparator |
| [Direction2 RC2](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/d2-410694-rc2) | Lean and Nanoda on separate hosts | Clean third-party rebuild |
| R70 / R99 | Earlier research snapshots | Cold builds outside this update |

CI checks arithmetic, provenance and archived records. It runs no kernel replay.

## Direction2 · Lean and Nanoda accepted on separate hosts

[Source and evidence](research/Direction2-410694/) · [Prerelease](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/d2-410694-rc2)

The proposed two-clock count at exponent **410694** has now been accepted by both [Linux Nanoda](research/Direction2-410694/evidence/nanoda/D2.log) and [Windows Lean (`leanchecker`)](research/Direction2-410694/evidence/leanchecker/kernel.log) on separate hosts for the same `Solution410694.ndjson` export ([summary](research/Direction2-410694/evidence/leanchecker/SUMMARY.txt)). A clean third-party rebuild remains untested.

## R130 · Prescribed first entries

[**Research prerelease**](research/FirstEntries/) · [PDF](research/FirstEntries/Paper.pdf) · [Paper](research/FirstEntries/Paper.md) · [Verification status](research/FirstEntries/VERIFY.md) · [中文导读](research/FirstEntries/ZH.md)

For general prescribed targets, R130 gives explicit bounds with onset exponent **764137** and denominator exponent **425280**. The three statements distinguish first accelerated entry, first ordinary entry and visits without a first-entry condition.

**Same-host Windows Lean (`leanchecker`) + statement/axiom audit + 16-thread Nanoda, plus Linux Nanoda, all accepted the same R130 export.** On Intel i9-14900K (127.77 GB RAM), the archived Windows receipt records full [statement and axiom audit](research/FirstEntries/evidence/leanchecker/statement_audit.log) (all three target theorem type DAGs matched identically; only `[propext, Quot.sound, Classical.choice]`), [official `leanchecker` acceptance](research/FirstEntries/evidence/leanchecker/kernel.log) ([summary](research/FirstEntries/evidence/leanchecker/SUMMARY.txt), wall `54,836.353 s` / `15h 13m 56s`, peak `5.922 GiB`), and [16-thread Windows Nanoda acceptance](research/FirstEntries/evidence/nanoda-windows/SUMMARY.txt) (`EXIT=0`, wall `18,230.561 s` / `5h 03m 51s`), alongside the earlier [Linux Nanoda replay](research/FirstEntries/evidence/nanoda/R130.log). A clean third-party source rebuild and Linux `bwrap` Comparator end-to-end exit remain open. [RC4 downloads](https://github.com/aaddbda/collatz-explicit-density-e146/releases/tag/r130-rc4)

## Inverse path results

[**Inverse path results**](research/SynchronizedPaths/) · [中文导读](research/SynchronizedPaths/中文导读.md) · [R114 release](https://github.com/aaddbda/collatz-support-841/releases/tag/v1.0.0)

Our [uniform support theorem](https://github.com/aaddbda/collatz-support-841/tree/v1.0.0) counts distinct normalized residues for every odd starting value coprime to three. The paths have a common length, a common exponent sum and a per-step cap of 24. Lean and Nanoda accepted the same export. The [comparison with community routing results](research/SynchronizedPaths/ROUTING.md) is a working note. Its proposed density bound remains unverified.

## Earlier density results

For a prescribed positive target coprime to three, review [E135 at e135-v1](research/E135/TABLE.md). The [R70 paper](research/CollatzSections/paper/main.pdf) gives a double exponential denominator for **more than a fraction 2⁻¹¹⁹** of the targets u in each specified finite progression. **The proof does not guarantee i = 0.** The density bound depends on the selected u through u^(25/11).

[Evidence index](research/EVIDENCE.md) · [Review guide](research/) · [Parameter table](research/E135/TABLE.md) · [Eleven statements](research/DECLARATIONS.md) · [Run the checks](research/REPLAY.md) · [Source changes](research/NOTICE.md)

This paper repository includes the R70 analysis snapshot. For E146 and E135 use the [separate Lean fork](https://github.com/aaddbda/CollatzPositiveDensity). The [R99 review branch](https://github.com/aaddbda/collatz-explicit-density-e146/tree/review-r99-finite-mass/research/FiniteMass) covers a finite model only.

## E146 paper and upstream submission

[![Formalized in Lean 4](https://img.shields.io/badge/Lean%204-v4.35.0--rc2-blue)](https://github.com/aaddbda/CollatzPositiveDensity/tree/improve-tower-e146)
[![Upstream PR](https://img.shields.io/badge/PR-AxiomMath%2FCollatzPositiveDensity%236-green)](https://github.com/AxiomMath/CollatzPositiveDensity/pull/6)

Companion paper, constant anatomy, spectral probes, and reproducible precomputation scripts for tightening the explicit triple-exponential lower-density tower exponent in [`AxiomMath/CollatzPositiveDensity`](https://github.com/AxiomMath/CollatzPositiveDensity) from **`E_tow = 163`** (`1 / 2^2^2^163`) down to **`E_tow = 146`** (`1 / 2^2^2^146`). The external headline constants (`g = 101/100`, `10.46 log n`, `3.4881 log n`, `t^(25/11)`) are unchanged; the internal bootstrap-transfer and propagation-tail constants are re-tuned (see the paper, Table 1).

## Later results

- [E135 Lean proofs](https://github.com/aaddbda/CollatzPositiveDensity/tree/e135-v1) and [verification records](research/E135/) improve the triple exponential bound for individual targets.
- [Inverse Collatz paths and explicit predecessor bounds (PDF)](research/CollatzSections/paper/main.pdf) gives a common-depth construction and a double exponential bound for a positive fraction of targets in finite progressions.
- [Research index and reproducibility guide](research/) covers the two results, their different quantifiers and the ongoing fixed-target experiments through R74.

## E146 comparison

| Track / Milestone | Gap $G$ | $r_*(\mathrm b)$ | $A_*(\mathrm b)$ | $a_{\mathrm{mx}}(\mathrm b)$ | $N_*$ | Conductor $q_*$ | Tower $E_{\mathrm{tow}}$ | Relative density gain |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Upstream `main` (`c2e1f71`) | `4096` | `3` | `17/10` | `29/20` | `9853` | 49 digits ($\sim 6.322 \times 10^{48}$) | **`163`** | $1\times$ |
| Intermediate `E162` | `6144` | `3` | `17/10` | `29/20` | `9795` | 49 digits ($\sim 3.550 \times 10^{48}$) | **`162`** | $2^{2^{2^{163}} - 2^{2^{162}}}\times$ |
| **Submitted `E146` (PR #6)** | **`6144`** | **`4`** | **`56/25`** | **`199/100`** | **`8667`** | **44 digits ($\sim 4.739 \times 10^{43}$)** | **`146`** | **$2^{2^{2^{163}} - 2^{2^{146}}}\times$** |

- **Lean 4 formalization branch**: [`aaddbda/CollatzPositiveDensity` (`improve-tower-e146`)](https://github.com/aaddbda/CollatzPositiveDensity/tree/improve-tower-e146)
- **Upstream PR**: [`AxiomMath/CollatzPositiveDensity#6`](https://github.com/AxiomMath/CollatzPositiveDensity/pull/6)
- **Trust anchor untouched**: `Challenge/Basic.lean`, `Comparator/comparator.json` and `lakefile.toml` are byte-identical to upstream `c2e1f71`. The sharpened statements live in the companion `Challenge/E146.lean` (with `collatzDensity_lt_e146`), checked by `Comparator/comparator_e146.json`.
- **Lean verification (`v4.35.0-rc2`)**: `lake build` (0 warnings in the recorded run); 0 `sorry` in `CollatzPosDens/` and `Solution/` (the `sorry`s in `Challenge/{Basic,E146}.lean` are the challenge statements themselves); `#print axioms` is `[propext, Classical.choice, Quot.sound]` for all nine exported theorems. The proofs use `decide +kernel` (kernel reduction) but no `native_decide`. See [`verification/`](verification/) for logs.

## Contents

- [`paper/main.tex`](paper/main.tex) — LaTeX source (single source of truth for the PDF).
- [`paper/refs.bib`](paper/refs.bib) — Bibliography.
- [`paper/collatz_explicit_density_e146.pdf`](paper/collatz_explicit_density_e146.pdf) — PDF compiled from `main.tex` with Tectonic. Distribute this seven-page version. Printing HTML can flatten nested exponents. Verify the archived PDF against [its SHA256](research/records.sha256).
- [`scripts/`](scripts/) — exact rational precomputation (`round35_*`, `round36_e146_constants.py`), JSON outputs, 24-thread C++17 hot-cylinder solver and the Level-3 spectral-gap probe. Scripts write their JSON next to themselves (no machine-specific paths).
- [`verification/`](verification/) — saved build / axiom-audit / comparator logs.
- [`Makefile`](Makefile) — `make pdf` (also available inside `paper/`), `make paper`, `make scripts`.

To rebuild the paper, run `make pdf` at the repository root or in `paper/`. A local build can differ in metadata from the archived PDF. Restore the archived file before checking its published digest, or build in a separate checkout.

## Reproducing E146 from the paper repository root

```bash
# 1. Lean formalization
set -e
DIR="$(mktemp -d)/proof"
git clone https://github.com/aaddbda/CollatzPositiveDensity.git "$DIR"
(
cd "$DIR"
git checkout --detach 6c161770363aaa00e6829a12d4350d9b5b71ffd8
lake exe cache get                       # Mathlib cache
# 2. Build
lake build && lake build Solution Solution.E146
# 3. Comparator for both challenges (needs `bwrap`; put the toolchain bin/ on PATH so `nanoda_bin` is found)
export PATH="$(dirname "$(lake env which nanoda_bin)"):$PATH"
lake comparator --config=Comparator/comparator.json
lake comparator --config=Comparator/comparator_e146.json
)
# 4. Exact constants (from this repository)
python3 scripts/round36_e146_constants.py   # prints "Found minimal N_star = 8667"
# 5. Other probes
python3 scripts/round35_level3_probe.py
g++ -O3 -std=c++17 -pthread scripts/round35_hot_cylinder.cpp -o /tmp/hot_cyl && /tmp/hot_cyl
# 6. Paper (Tectonic)
make paper
```

> The comparator results and logs are listed in [verification status](verification/comparator_status.md).

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
