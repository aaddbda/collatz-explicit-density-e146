# Sharpening Explicit Positive Lower Density for Collatz Convergence (`E_tow: 163 → 146`)

[![Formalized in Lean 4](https://img.shields.io/badge/Lean%204-v4.35.0--rc2-blue)](https://github.com/aaddbda/CollatzPositiveDensity/tree/improve-tower-e146)
[![Upstream PR](https://img.shields.io/badge/PR-AxiomMath%2FCollatzPositiveDensity%236-green)](https://github.com/AxiomMath/CollatzPositiveDensity/pull/6)

Companion paper, constant anatomy, spectral probes, and reproducible precomputation scripts for tightening the explicit triple-exponential lower-density tower exponent in [`AxiomMath/CollatzPositiveDensity`](https://github.com/AxiomMath/CollatzPositiveDensity) from **`E_tow = 163`** (`1 / 2^2^2^163`) down to **`E_tow = 146`** (`1 / 2^2^2^146`) without weakening any secondary constant (`g = 101/100`, `10.46 log n`, `3.4881 log n`, `t^(25/11)`).

## Headline Comparison

| Track / Milestone | Gap $G$ | $r_*(\mathrm b)$ | $A_*(\mathrm b)$ | $a_{\mathrm{mx}}(\mathrm b)$ | $N_*$ | Conductor $q_*$ | Tower $E_{\mathrm{tow}}$ | Relative Density Gain |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Upstream `main` (`c2e1f71`) | `4096` | `3` | `17/10` | `29/20` | `9853` | 49 digits ($\sim 6.322 \times 10^{48}$) | **`163`** | $1\times$ |
| Intermediate `E162` | `6144` | `3` | `17/10` | `29/20` | `9795` | 49 digits ($\sim 3.550 \times 10^{48}$) | **`162`** | $> 2^{2^{162}}\times$ |
| **Submitted `E146` (PR #6)** | **`6144`** | **`4`** | **`56/25`** | **`199/100`** | **`8667`** | **44 digits ($\sim 4.739 \times 10^{43}$)** | **`146`** | **$2^{2^{163} - 2^{146}}\times$** |

- **Lean 4 formalization branch**: [`aaddbda/CollatzPositiveDensity` (`improve-tower-e146`)](https://github.com/aaddbda/CollatzPositiveDensity/tree/improve-tower-e146)
- **Upstream PR**: [`AxiomMath/CollatzPositiveDensity#6`](https://github.com/AxiomMath/CollatzPositiveDensity/pull/6)
- **Lean build verification (`v4.35.0-rc2`)**: `lake build` (`4413 jobs`, 0 warnings) and `lake build Solution` (`4414 jobs`), 0 `sorry` outside `Challenge/Basic.lean`, and `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]` for all four exported challenge theorems. (Local `lake comparator --config=Comparator/comparator.json` was not completed because `nanoda_bin` / Rust `cargo` is absent in our build environment.)

## Contents

- [`paper/main.tex`](paper/main.tex) — Complete LaTeX source.
- [`paper/refs.bib`](paper/refs.bib) — Bibliography.
- [`paper/collatz_explicit_density_e146.pdf`](paper/collatz_explicit_density_e146.pdf) — Compiled PDF preprint.
- [`scripts/`](scripts/) — Exact rational precomputation scripts (`round35_*`, `round36_e146_constants.py`), JSON outputs, 24-thread C++17 hot-cylinder solver (`round35_hot_cylinder.cpp`), and Level-3 Markov spectral gap probe (`round35_level3_probe.py`).

## Reproducing the Numerical Probes & Rational Precomputations

```bash
# 1. Exact rational constants for E_tow = 146 (N_* = 8667, q_* 44 digits)
python3 scripts/round36_e146_constants.py

# 2. Level-3 Markov transition spectrum on (Z/3^q Z)^x (spectral gap Theta(3^{-2q}))
python3 scripts/round35_level3_probe.py

# 3. 24-thread C++17 mod 3^q cylinder weight probe (q = 1..11)
g++ -O3 -std=c++17 -pthread scripts/round35_hot_cylinder.cpp -o /tmp/hot_cyl && /tmp/hot_cyl
```

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
