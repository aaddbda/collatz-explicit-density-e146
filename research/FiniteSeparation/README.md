# A finite bound for two misaligned boundary dates

**Scope.** This is a conditional arithmetic refinement of the two-boundary argument in [GettysburgResearch/collatz PR 252](https://github.com/GettysburgResearch/collatz/pull/252), pinned to [Separation.lean at 4087c9b](https://github.com/GettysburgResearch/collatz/blob/4087c9b7c79cfb89bce5daaad17f4f87fcf1dc07/research/survival-mixing-20261220/Separation.lean). The attached proof imports the original `Survival.Boundary`. It assumes two distinct shared centers and does not establish their existence, the probabilistic hypotheses of the underlying paper or any convergence result.

Let the two transition windows be [i,j] and [k,l], with lengths e=j−i and e′=l−k. Both have the same distinct integer centers u,v, target h and horizon N. With s=max(0,j−l), let b and d be the two initial ternary exponents.

The theorem `FiniteSeparation.shifted` proves

    100 · 4^s · 3^max(0,d−b) ≤ 4^e + 9^e.

Indeed each of the two boundaries supplies powers of two and three dividing u−v. The greater available exponent can be used for each prime separately. Their product divides the nonzero gap, so its absolute value is at least 2^(N−2j+2s) 3^max(b,d). The smallness bounds at i and j, together with the growth bound c≤b+2e for the ending ternary exponent, give

    100 |u−v| ≤ 2^(N−2j) 3^b (4^e + 9^e).

Cancel the positive common factor. Retaining the factor 100 is useful for short windows. In particular, e≤2 is impossible because 4²+9²=97.

Suppose d=base+δ and b≤base+2 max(0,i−k), as in the upstream separation theorem. Then i−k≤s+e′−e as an integer. The theorem `shifted_delta` gives

    100 · 4^s · 3^max(0,δ−2 max(0,s+e′−e)) ≤ 4^e + 9^e.

For e,e′≤3, `gap_three` proves δ≤2 in Lean. The only possible e is 3, and 4³+9³=793 forces s≤1. When s=0 the power of three bounds δ by 1. When s=1 it forces the exponent to be zero, allowing δ at most 2.

The independent Python calculation maximizes the allowed integer δ in the last inequality alone. It suffices to enumerate s≤2e since 4^e+9^e≤2·16^e. The table gives necessary upper limits, with no assertion that boundary data realizing the limits exist.

| Maximum length | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Relaxed cap on δ | impossible | impossible | 2 | 6 | 8 | 12 |

## Check

Use Bash, sha256sum, Python 3 and elan with Lean 4.35.0-rc2. From this directory, with the upstream file at hand, run

```bash
bash check.sh /path/to/Separation.lean
```

[Raw pinned input](https://raw.githubusercontent.com/GettysburgResearch/collatz/4087c9b7c79cfb89bce5daaad17f4f87fcf1dc07/research/survival-mixing-20261220/Separation.lean). The script checks its SHA-256 before compiling either file. The original definitions remain in the upstream project. The local theorems use only the Lean standard library and the imported definitions and lemmas. AI tools assisted in preparing this note and the proofs.
