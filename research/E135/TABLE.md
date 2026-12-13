# E135 technical note and parameter audit

Review [e135-v1](https://github.com/aaddbda/CollatzPositiveDensity/tree/e135-v1) at `b85933d191c99774e059a963785a32c6e2c8f3c8`. This tag includes the proofs of `2e44079` and one subsequent change to formalization.yaml. [PR #6](https://github.com/AxiomMath/CollatzPositiveDensity/pull/6) covers E146 only. E136 is an intermediate commit. The [E146 paper](../../paper/main.tex) retains its original scope.

For each positive target t with 3 ∤ t, the new joint count for odd starts below N is at least

$$\left\lfloor\frac{N}{t^{25/11}\,2^{2^{2^{135}}}}\right\rfloor.$$

The time bounds use 10.46 log(n/t) and 3.4881 log(n/t) for a starting value n. The accelerated orbit reaches the odd part of t. See the [five exact comparison statements](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/Challenge/E135.lean) for the time cutoffs, special targets and strict inequality against the original density constant.

## What changed

The E136 construction uses eight bridge rows for odd crossing cases, a wider gap and three bootstrap stages. The last improvement uses parity. Within a fixed residue modulo an odd power of three, two different odd endpoints differ by a nonzero even multiple of the modulus. Thus their spacing is at least twice the modulus. The [history fiber proof](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Seed/S05HistFiberBound.lean#L186) uses this spacing to improve the histogram bound. Re-evaluating the geometric tail at the smaller generation threshold then gives the smaller conductor.

| Quantity | E146 | E136 | E135 |
|---|---:|---:|---:|
| Growth g | 101/100 | 101/100 | 101/100 |
| Gap G | 6144 | 12288 | 12288 |
| Stage height G/4 + 169 | 1705 | 3241 | 3241 |
| Stage rate b* | 65491/200000 | 232771/1000000 | 232771/1000000 |
| Bootstrap stages r* | 4 | 3 | 3 |
| Active K entries | 1200, 460, 260, 1024 | 1600, 500, 4500 | 1600, 500, 4500 |
| Bootstrap A* | 56/25 | 56/25 | 56/25 |
| Mixing exponent | 199/100 | 199/100 | 199/100 |
| Gap split | 3m/2 | 3m/2 | 3m/2 |
| RΩ / V* | 55 | 120 | 120 |
| Cap denominator | 79 | 77 | 77 |
| History bound | 360 | 372 | 200 |
| Generation threshold N* | 8667 | 7946 | 7917 |
| Tower exponent | 146 | 136 | 135 |

The conductor is $q_* = \lceil1668728(101/100)^{N_*}\rceil$.

| Revision | Exact conductor |
|---|---:|
| [E146](https://github.com/aaddbda/CollatzPositiveDensity/tree/6c161770363aaa00e6829a12d4350d9b5b71ffd8) | 47394956314913260860987235056234671117946540 |
| [E136](https://github.com/aaddbda/CollatzPositiveDensity/tree/6684b7979c80dde01483689e8388a505a2b0aa1d) | 36309613830779544090673791744472046022761 |
| [E135](https://github.com/aaddbda/CollatzPositiveDensity/tree/e135-v1) | 27208323983426239382725137541978220932920 |

## Arithmetic margins at E135

The bootstrap margin is 1 − budPlus, approximately 0.00353243. The interval below has width 10⁻¹⁵. Its width measures rounding precision. The [exact numerator and denominator](bootstrap.txt) are checked using rational arithmetic. The script checks arithmetic consistency given the bridge coefficients. The bridge inequalities require the Lean proofs.

| Check | Certificate | Remaining margin |
|---|---|---|
| Bootstrap budget | upper bound approximately 0.996467571219 | strictly between 3532428780980 and 3532428780981 units of 10⁻¹⁵ |
| [History](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhHhist.lean) | (25/64)(37783/77) ≤ 200 | 41025/4928 |
| [Tail](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/NstarTail.lean) | 94753013/136892773 + 200/2⁷⁰ < 6/7 | 23329309018091062266764516341/141412653147999347368848785408 |
| [Tower](https://github.com/aaddbda/CollatzPositiveDensity/blob/e135-v1/CollatzPosDens/Recipe/PhTowerConstantExp.lean) | 800 + 317q* < 200 · 2¹³⁵ | 86189890429906780338521349446170177537160 |

Run `python3 research/E135/check_constants.py` from the paper repository root with assertions enabled. The script reads [bridge coefficients](bridge_rows.json), evaluates the selected N* = 7917 and compares the result to [the full parameter snapshot](constants.json). The latter includes the schedule, deadlines, widths, discount and tail constants. The stored gap_to_6_7 precedes the last tail correction. Decimal values are for display. This calculation checks the selected parameters without asserting optimality or independently proving the bridge inequalities.

[Replay guide](../REPLAY.md) · [Comparator transcript](full-e135.log) · [Exit code](full-e135.exit) · [Axiom audit](e135_axioms.log) · [Provenance](../NOTICE.md)
