# Synchronized inverse paths across three scales

[中文导读](中文导读.md) · [Conditional routing note](ROUTING.md) · [Finite experiments](experiments/)

Which parts of an inverse path can be fixed before choosing its endpoint? This project studies that question in three different regimes. A uniform length lets us separate families of starting values. A uniform total exponent also controls their scale. Neither property by itself shows that the endpoints meet a particular set of residues.

| Result | What is shared | What is counted | Verification |
|---|---|---|---|
| [R70 · Inverse sections](../DECLARATIONS.md) | For each $m\ge15$, a common depth $2j$ with $2^j\le m$, chosen before the target | Every class modulo $3^m$ with exponent sum at most $24\cdot3^{\lfloor(m+8)/2\rfloor}$. A separate parity obstruction gives a necessary budget | [Eleven Lean declarations and comparator evidence](../EVIDENCE.md) |
| [R99 · Finite mass](https://github.com/aaddbda/collatz-explicit-density-e146/tree/9569824cafce327a90566e2019e303033025e632/research/FiniteMass) | One good set for both branches | More than 99.99% of the finite input classes admit witnesses on each branch with actual mass above 0.086. Separately, each start has projected mean at least 0.521 | [Exact statements](https://github.com/aaddbda/collatz-explicit-density-e146/blob/9569824cafce327a90566e2019e303033025e632/research/FiniteMass/Statements.lean) and historical kernel logs on the review branch |
| [R114 · Uniform support](https://github.com/aaddbda/collatz-support-841/releases/tag/v1.0.0) | For each odd unit x and $D\ge23$, one length $j\le4D+1$ and one exponent sum $E<11D$ | More than $(3^D)^{0.841}/(2^{49}D)$ normalized classes, with each exponent between 1 and 24 | [Independent Lean and Nanoda replay of the same export](https://github.com/aaddbda/collatz-support-841/blob/v1.0.0/VERIFY.md) |

**Where the arguments stop.** R70's density application covers more than a fraction $2^{-119}$ of each specified finite progression and may miss index zero. R99 allows exceptions and the two witnesses can differ. In R114 the count is of z modulo $3^D$ for endpoints $1+3z$. Its guaranteed fraction tends to zero, so an intersection with the R99 good set does not follow from these counts. The [second-tree experiment](experiments/) eliminates collisions within a single input on paper. Controlling collisions between inputs remains open.

## How the community results change the question

[Mazur's formalization](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/) establishes positive lower density for each fixed positive target coprime to three. [Shaik's preprint](https://aixiv.science/abs/aixiv.261017.000001) discusses ordinary time bounds above the critical rate. [Banthia's explicit result](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/Solution.lean) counts odd starts in $(N/3,N)$ reaching 1 within two deadlines, with denominator $2^{414806}$.

Our comparison focuses on the order of quantifiers, the edge cap, path costs and which endpoint coordinates are counted. We make no priority claim. The [working note](ROUTING.md) asks whether Banthia's arbitrary-target routing lemma and later receiver estimates can be combined. It gives the arithmetic and identifies the missing formal steps. **We have not verified a new Collatz density bound.**

## A checked counting argument

[Transfer.lean](Transfer.lean) proves five general lemmas. The last, `SynchronizedPaths.transfer`, combines two ideas.

1. If every sufficiently large set contains a reachable label, apply the hypothesis to the missed set. This bounds the number of missed labels, including among labels selected by a second test.
2. Suppose distinct representatives reach a nonperiodic point after exactly the same time. No forward orbit can visit two of them. Lower bounds on the numbers of earlier starts through each representative can therefore be added.

The hypotheses of the final lemma require the hitting property, distinct representatives, synchronization and individual counts. It does not assume a Collatz conjecture or establish those application-specific inputs. For R114, the sum of exponents is the time for the shortcut map that halves immediately after an odd step. The same counting principle applies if the target is nonperiodic and individual predecessor bounds are available.

### Checks

Use the [v1.0.0 support repository](https://github.com/aaddbda/collatz-support-841/tree/v1.0.0) with its pinned Mathlib installed. From this directory run

```bash
file="$PWD/Transfer.lean"
(cd "$SUPPORT/R113" && LEAN_NUM_THREADS=2 lake env lean -j2 -M3500 "$file")
python3 budget.py
bash experiments/replay.sh
```

Set SUPPORT to the absolute checkout directory. [Lean output](lean.log) records the local check and axioms, with no second-kernel claim for these five lemmas. The [integer script](budget.py) only checks arithmetic. The experiment is separate from the proposed routing application.

The exposition, scripts and proof development received AI assistance. The routing results and clock estimates cited below belong to the upstream authors. This directory includes no copied upstream proof tree.
