# Logarithmic-depth inverse Collatz paths and explicit predecessor bounds

[Working paper](paper/main.pdf) · [TeX](paper/main.tex) · [Independent statements](Challenge/Comparison.lean) · [Solution](Solution/Comparison.lean) · [Comparison log](verification/comparison.log) · [Attribution](NOTICE.md)

This R70 snapshot combines the two earlier manuscripts. For every m ≥ 15 one can choose a common depth 2j, with j ≥ 1 and 2^j ≤ m, **before** choosing the positive starting integer coprime to three or the requested residue modulo 3^m. Each path costs at most 24·3^floor((m+8)/2) in total exponent. The cost applies to one path. At exact depth d and cost at most B, coverage requires binom(floor((B+d)/2), d) ≥ 3^m.

Separate schedules at B = 2^350 give the following finite-window results.

| Endpoint digits m | Depth d | Progression step |
|---|---|---|
| 220 | 1 | 3^221 |
| 327 | 2 | 3^329 |
| 328 | 2 | 3^330 |
| 380 | 4 | 3^384 |
| 433 | 18 + 2l, 0 ≤ l ≤ 2^329 | 3^(451+2l) |

For each permitted t and each row, more than a fraction 2^(-119) of u = t + 3^(m+d)i, 0 ≤ i < 3^(q-m), satisfy both time bounds and the predecessor count in Theorem 3 for all N. Here q = ceil(1668728·(101/100)^9853). The double exponential denominator applies to those successful targets. The proof gives no guarantee for i = 0. The 18-edge schedule at m = 433 uses a different construction from the general logarithmic-depth theorem.

## Proof map

- Parity.lean counts paths via Pascal recursion. Square.lean chooses the common depth.
- OneBarrier.lean addresses complete one-edge coverage. QuadraticLift.lean, Phase.lean, Projection.lean and UniformSections.lean develop the two disjoint sections.
- Cascade.lean prescribes a sufficient input class. Chain.lean composes pairs. Records.lean gives the explicit schedules.
- LiftAverage.lean and the seed, clock and density modules connect the paths to finite counts. Section 5 of the paper maps the results to the eleven declarations in comparator.json.
- The real-valued square-root corollary, asymptotic comparisons, relaxed budgets and literature discussion are on paper. The exact statements checked are in Challenge/Comparison.lean.

## Replay on Linux

Use Elan with the pinned toolchain, Python 3.10+, Git, GNU coreutils and bubblewrap with user namespaces enabled. The archive excludes .lake. Retrieve the pinned dependencies on a networked machine. Run from the extracted project root.

    sha256sum --quiet -c verification/source.sha256
    lake exe cache get
    bash scripts/check.sh
    python3 scripts/verify.py --threads 24

The local run reused existing caches. The default Lake target alone omits the challenge and solution. The check script builds both, prints their solution axiom dependencies and compares deterministic Python outputs. The eleven challenge placeholders are intentional. The solution audit in verification/audit.log should contain only propext, Classical.choice and Quot.sound. Inspect the comparison log and exit status separately. The thread argument changes only the Nanoda worker count. To inspect the resolved comparator configuration add --show-config. A second independent operator should rerun the commands on a fresh checkout.

Run bash scripts/check-base.sh /path/to/upstream against a clone containing the commit in NOTICE.md. The expected diff is empty. To typeset, run tectonic main.tex in paper/.

## Supplemental checks

The five section samples cover 2,100 inputs. The path script checks 64 modular traces. The bounds script checks small parity cases, 1,986 levels and exact budget inequalities. The extension script enumerates all lifts within the prescribed class for k = 3 and n = 0, 1, 2 modulo 9·3^(2k+n). The 9,477 output requests give 66,339 input-output pairs. These computations help check implementation and interpretation. The proofs rely on none of the sample frequencies.

The recorded R70 comparison exited with status 0. Nanoda (24 workers) and the Lean default kernel both accepted the solution for all eleven declarations. This checks agreement with the challenge. An independent review of the mathematical interpretation is still needed.
