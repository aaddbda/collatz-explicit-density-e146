# Eleven declarations in the R70 comparison

[Paper, §5](CollatzSections/paper/main.pdf) · [Comparator configuration](CollatzSections/comparator.json) · [Axiom audit](CollatzSections/verification/audit.log) · [Replay](REPLAY.md)

The first column links to the exact statement. The last column links to the proof declaration. The paper location points to the relevant result in the TeX source. The five density statements use a single good index set for all N. For each indicated progression, its size exceeds 2⁻¹¹⁹ of the window length. Membership of i = 0 is unresolved. The count depends on the selected target u through u^(25/11).

| Statement | Paper | Checked content | Proof |
|---|---|---|---|
| [`uniform_square_root_sections`](CollatzSections/Challenge/Comparison.lean#L67) | [Theorem 1, §3](CollatzSections/paper/main.tex#L53) | Choose j before t and the residue, with per-path budget 24 · 3^⌊(m+8)/2⌋. | [Lean](CollatzSections/Solution/Comparison.lean#L117) |
| [`parity_obstruction`](CollatzSections/Challenge/Comparison.lean#L62) | [Proposition 2](CollatzSections/paper/main.tex#L65) | At exact depth d, 3^m ≤ binom(⌊(B+d)/2⌋,d). | [Lean](CollatzSections/Parity.lean#L85) |
| [`missing_class`](CollatzSections/Challenge/Comparison.lean#L46) | [Proposition 5](CollatzSections/paper/main.tex#L200) | The obstruction at 221 digits, with residue 6275 modulo 3^8. | [Lean](CollatzSections/Solution/Comparison.lean#L54) |
| [`general_sections`](CollatzSections/Challenge/Comparison.lean#L51) | [Theorem 6](CollatzSections/paper/main.tex#L221) | Two sections cover every residue modulo 3^(3k+1). Their integer images are disjoint. | [Lean](CollatzSections/Solution/Comparison.lean#L59) |
| [`four_edge_cover`](CollatzSections/Challenge/Comparison.lean#L72) | [§3.2](CollatzSections/paper/main.tex#L385) | All classes at 380 digits, four edges, budget 2^350. | [Lean](CollatzSections/Solution/Comparison.lean#L124) |
| [`deep_cover`](CollatzSections/Challenge/Comparison.lean#L76) | [§3.2](CollatzSections/paper/main.tex#L385) | All classes at 433 digits, 18+2ℓ edges for 0 ≤ ℓ ≤ 2^329. | [Lean](CollatzSections/Solution/Comparison.lean#L128) |
| [`one_edge_density`](CollatzSections/Challenge/Comparison.lean#L10) | [Theorem 3, §4](CollatzSections/paper/main.tex#L138) | 220 digits, step 3^221. | [Lean](CollatzSections/Solution/Comparison.lean#L9) |
| [`two_edge_density_329`](CollatzSections/Challenge/Comparison.lean#L34) | [Theorem 3, §4](CollatzSections/paper/main.tex#L138) | 327 digits, step 3^329. | [Lean](CollatzSections/Solution/Comparison.lean#L39) |
| [`two_edge_density`](CollatzSections/Challenge/Comparison.lean#L22) | [Theorem 3, §4](CollatzSections/paper/main.tex#L138) | 328 digits, step 3^330. | [Lean](CollatzSections/Solution/Comparison.lean#L24) |
| [`four_edge_density`](CollatzSections/Challenge/Comparison.lean#L80) | [Theorem 3, §4](CollatzSections/paper/main.tex#L138) | 380 digits, step 3^384. | [Lean](CollatzSections/Solution/Comparison.lean#L133) |
| [`deep_density`](CollatzSections/Challenge/Comparison.lean#L92) | [Theorem 3 and Corollary 4](CollatzSections/paper/main.tex#L138) | 433 digits, step 3^(451+2ℓ). The corollary covers positive ℓ. | [Lean](CollatzSections/Solution/Comparison.lean#L148) |


The real square-root corollary, the asymptotic interpretation of the counting bound, relaxed budgets and literature comparisons are paper arguments. The existence half of Proposition 5 has no separate comparator entry. R71–R74 are outside this list.
