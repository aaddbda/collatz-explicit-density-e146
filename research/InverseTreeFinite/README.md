# A uniform inverse-tree certificate at tolerance 0.001

For the shortcut Collatz map on all integers, let T(x) = x/2 for even x and T(x) = (3x+1)/2 for odd x. Let Aₖ(t) count the distinct integers x with Tᵏ(x) = t. Let Pₖ(t) count those x with 3 ∤ x. Depth is exact. There is no first-visit condition or restriction on the sign of x.

**Finite result.** For every integer t with 3 ∤ t and every k ≥ 6000, both Aₖ(t)^(1/k) and Pₖ(t)^(1/k) are within 1/1000 of 4/3. The certificate below gives a sufficient depth for this one tolerance. Minimality, a modulus for arbitrary tolerances, and constant-factor asymptotics remain open here.

The starting point is the inverse recursion in [singletaps' Lean development](https://github.com/singletaps/collatz-inverse-tree-growth/blob/0fa0771129f1aafc223822cb607bf98098d32455/lean/Ternary/LeafRecursion.lean). See also the [scope of the uniform asymptotic theorem](https://github.com/singletaps/collatz-inverse-tree-growth/blob/0fa0771129f1aafc223822cb607bf98098d32455/README.md#L57-L64). This note gives a separate, computer-assisted finite estimate. Its proof combines an induction below with integer checks in Python. No Lean formalization of this new estimate is claimed.

## Reproduce from source

On little-endian Linux with g++ supporting C++17 and unsigned 128-bit integers, Bash, sha256sum and Python 3.11+, run the following from this directory.

```bash
bash check.sh
```

The script uses a temporary directory, runs offline and needs no proof archive. It generates two vectors of 1,062,882 unsigned 64-bit entries each, compares their digests and checks every coordinate. The final success message is `PASS exact endpoint comparisons at depth 6000`. The files v100.bin and v-100.bin are respectively the lower and upper vectors in increasing order of positive residues coprime to three. The signs in the file names identify the two iteration modes.

## Why a finite check suffices

The inverse branches at an integer y are 2y and, when integral, (2y−1)/3. The second branch is odd, so the branches are disjoint. For a unit y (meaning 3 ∤ y), the second branch remains a unit precisely for y mod 9 in {2,8}. Once a reverse path reaches a multiple of three, doubling is its only continuation. Thus a unit endpoint of a reverse path has stayed in the units throughout. Paths of a fixed length from t are in bijection with distinct starting integers of the forward orbit, even for periodic targets, because T is a function.

Take M = 3¹³. For any vector z on unit residues define Lz and Uz by including z(2r mod M) at every unit r. If r mod 9 is 2 or 8, also add the minimum for L or the maximum for U of

    z( ((2(r+jM)−1)/3) mod M ),   j = 0,1,2.

Every y congruent to r modulo M, including negative y, has the form r+jM modulo 3M for one such j. Thus the actual odd child lies among those three residues. There is no assumption that child choices at different depths are independent.

Write l = 1333077/1000000 and h = 1333635/1000000. [verify.py](verify.py) checks, with arbitrary precision integers, that

    Lv ≥ l v,    Uw ≤ h w,
    0 < min v,   max v < 4 min v,
    0 < min w,   max w < 4 min w.

The candidate generator iterates each extremal map 130 times with integer rescaling. Its convergence is irrelevant to the proof. The checker independently enumerates the three child classes from the lift formula.

At depth zero P₀(y)=1 lies between v(r)/max v and w(r)/min w. Suppose the bounds with factors lᵏ and hᵏ hold for every unit y. At depth k+1 sum the two child bounds when both are present, or just the even one otherwise. Bounding the actual odd coordinate by its minimum or maximum gives the induction step by the vector inequalities. Consequently

    lᵏ / 4 ≤ Pₖ(t) ≤ 4 hᵏ.

A path counted by Aₖ either remains in the units or first leaves after j unit steps for exactly one j < k. Each of the Pⱼ(t) prefixes has at most one exit child and then at most one continuation. It follows that

    Pₖ(t) ≤ Aₖ(t) ≤ Σ₀≤ⱼ≤ₖ Pⱼ(t) ≤ 4 hᵏ⁺¹/(h−1) < 16 hᵏ.

The last comparison uses 4h/(h−1) < 16. The checker verifies the two strict rational comparisons

    (l / (4/3 − 1/1000))^6000 > 4,
    ((4/3 + 1/1000) / h)^6000 > 16.

Both bases exceed one, so both inequalities persist at every larger integer depth. Taking positive k-th roots proves the stated uniform estimate.

AI tools assisted with the argument, implementation and checks. This finite estimate does not establish orbit convergence or a density theorem.
