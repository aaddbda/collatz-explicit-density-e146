# Explicit two-clock estimates for prescribed Collatz first entries

Research prerelease · 19 December 2026 · RC4 · R130 · [Typeset PDF](Paper.pdf) · [LaTeX source](Paper.tex)

> **Windows Lean (`leanchecker`) and Linux Nanoda accepted the same R130 export.** We infer the three statement comparisons and axiom checks from Linux Comparator reaching kernel replay. No individual stage receipts or successful end-to-end exit are available. See the [verification record](VERIFY.md) for the exact scope of completed checks.

## Abstract

We sharpen the constants in a uniform finite count for prescribed Collatz first entries. For every odd b coprime to three, B ≥ b and N ≥ 2^764137 B, at least N/(2^425280 B) odd integers in (N/3,N) have first accelerated entry into [1,B] at b within 3.47606 log(n/B) steps. The same integers reach b within 10.42818 log(n/b) ordinary steps. The proof normalizes inverse slopes by their running minimum, bounds the affine error at each depth, sums a geometrically weighted count of low stops, synchronizes a large family of paths by recovering an exact clock from a short label, and counts routing failures in just one residue class. We give explicit variants for ordinary first landing and prescribed visits, and consequences for untimed densities and observed minima. A finite integer certificate records the routing estimates. The proof uses an existing Lean development for the analytic and dynamical inputs.

## Background and comparison

The closest comparison for the two first-entry statements is [Rahil Banthia’s pinned formalization](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89). Its [accelerated entry](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/Level/Descent/Base/Entry.lean) and [ordinary landing](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/Level/Descent/Landings/Landing.lean) estimates have onset and denominator exponents 4,269,617,743 and 3,746,232,315. We compare the same interval, parity, clocks and target hypotheses. All comparisons in this paper refer to that revision. The constants remain too large for empirical frequency estimates.

Related public manuscripts discuss [uniform first landing and passage times, rStation 12, Theorem 14](https://rstation.ai/problems/collatz/papers/12) and [common-length routing, rStation 48, Theorem 8](https://rstation.ai/problems/collatz/papers/48). We make no priority claim for the qualitative phenomena. Neither is a hypothesis of our proofs. We use the upstream entropy split, weight estimates, local expansion machinery, forecasts and qualitative progression limits. We describe the additional constructions and arithmetic below, referring to the linked Lean modules for the inherited estimates. This is a proof relative to those results.

## 1. Statements

Let C halve even integers and send odd x to 3x+1. Write o(x) for the odd part of a positive integer and S(x)=o(3x+1) on odd x. Set Q=2^764137 and H=2^425280. All parameters are positive integers unless specified otherwise. Unmarked logarithms are natural. In each of the next three statements we count odd n in the open interval (N/3,N).

**Theorem 1.** Suppose b is odd, 3 does not divide b, b≤B and N≥QB. At least N/(HB) starts have first S-entry into [1,B] at b by time 3.47606 log(n/B) and reach b under C by time 10.42818 log(n/b). The ordinary visit need not be the first.

**Theorem 2.** Suppose 3 does not divide b, b≤B<2b and N≥22Qb. At least N/(22Hb) starts have first C-entry into [1,B] at b by time 10.42818 log(n/b). Here b may be even.

**Theorem 3.** For any positive u coprime to three and N≥Qu, at least N/(Hu) starts reach u under C and o(u) under S by times 10.42818 log(n/u) and 3.47606 log(n/u), respectively. This statement imposes no first-entry condition.

## 2. Relative tree and synchronization

Use the shortcut map T, given by C on even inputs and C followed by one halving on odd inputs. On the inverse tree rooted at v ≡ 2 modulo 3, the main arm sends x to 4x. A side arm uses an odd z with 3z+1=2x, taking z or 2z so that the new endpoint is again 2 modulo 3. If neither is admissible, only the main arm is used. See [Path119](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R119/Path119.lean). For a path with j odd updates and E halvings in the shortcut representation, let s=2^E/3^j. Include the initial slope 1 in the running minimum. The relative height r=s/min s updates along a branch of multiplier λ by r′=max(1,λr). The branch multipliers are 4, 2/3 and 4/3, with the latter two subject to admissibility. For a root v and terminal integer x, the affine path estimate gives x≤sv≤x+jr/2.

**Lemma (relative reset).** Assume a child carries mass m≤1, its weight W is at least one and the unreset cap m≤W(λr)^(-α) holds whenever λr≥1. Then m≤W(r′)^(-α). Indeed, the only remaining case gives r′=1. This avoids conditioning on the time of the last minimum.

**Lemma (finite cut and common label).** Assign a value to each state of a well-founded tree with decreasing natural rank. A terminal state x admits a finite set of leaves contained in its own region area(x) and paying at least its value. A unary successor dominates its parent. At a binary split the child values sum to at least the parent value. Child leaf regions lie inside their parent region and sibling regions are disjoint. Assume payment is additive on disjoint sets. If the payment of any resulting root cut is at most P+c|A| for its set A of successes, c≥0, and successes have labels in a finite set T, then

    P + c k |T| < root value

implies that some label occurs at least k times.

*Proof.* Induct on rank, taking the given terminal cut, the successor cut or the disjoint union of the two child cuts. This gives a cut paying at least the root value. If no label occurs k times, summing the fibre bounds gives |A|≤k|T|, a contradiction. ∎

The original abstract lemmas are in [Tree121](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R121/Tree121.lean). The concrete proof invokes [R122.synchronize](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R122/Tree122.lean). For the concrete cut we retain [R130.grow](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Build130.lean), which uses Banthia's entropy split with remaining odd depth d, mass m and value 0.0285 d m − m log(Xm). The main child retains odd depth while the side child spends one unit. A separate decreasing rank comes from the remaining halving budget. The concrete application uses the general common-label lemma directly.

Take v≡2 mod 3 and v>6·2^1571. With D=690000, M=3^11991, X=2^19067 and α=1127/1250, the inherited table gives 1≤W<2^27. Maintain mass at most both (219/220)^j and Wr^(-α). A live crossing r≥M/4 costs at most 2^(-17106) in mass. Let A denote the successful crossings. The leaf count is at most X. At a low stop charge the depth-dependent mass bound q^j with q=219/220. Using the estimate below, the cut payment gives

    V = 0.0285 D − log X ≤ 1 + 20000 · (291/1000 + |A| / 2^17106).

**Lemma (affine error).** At every vertex, 0≤sv−x≤jr/2.

*Proof.* The root has zero error. The main arm multiplies the error and r by four. For the two admissible side arms the new errors are respectively (2δ+1)/3 and (4δ+2)/3, where δ=sv−x. The old contribution is at most j r′/2 in both cases. For the first arm the added 1/3 is at most r′/2 since r′≥1. For the second arm 2/3≤r′/2 since r′=4r/3≥4/3. Both arms increase j by one. See [Affine130](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Affine130.lean). ∎

**Lemma (weighted low stops).** The sum of q^j over the low stops is at most 291/1000.

*Proof.* Write c=2^(-1555). At a low stop r=1 and c/2≤s<c. For fixed j the half-open interval determines E because successive slopes differ by a factor of two. The root is excluded and only the first side arm can end at r=1. Hence x is odd and congruent to 2 modulo 3, so x≡5 modulo 6. All such x lie in a common interval of length j/2. The endpoint and E recover the path, so this layer has at most ⌊j/12⌋+1 elements. Moreover E≥j and (3/2)^2658≤2^1555 imply j≥2659.

For a finite collection with at most (j+12)/12 points at depth j, sum the differences

    T(j) = 220(j+231)q^j/12,
    T(j) − T(j+1) = (j+12)q^j/12.

The remaining terminal term is nonnegative. The desired bound follows from T(2659)≤291/1000, checked by multiplying through by 12000 · 220^2659. This refines the [linear layer estimate](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R128/Weighted128.lean). The [layer proof](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Sparse130.lean) and [payment proof](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Stop130.lean) use only finite sums. ∎

**Lemma (compressed labels).** Two successful paths of the same odd depth j have halving counts differing by at most 1557. Indeed, on a live crossing we have M/4≤r≤M and r≤2^1555 s, while s≤r. Thus the ratio between the larger and smaller slopes is at most 2^1557. At fixed j the ratio is exactly two raised to the absolute difference of their halving counts. Equality of E modulo 1558 therefore implies equality of E. ∎

Thus (j,E mod 1558) uses at most 690001 · 1558 labels. If every fibre had fewer than 2^17071 crossings, the payment bound would imply

    V ≤ 1 + 20000 · (291/1000 + 690001 · 1558 / 2^35) < 6447.

But V>6448 by the upper bound on log 2. The [synchronization proof](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Tree130.lean) recovers a common (j,E) on at least 2^17071 paths.

## 3. From paths to one residue class

Write t₀ = 2^17050. At fixed (j,E), all endpoints lie in an interval of length at most jM/2 by the affine bounds. The endpoint and E determine the path. Thus at most ⌊j/2⌋+1 endpoints of the synchronized family occupy any one residue modulo M. Since 6·345001 ≤ 2^21, the family of size at least 2^17071 supplies a set A of at least 6t₀ distinct residues. Every one has residue 2 modulo 3, even after projection modulo M.

**Single-digit counting lemma.** Let q=2400, R=9591 and C₀=436682. A route from x to F is a shortcut inverse word of length C₀ with R odd inversions and terminal residue in F modulo 3^q, in the sense of [Routed](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/Level/Count/Lift/Lift.lean). Let Uᵢ count the failures among i+3u with 0≤u<3^11990. Suppose

    Uᵢ^65536 · 2^X₀ ≤ (3^11990)^65536,  i=1,2.

If X₀ ≥ 127889408, at least t₀ members of A admit routes to F.

*Proof.* The integer inequality (3^11990)^16 ≤ 5^16 · 2^304023, raised to 4096, gives U₂ ≤ 5t₀ because 304023·4096 − 17050·65536 = 127889408. Every failed member of A is uniquely of the form 2+3u in the stated range. Subtraction proves the result. ∎

The hypothesis on A is essential to this accounting. The earlier estimate with arbitrary unit digits used a threshold of 128000000. [Select130](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Select130.lean) proves the stronger input condition for the actual family. The final target restrictions in Section 1 are unchanged.

## 4. Certifying the receiver set

The same finite set F must support both the failure bound and a dynamical visit estimate. [Offers127](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R127/Offers127.lean) invokes the upstream selection theorem once. Its loss inequality supplies the arithmetic input for that F, and its membership guarantee supplies the early visit property for every member of F. No intersection of two independently selected sets is needed.

### 4.1. Sparse reconstruction and local geometry

A fine cell in row k at budget index b₀ stores a scaled deficit X₀ for R=36+13k and C₀=187k+107b₀. Larger deficits give stronger upper bounds on the number of failures. A cell can be weakened from a certified cell at the same depth if the budget increases and the claimed deficit decreases. Other cells use the upstream transition test or a new certified local expansion. Each mixed transition reads earlier rows. The external same-depth sources are already certified, so their reuse introduces no circular dependence.

[Geometry127](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R127/Geometry127.lean) constructs a profile at width 7230 with four short rows and low groups of sizes 6,3,3. Changing the lags from (66,43,17) to (66,44,17) and changing the prefix and suffix layouts increases the shift from 3018 to 3028. The additional lag in the second group means the new choice need not dominate everywhere. The integer cover test implies the geometric direction bounds, which yield the allocation and local expansion laws. [Start127](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R127/Start127.lean) uses these laws in 101 cells at row 164. The remaining cells comprise 643 references to certified entries and 512 original mixed steps.

Starting the reconstruction at row 162 gives row 180 at b₀=2542 with R=2376, C₀=305654 and X₀=25049085. In a [numerical comparison](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R127/ablation) with identical endpoints and the new profile disabled, the value is 25049082. Both exceed the requirement below. The difference is three units of 1/65536 bit. This comparison is a computation outside the formal proof. We retain the profile to show how to certify an alternative geometry under the same expansion law.

### 4.2. Integer sweeps and reverse thresholds

Here is the arithmetic for one sweep in [Sweep127](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R127/Sweep127.lean). For a chosen option with parameters D,s,t put a=(D−91)t and d=D(s+t). Start at the last option and work backwards. Given the input x, the last increment and each preceding increment with successor w are respectively

    floor((50a(x−155·65536)−d·65536)/(50(d−a))),
    floor((143·50ax+50·1790aw−143d·65536)/(50(143(d−a)+1790a))).

Add the final increment to x. The [phase constraints](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/Level/Count/Forecast/BudgetCompare.lean) and [inductive bounds](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/Level/Count/Forecast/BudgetBound.lean) justify this operation on the certified inputs. The proof checks 38 cube estimates and 64 options.

| Sweep | Blocks | Preliminary | Added cost | Cumulative cost | Output deficit |
|---:|---:|---:|---:|---:|---:|
| 1 | 36 | 8 | 10491 | 316145 | 29571780 |
| 2 | 42 | 8 | 11331 | 327476 | 35229728 |
| 3 | 46 | 7 | 12032 | 339508 | 41944675 |
| 4 | 52 | 7 | 13079 | 352587 | 50168305 |
| 5 | 58 | 6 | 14003 | 366590 | 60080592 |
| 6 | 66 | 6 | 15351 | 381941 | 72300606 |
| 7 | 73 | 5 | 16617 | 398558 | 86980949 |
| 8 | 84 | 4 | 18055 | 416613 | 105119707 |
| 9 | 98 | 4 | 20069 | 436682 | 127891454 |

The 555 blocks increase R by 7215 to 9591. The output exceeds the single-digit threshold by 2046.

**Reverse certificate.** For the specified nine integer maps, with subtraction truncated at zero, the final value is at least 127889408 if and only if the initial value is at least 25048701.

*Proof.* Each update is monotone in x and w. For an integer map f, the two adjacent tests f(z−1)<y≤f(z) with z>0 characterize the preimage of [y,∞) as [z,∞). [Reverse127](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R127/Reverse127.lean) checks these inequalities nine times and composes the equivalences. The [boundary data](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R127/inverse) list both adjacent outputs. ∎

The realized input exceeds the required value by 384. Truncation extends the formula to small inputs. The forward proof independently verifies feasibility on the actual inputs. A script checks that the forward and reverse option lists agree. This exact threshold concerns the fixed formulas alone. Floating-point screening, pruning and restricted profile choices in the search cannot establish global optimality.

## 5. Paying the clocks and counting disjoint families

For Theorem 1, the upstream anchor construction, followed if necessary by doubling, gives a nonperiodic shortcut state v congruent to 2 modulo 3, with

    6·2^1571 B < v ≤ 2^1578 B.

Its guarded path leads to the prescribed odd b using at most one odd update. For each crossing, the affine inequality and r≤2^1555 s imply 2Br<x, since 2B+j/2≤6·2^16 B. The [crossing estimate](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Guard130.lean) therefore gives both a guard against premature entry and

    2^9591 B < x ≤ 3^11991 · 2^1578 B.

Apply the single-digit lemma to the projected endpoints, retaining one original endpoint for each surviving residue. Route congruence transfers the certificate to the actual integer. The inverse word supplies a receiver t in the required residue class modulo 3^2400. The upper bound 3^9591 t ≤ 2^436682 x and 3^2400 ≤ 2^3804 give t ≤ 2^442064 B. In the other direction, the trace gives t ≥ 2^(436682−2·9591) x, so t ≥ 2^427091 B. This last step uses the exponential lower bound on x. See [Price130](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Price130.lean) and [Bridge130](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Bridge130.lean).

For a trace from u to t with r₀ odd inversions and E₀ halvings, the relative cost satisfies r₀+E₀ ≤ log₂(t/u)+3r₀. This follows by taking logarithms of 2^E₀ u ≤ 2^(2r₀) t. With r₀≤690000+9591+1 the time comparison has positive slack.

    861·427091 − 70500000 − 416·699592 = 6195079 > 0.

The [middle comparison](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R123/Mid123.lean) uses the same terminal forecasts as the upstream argument. Put ℓ=log₂(N/((9/4)t)). For ℓ≥322071 we have ℓ+70381≥392452>0.416·943393. Since the central growth coefficient is below 0.416, the [chosen horizon](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R122/Date122.lean) reaches the first retained date. The bound propagates through stopping, padding and the final window. At and above 149999998 the late estimate applies. The condition N≥2^322073 t absorbs 9/4. Thus K=442064+322073=764137 suffices.

The receiver counting theorem gives each retained x a family of size at least N/(2^266 · 2^442064 B) meeting both deadlines. Each orbit visits x and then reaches v after the same E shortcut steps. Two different endpoints cannot occur on the same such orbit. Otherwise the two arrival times at v differ, contradicting nonperiodicity, or they coincide, forcing equality of the endpoints. Adding the disjoint families proves Theorem 1 with L=442064+266−17050=425280. The nonperiodicity argument concerns v and allows a periodic target.

For Theorem 2 use an odd predecessor z prime to three with 2b≤z≤22b and 3z+1=2^k b for k≤6. The first entry at z with threshold z converts to ordinary first entry there. All intermediate states before b on the last segment exceed B because B<2b. The [time comparison for the final segment](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R118/Landing118.lean) completes the argument in [Entry130](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Entry130.lean). For Theorem 3 [Hit130](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Hit130.lean) instead keeps the ordinary trace to u and projects it to the accelerated visit to o(u). A visit to o(u) alone would not guarantee a visit to u.

## 6. Consequences

By the upstream progression limit theorem, for b≤B the untimed ordinary first-landing event has a common natural density on all fixed arithmetic progressions of positive step. It is positive precisely when B<2b and 3 does not divide b, and then is at least 1/(22Hb). If the ordinary orbit of x>0 stays at or above M, the density of starts also staying at or above M and meeting that orbit is at least 1/(H floor((3x+1)/2)). These statements concern the untimed events.

Let Z(N,T) sum the minimum of the ordinary iterates at times 0 through T over odd starts in (N/3,N). For a finite set F of odd units b≤D satisfying S^i(b)≥b for every i, we obtain Z(N,T)≥N|F|/H whenever N≥QD, uniformly in T. Each such b supplies at least N/(Hb) starts whose global minimum is b. Their observed minima are at least b, and distinct global minima give disjoint families. See [Transfer130](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Transfer130.lean) for the corresponding estimate for disjoint nonrepeating components.

More explicitly, let A be a finite set of positive odd starts at most D such that S^i(x)=S^j(y) for x,y in A implies x=y and i=j. Then for N≥QD·2^k we have Z(N,T)≥N(|F|+k|A|)/H. The upstream marking argument assigns one further distinct minimum to each orbit in each of k dyadic bands. These estimates leave open the existence of a natural density for the time-restricted sets.

## 7. Comparison and reproducibility

| Version | Entry cost | Sweep cost | Total cost | K | L |
|:--|--:|--:|--:|--:|--:|
| R123 | 313304 | 132787 | 446091 | 775839 | 436982 |
| R124 | 305333 | 132530 | 437863 | 767611 | 428754 |
| R125 | 305333 | 131603 | 436936 | 766684 | 427827 |
| R126 | 305119 | 131642 | 436761 | 766509 | 427652 |
| R126B | 305226 | 131531 | 436757 | 766505 | 427648 |
| R127 | 305654 | 131028 | 436682 | 766430 | 427573 |
| R128 | 305654 | 131028 | 436682 | 764698 | 425841 |
| R129 | 305654 | 131028 | 436682 | 764453 | 425596 |
| R130 | 305654 | 131028 | 436682 | 764137 | 425280 |

The change from R126B to R127 spends 428 extra bits on the entry and saves 503 in the sweeps. Both exponents decrease by 75. The geometry comparison in Section 4 shows why we attribute this gain to the budget allocation. The next three changes leave the routing certificate fixed. Depth weighting saves 1732 bits, the congruence restriction saves 245, and the half-width estimate together with the revised label and guard budgets saves another 316. The separate upstream [all-sizes count for convergence to 1](https://github.com/anotb/collatz-density-local/blob/11411b546e6fe269463730e0ff381ae435297b89/Level/Count/AllSizes.lean) addresses a different target regime. No improvement for that special problem is claimed.

[Audit130](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/Audit130.lean) restates the three finite events independently of the project predicates and places the deficit and visit condition under one existential quantifier. The [signature check](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/compare.log) compares 15 theorem statements and five definitions with the pinned source. The [arithmetic checks](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/numeric.log) and [row audit](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R127/auditrows.log) complement the Lean proofs. The [module replay](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/sources/R130/replay.log) covers 13 modules with previously compiled dependencies. The [verification record](VERIFY.md) documents both kernel acceptances and the Linux statement and axiom checks. The redundant Linux kernel replay was stopped before a full Comparator exit.


## References and proof materials

1. Rahil Banthia, [An explicit lower bound for Collatz convergence](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89), Lean source at revision 11411b5. The comparisons in this paper concern Entry and Landing in the Descent library.
2. [First-landing bounds and canonical inverse laws for Collatz](https://rstation.ai/problems/collatz/papers/12), rStation 12, Theorem 14. Its source interval is (X/4,X] and its constants are existential.
3. [Hierarchical Syracuse renewal and linear valuation budgets for modular routing](https://rstation.ai/problems/collatz/papers/48), rStation 48, Theorem 8.
4. [A uniform linear lower bound for Collatz predecessor counts, from joint Syracuse atoms at fixed valuation](https://rstation.ai/problems/collatz/papers/10), rStation 10. The predecessor count does not require first entry.
5. Kenny Lau, [Explicit positive lower density for the Collatz Conjecture](https://hexagonmath.org/2610.00249v1), version 1. The special target in that result is 1.

The rStation manuscripts are cited for comparison. None is needed for the verification. The [source index](https://github.com/aaddbda/collatz-explicit-density-e146/blob/d67024eac331222a9c48252a5ba1157ae65d790b/research/FirstEntries/SOURCE-SHA256) identifies the local proof files byte for byte.
