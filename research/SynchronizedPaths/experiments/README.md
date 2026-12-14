# R115 · Collisions after a second inverse tree

**Status.** Paper arguments and reproducible finite tests. The R114 kernel replay does not include these claims.

## One common time with no collisions inside each input

Set $D=2^{167}$ and $q=3^D$. Use the actual witnesses from the [support theorem](https://github.com/aaddbda/collatz-support-841/tree/v1.0.0). Keep one integer $z$ per normalized residue, giving $m>q^{0.841}/2^{216}$ inputs $y_0=1+3z$. Replacing z by a residue representative can change later admissibility.

Take $n=\lceil159D/1000\rceil+250$ inverse steps $y_i=(4^{b_i}y_{i-1}-1)/3$ with $1\le b_i\le9$ and $y_i\equiv1\pmod3$. The three allowed choices have the form $c_i+3t_i$ with $1\le c_i\le3$ and $t_i=0,1,2$. Under independent uniform choices of the indices, the three children differ successively by 3 modulo 9. Thus the next c has conditional mean 2 given the current parent.

The half-exponent sum s has mean at most $5n+1$. Markov bounds the fraction above $11n/2$ by $(10n+2)/(11n)$. Also $s\ge n+3\sum t_i$, and the random term on the right has mean $3n$ and variance $6n$. Chebyshev bounds the fraction below $3n$ by $6/n$. More than 1/16 remain for $n\ge256$. Pool all inputs and select the most populated sum in that band. The number of retained paths satisfies

$$N\ge m3^n/(96n)>256q,$$

since $3^{250}>2^{396}$ and $96n<2^{172}$. The total exponent of the support segment and extension is less than $11(D+n)<2^{171}$.

Write the final value as $1+3v$ and let $S_i$ denote partial sums of b. Then

$$3^n(1+3v)=4^s(1+3z)-R,\qquad R=\sum_{i=1}^n3^{i-1}4^{s-S_i},\quad 0<R<4^s.$$

The last inequality uses $S_i\ge i$. For fixed z the output diameter is less than $L/3$, where $L=4^s/3^n<3^{6n}<q$. Equal residues therefore force equal integers. Inverting from the end recovers each last exponent by the valuation of $3y_i+1$, so paths from the same input do not collide.

## The remaining obstruction

Let $B_z$ be the final set of residues for z, $m_z=|B_z|$, and $C=N+\sum_{z\ne w}|B_z\cap B_w|$ with ordered pairs. Cauchy gives union size at least $N^2/C$. The project criterion $qC\le15096N^2$ remains open at the intended scale.

For $z>w$, a collision requires a positive integer k with $|L(z-w)-kq|<L/3$. Its 2-adic valuation must be even and at least 2. Indeed, strip the common suffix. Each matched step contributes twice its half-exponent to the valuation of the output difference. At the first differing pair, odd predecessors force the contribution to be twice the smaller half-exponent. Identical words would force $q\mid z-w$. Since $3q$ is odd, the same valuation holds for k.

A distance test alone cannot close this estimate. Charge each surviving pair the smaller of its two cardinalities and include the diagonal. Split the circle of circumference q into $J=\lceil3q/L\rceil$ equal half-open arcs. Every pair of distinct inputs with $Lz\bmod q$ in one arc survives. As $m_z\le3^n$, the resulting upper estimate G is at least $N^2/(J3^n)$ by Cauchy on the arc totals. Thus $qG/N^2\ge(64/9)^n/4$ using $s\ge3n$. This is a lower bound on a loose estimate, not on the actual collision count.

## Reproduction and interpretation

Run `bash replay.sh` here on Linux with Python 3.11+. The script checks the tables and logs in a temporary directory with a 1 GiB address-space limit. The second implementation shares the first-stage enumerator.

- [Main table](data.csv) uses first-stage D = 31, twelve inputs x = 1 + 6i for i from 0 through 11, four extension lengths and nine final projections. The largest first-stage group fixes depth, total and final exponent. The most populated extension sum happens to fall inside the band in every run. Deduplicate within each input before comparing. For n = 10 at projection depth 10 the median ratio of cross collisions to a uniform independent baseline is 0.9994. The minimum gain over the best single input at the same n and s is 5.94. At depth 31 all twelve samples miss the coverage target despite zero collisions.
- [Stress test](stress.csv) uses D = 29 and 243 consecutive inputs of the same form with n = 8. It retains path multiplicities. At projection depth 8 the median cross ratio is 0.994 and the maximum is 1.616. At depth 14, two ordered collisions can give a ratio above 34 because the baseline is tiny.
- [Valuation check](parity.log) uses the smaller extensions n = 4 and 6 at the least depth d with $3^{n+d}\ge4^s$. The distance test leaves 2,452 out of 6,334 unordered pairs and the valuation test leaves 334. No actual intersections occur in this sparse sample. A separate crowded test at d = 8 checks 63,089 unordered collisions including n = 8.

The baseline for ordered cross collisions is $(N^2-\sum_z m_z^2)/q$ using the corresponding set or path counts. Projection depths in the CSV files differ from the depth used to generate the first-stage inputs. These are diagnostics, not a sweep of all input classes.
