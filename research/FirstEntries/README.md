# Explicit two-clock estimates for prescribed Collatz first entries

**R130 · Research prerelease · 19 December 2026 · RC4**

[PDF](Paper.pdf) · [LaTeX](Paper.tex) · [Markdown](Paper.md) · [Three formal statements](sources/R130/Audit130.lean) · [Verification and reproduction](VERIFY.md) · [中文导读](ZH.md)

> **Same-host Windows Lean (`leanchecker`) + statement/axiom audit + 16-thread Nanoda, plus Linux Nanoda, all accepted the same R130 export.** The Windows receipt (`15h 13m 56s`, peak `5.922 GiB`) includes full [statement and axiom audit](evidence/leanchecker/statement_audit.log) (all three target theorem type DAGs matched identically; only `[propext, Quot.sound, Classical.choice]`) and [official `leanchecker` replay](evidence/leanchecker/). A separate 16-thread Windows Nanoda run (`5h 03m 51s`, `EXIT=0`) is archived in [evidence/nanoda-windows/](evidence/nanoda-windows/), alongside the earlier [Linux Nanoda replay](evidence/nanoda/). A clean third-party source rebuild and Linux `bwrap` Comparator end-to-end exit remain open.

[RC4 exports and replay commands](EXPORTS.md) · RC2 (bd9b527) provides the source reference. RC3 (f8ff5ff) kept those proof inputs unchanged.

## What the bounds count

Put $Q=2^{764137}$ and $H=2^{425280}$. In each row, count odd starts $n$ in the open interval $(N/3,N)$. All targets are positive and coprime to three. The ordinary map halves even inputs and sends odd inputs to $3n+1$. The accelerated map takes the odd part of $3n+1$ on odd inputs.

|Event|Hypotheses|Lower bound|
|---|---|---|
|[First accelerated entry at b](sources/R130/Entry130.lean) and ordinary visit to b for the same starts|Odd $b\le B$, $N\ge QB$|$N/(HB)$|
|[First ordinary entry at b](sources/R130/Entry130.lean), including even targets|$b\le B<2b$, $N\ge22Qb$|$N/(22Hb)$|
|[Visits to u and its odd part](sources/R130/Hit130.lean), without a first-entry requirement|$N\ge Qu$|$N/(Hu)$|

In the first row the accelerated deadline is $3.47606\ln(n/B)$ and the ordinary deadline is $10.42818\ln(n/b)$. The second row uses the ordinary deadline. In the third row both logarithms use $n/u$.

## What changed

For the first two events, the [pinned Banthia development](https://github.com/anotb/collatz-density-local/tree/11411b546e6fe269463730e0ff381ae435297b89) has onset and denominator exponents 4,269,617,743 and 3,746,232,315. The R130 estimates keep the event hypotheses and time coefficients. The special all-sizes bound for reaching 1 is a separate result. This work does not resolve the Collatz conjecture.

The [affine error bound](sources/R130/Affine130.lean) controls both collisions modulo a given integer and the number of low stops at each depth. The [weighted sum](sources/R130/Sparse130.lean) bounds the mass lost there. A [label modulo 1558](sources/R130/Tree130.lean) recovers an exact common clock. The [routing certificate](sources/R127/Sweep127.lean) is unchanged from R127.

## Reading copy and host check

The six-page [PDF](Paper.pdf) presents the same estimates as the Markdown manuscript, with a separate proof strategy section. Section numbering differs. Compile the standalone source with `tectonic Paper.tex`. The paper links to the frozen proof files by commit. See [verification instructions](VERIFY.md) for `bash rebuild.sh --preflight`. This checks the host without starting the long run.

## Attribution

The sources build on Rahil Banthia's Lean development and on Axiom Math's formalization credited there. The local overlay adapts the inverse tree, comparison, routing, counting and descent arguments. The pinned upstream checkout is unchanged. [Upstream notice](UPSTREAM-NOTICE) · [Upstream license](UPSTREAM-LICENSE) · [Axiom Math license](AXIOM-MATH-LICENSE) · [File hashes](SOURCE-SHA256)
