# Proof outline and review map

The question is whether the finite route kernels defined in [Route](Route.lean) satisfy the quantitative bounds in [Statements](Statements.lean). The mathematical inputs below are proved inside the development. The finite model still has to be connected to integer paths for any application to a prescribed integer.

## From residues to a probability law

[Block99](Block99.lean) splits a uniform draw of width qN into a block and an offset. For q equal to 3 or 9 exactly one offset in each block passes the congruence. Multiplying by q compensates for the conditioning. [Rotate99](Rotate99.lean) checks compatibility of the base-4 logarithmic coordinate with residue reduction.

For each branch and start, [Route99.routePoint](Route99.lean) identifies the output probability at i with 9 times the probability of the corresponding code in the unconditioned law. The entry parameters work for all i at once. The 19 translations include 17 middle steps. The model consumes 22 extra ternary digits. The number of translations is a different count from the inverse edges in an integer interpretation.

## Why the restriction costs one factor of nine

[Digits99](Digits99.lean) and [Law99](Law99.lean) prove compatibility across adjacent moduli. [Parse99](Parse99.lean) separates the unit-frequency band from the frequencies lifted by multiplication by three. The zero-frequency contribution is one. Subtracting it gives the centered Parseval identity in [Finish99](Finish99.lean).

Let Q = 3^(k+2) and p be the unconditioned probability mass function. A permitted output has conditioned probability 9p on Q/9 points. Its density relative to uniform is Qp. The output codes are distinct, so the sum of squared deviations over the selected codes is bounded by the full sum. Dividing by Q/9 costs a single factor of nine. With [Finish98.allEnergy](Finish98.lean), the mean squared deviation is at most 9 × 6 × 10^(-8) = 5.4 × 10^(-7).

This discharges the earlier path estimate. [Cert97](Cert97.lean), [Final97](Final97.lean) and [Window96](Window96.lean) supply the finite certificates and projected bounds. The stronger projected bound is useful independently. The common-set proof only needs 0.466.

## Controlling the residual

[Final95.secondMoment](Final95.lean) bounds the second moment of the actual finite mass by 84000². [Transfer93](Transfer93.lean) controls the centered residual after projection and routing. [Certificate](Certificate.lean) bounds its variance multiplier by 2^(-50) after the prescribed number of steps. A failed branch must lose at least 0.466 − 0.086 = 0.380. The two exceptional proportions together are bounded by

    2 · 84000² / (2^50 · 0.380²) < 1/10000.

[Exceptions](Exceptions.lean) and [Joint93](Joint93.lean) extract paths and retain one common set. [Finish99.done99](Finish99.lean) closes the remaining hypotheses. The public statements simply expose this result against the original objects.

## Remaining question

A prescribed target could in principle generate only exceptional residues. A further argument must force an intersection with the good set, lift the finite witnesses to legal integer paths, account for exponent costs and time bounds, and prove the required counting statement. No claim about this step is part of the release.
