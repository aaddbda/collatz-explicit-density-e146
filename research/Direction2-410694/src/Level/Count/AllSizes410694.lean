import Level.Count.Main.FinishGain410694
import Level.Count.Power.PowerComplete
import Level.Count.Power.PowerOuterLower
import Level.Count.Estimate.TwinClaimSchedule
import Level.Count.Arc.ArcSweep
import Level.Count.Delay.Delayed

/-!
# Unconditional localized positive density at `2 ^ 410694`
-/

namespace CollatzLocal.Narrow
open Finset

theorem all_sizes_410694 (N : ℕ) :
    ⌊(1 / 2 ^ (410694 : ℕ) : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  FinishGain410694.assemble_410694 PowerLocal.lower TwinClaim.eight PowerPath.longFamily
    (@PowerGuard.outer39) Trace.arc_cover Delayed.rows N

end CollatzLocal.Narrow
