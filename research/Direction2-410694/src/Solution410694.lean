import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Level.Count.AllSizes410694

open Finset

namespace CollatzLocal

/-- Odd starts strictly between `N / 3` and `N` reaching `1` within both time bounds. -/
theorem localized_positive_density_410694 (N : ℕ) :
    ⌊(1 / 2 ^ (410694 : ℕ) : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  CollatzLocal.Narrow.all_sizes_410694 N

end CollatzLocal
