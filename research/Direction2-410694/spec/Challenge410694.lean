import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Challenge specification for `P = 410694` (`CollatzLocal.localized_positive_density_410694`)

`collatz`, `ReachWithin`, and `collatzAccel` are copied verbatim from `upstream/Challenge.lean`
and `upstream/CollatzPosDens/Definitions.lean` so that both Challenge and Solution elaborate
the exact same constants and theorem types.
-/

open Finset

/-- The Collatz map: `n ↦ n / 2` for even `n`, and `n ↦ 3n + 1` for odd `n`. -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The orbit of `f` starting from `n` reaches target within `steps` steps. -/
@[reducible]
def ReachWithin {α : Type*} (f : α → α) (target n : α) (steps : ℕ) : Prop :=
  ∃ r ≤ steps, f^[r] n = target

/-- Accelerated Collatz map, aka Syracuse map. Sends odd `n` to `3n + 1` divided by the highest
power of 2 that divides `3n + 1`. -/
def collatzAccel (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

namespace CollatzLocal

/-- Odd starts strictly between `N / 3` and `N` reaching `1` within both time bounds. -/
theorem localized_positive_density_410694 (N : ℕ) :
    ⌊(1 / 2 ^ (410694 : ℕ) : ℚ) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      ReachWithin collatz 1 n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.47606 : ℝ) * Real.log n⌋₊} :=
  sorry

end CollatzLocal

namespace CollatzLocal.Narrow.FinishGain410694

theorem denominator_410694 :
    10 ^ (123632 - 1) < (2 : ℕ) ^ 410694 ∧ (2 : ℕ) ^ 410694 < 10 ^ 123632 := by
  sorry

end CollatzLocal.Narrow.FinishGain410694
