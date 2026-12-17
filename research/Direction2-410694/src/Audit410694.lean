import Solution410694

open Finset

#print axioms Direction2.Full.principal
#print axioms CollatzLocal.Narrow.FinishGain410694.denominator_410694
#print axioms CollatzLocal.Narrow.all_sizes_410694
#print axioms CollatzLocal.localized_positive_density_410694

example (N : ℕ) :
    ⌊(1 / ((2 : ℚ) ^ (410694 : ℕ))) * N⌋₊ ≤
    #{n ∈ range N | N < 3 * n ∧ Odd n ∧
      (∃ t ≤ ⌊(10.42818 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[t] n = 1) ∧
      ∃ j ≤ ⌊(3.47606 : ℝ) * Real.log n⌋₊,
        (fun x : ℕ => (3 * x + 1) / 2 ^ padicValNat 2 (3 * x + 1))^[j] n = 1} :=
  CollatzLocal.localized_positive_density_410694 N
