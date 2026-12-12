import LogBridge
import CollatzPosDens.Main.EndpointNotThreeDvd

open Classical Finset CollatzPosDens
namespace R74

theorem h2 : ∀ b : ℕ, 0 < b → ¬ 3 ∣ b → ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
    (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => ∃ t : ℕ, collatz^[t] n = b), (1 : ℚ) / n := by
  intro b hb ht
  let c := collatzDensityDep b
  have hc : 0 < c := by
    unfold c collatzDensityDep
    exact one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hb) _)
      (pow_pos (by norm_num) _))
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / c)
  have hd : 0 < D := by exact_mod_cast (lt_trans (one_div_pos.mpr hc) hD)
  apply bridge _ b D D hb ⟨0, rfl⟩ hd
  intro X
  have hcount : ⌊c * X⌋₊ ≤ #((Ico 1 X).filter (fun n => ∃ t : ℕ, collatz^[t] n = b)) := by
    refine le_trans (positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd ht X)
      (card_le_card ?_)
    intro n hn
    obtain ⟨hx,ho,⟨r,_,hr⟩,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by obtain ⟨j,hj⟩ := ho; omega,mem_range.mp hx⟩,r,hr⟩
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left D hcount) D)
  have p := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hD).le (Nat.cast_nonneg (α := ℝ) X)
  have q := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (c * X)).le (Nat.cast_nonneg (α := ℝ) D)
  exact_mod_cast (show (X : ℝ) ≤ D * (⌊c * X⌋₊ : ℝ) + D by linarith)

-- Mirror of the step in FormalConjectures/Wikipedia/CollatzConjecture.lean.
def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

theorem step_eq : collatzStep = collatz := by
  funext n
  simp only [collatzStep, collatz, Nat.even_iff]

def H2 : Prop :=
  ∀ b : ℕ, 0 < b → ¬ 3 ∣ b → ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
    (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => ∃ t : ℕ, collatzStep^[t] n = b), (1 : ℚ) / n

theorem local_R6_H2 : H2 := by
  unfold H2
  rw [step_eq]
  exact h2
set_option pp.fullNames true in
#print axioms local_R6_H2
end R74
