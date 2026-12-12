import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- R72 local finite inequality. The input functions are normalized densities.
   This file does not assume or prove the Collatz estimates supplying them. -/
namespace R72

open Finset

theorem bridge {α : Type*} (s : Finset α) (w p g : α → ℝ) (C : ℝ)
    (hc : 0 ≤ C) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ C)
    (hp : ∀ i ∈ s, 0 < w i → 1 / 2 ≤ p i)
    (gap : 2 * C * (∑ i ∈ s, (g i - p i)^2) < ∑ i ∈ s, w i * p i) :
    ∃ i ∈ s, 0 < w i ∧ 0 < g i := by
  by_contra h
  apply (not_le_of_gt gap)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  obtain ⟨hn,hu⟩ := hw i hi
  rcases hn.eq_or_lt with hz|hz
  · rw [← hz, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg _)
  have hg : g i ≤ 0 := le_of_not_gt fun hg => h ⟨i,hi,hz,hg⟩
  have hl := hp i hi hz
  have pn : 0 ≤ p i := by linarith
  calc
    w i * p i ≤ C * p i := mul_le_mul_of_nonneg_right hu pn
    _ ≤ C * (2 * (g i - p i)^2) := by
      apply mul_le_mul_of_nonneg_left _ hc
      nlinarith [sq_nonneg (g i), mul_nonpos_of_nonpos_of_nonneg hg pn]
    _ = _ := by ring

#print axioms bridge
end R72
