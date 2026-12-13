import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
namespace R91

theorem lags (F : ℕ → ℕ → ℝ) (sym : ∀ i j, F i j = F j i) (diag : ∀ i, F i i = 0)
    (L : ℕ) :
    ∑ i ∈ range L, ∑ j ∈ range L, F i j =
      2 * ∑ m ∈ range L, ∑ i ∈ range (L-m), F i (i+m) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have e : (∑ m ∈ range (L+1), ∑ i ∈ range (L+1-m), F i (i+m)) =
        (∑ m ∈ range L, ∑ i ∈ range (L-m), F i (i+m)) + ∑ i ∈ range L, F i L := by
      have r : ∑ m ∈ range (L+1), F (L-m) L = ∑ i ∈ range L, F i L := by
        simpa [sum_range_succ, diag] using sum_range_reflect (fun i => F i L) (L+1)
      rw [← r, ← show (∑ m ∈ range (L+1), ∑ i ∈ range (L-m), F i (i+m)) =
          ∑ m ∈ range L, ∑ i ∈ range (L-m), F i (i+m) by rw [sum_range_succ]; simp,
          ← sum_add_distrib]
      apply sum_congr rfl
      intro m hm
      have h := mem_range.mp hm
      rw [show L+1-m = L-m+1 by omega, sum_range_succ, Nat.sub_add_cancel (by omega : m ≤ L)]
    rw [e, sum_range_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib, ih, diag, show (∑ j ∈ range L, F L j) = ∑ i ∈ range L, F i L from
      sum_congr rfl (fun j _ => sym L j)]
    ring
end R91
