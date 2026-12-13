import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Real
namespace R91
theorem step (D : ℝ) (h : 2 ≤ D) :
    1 - 53/(40*D) ≤ (D/(D+2)) ^ (53/80:ℝ) := by
  have hd : 0 < D := by linarith
  rw [rpow_def_of_pos (by positivity), log_div hd.ne' (by positivity)]
  have a := log_le_sub_one_of_pos (show 0 < (D+2)/D by positivity)
  rw [log_div (by positivity) hd.ne'] at a
  apply le_trans _ (add_one_le_exp _)
  have e : (D+2)/D - 1 = 2/D := by field_simp; ring
  rw [e] at a
  rw [show 53/(40*D) = 53/80*(2/D) by field_simp; ring]
  linarith

theorem iterate (D : ℝ) (h : 2 ≤ D) (V : ℕ → ℝ) (hv : ∀ i, 0 ≤ V i)
    (n : ℕ) (hs : ∀ i < n, V (i+1) ≤ (1-53/(40*(D+2*i)))*V i) :
    V n ≤ (D/(D+2*n)) ^ (53/80:ℝ) * V 0 := by
  have hd : 0 < D := by linarith
  induction n with
  | zero => simp [div_self hd.ne']
  | succ n ih =>
    have hn : 2 ≤ D+2*(n:ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
    apply (hs n (by omega)).trans
    apply (mul_le_mul (step _ hn) (ih (fun i hi => hs i (by omega))) (hv n)
      (Real.rpow_nonneg (by positivity) _)).trans
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    push_cast
    have e : (D+2*n)/(D+2*n+2)*(D/(D+2*n)) = D/(D+2*((n:ℝ)+1)) := by
      field_simp
      ring
    rw [e]
end R91
