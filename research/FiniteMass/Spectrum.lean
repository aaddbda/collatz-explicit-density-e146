import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset ZMod AddChar
open scoped FourierTransform ComplexConjugate
noncomputable section
namespace R91
variable {N L : ℕ} [NeZero N]

theorem energy (f : ZMod N → ℂ) :
    ∑ k, ‖𝓕 f k‖^2 = (N : ℝ) * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← Complex.mul_conj]
  conv_lhs =>
    arg 2
    ext k
    rhs
    rw [dft_apply]
  simp only [map_sum, smul_eq_mul, map_mul, ← map_neg_eq_conj, neg_neg,
    mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  have e := congrFun (dft_dft f) (-j)
  rw [dft_apply, neg_neg, smul_eq_mul] at e
  simp only [mul_neg, neg_neg, mul_comm _ j] at e
  simp only [smul_eq_mul, mul_comm (stdAddChar _)] at e
  rw [e]

def shifts (c : Fin L → ZMod N) (f : ZMod N → ℂ) (x : ZMod N) :=
  ∑ j, f (x + c j)

def amp (c : Fin L → ZMod N) (k : ZMod N) :=
  ∑ j, stdAddChar (c j * k)

theorem diag (c : Fin L → ZMod N) (f : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (shifts c f) k = amp c k * 𝓕 f k := by
  simp only [dft_apply, shifts, amp, smul_eq_mul, mul_sum]
  rw [sum_comm, ← mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (c j))
  intro x
  change _ = _ * (_ * f (x + c j))
  simp only [← mul_assoc, ← map_add_eq_mul]
  change _ = stdAddChar (c j * k + -((x+c j)*k)) * _
  ring_nf

theorem gapIdentity (c : Fin L → ZMod N) (k : ZMod N) :
    (L:ℝ)^2 - ‖amp c k‖^2 =
    ∑ i, ∑ j, (1 - (stdAddChar ((c i - c j)*k)).re) := by
  have eq : ((‖amp c k‖^2:ℝ):ℂ) =
      ∑ i, ∑ j, stdAddChar ((c i - c j)*k) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [amp, map_sum, sum_mul, mul_sum, ← map_neg_eq_conj, ← map_add_eq_mul,
      sub_mul, ← sub_eq_add_neg]
    rw [sum_comm]
  have e := congrArg Complex.re eq
  simp only [Complex.ofReal_re, Complex.re_sum] at e
  simp [sum_sub_distrib, e, pow_two]


theorem contraction (c : Fin 9 → Fin L → ZMod N) (f : ZMod N → ℂ)
    (hf : ∑ x, f x = 0) (B : ℝ)
    (hgap : ∀ k : ZMod N, k ≠ 0 → ∑ r, ‖amp (c r) k‖^2 ≤ B) :
    ∑ r, ∑ x, ‖shifts (c r) f x‖^2 ≤ B * ∑ x, ‖f x‖^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast NeZero.pos N)
  rw [mul_sum, mul_left_comm (N:ℝ) B, ← energy]
  simp_rw [← energy, diag, norm_mul, mul_pow]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro k _
  rw [← sum_mul]
  by_cases hk : k = 0
  · simp [hk, dft_apply_zero, hf]
  exact mul_le_mul_of_nonneg_right (hgap k hk) (sq_nonneg _)

theorem centered (c : Fin L → ZMod N) (f : ZMod N → ℂ)
    (hf : ∑ x, f x = 0) : ∑ x, shifts c f x = 0 := by
  rw [← dft_apply_zero, diag, dft_apply_zero, hf, mul_zero]

def pull (c : Fin 9 → Fin L → ZMod N) (e : ZMod N ≃ ZMod N)
    (f : ZMod N → ℂ) (r : Fin 9) (x : ZMod N) :=
  shifts (c r) f (e x) / (L : ℂ)

theorem pullCentered (c : Fin 9 → Fin L → ZMod N) (e : ZMod N ≃ ZMod N)
    (f : ZMod N → ℂ) (hf : ∑ x, f x = 0) (r : Fin 9) :
    ∑ x, pull c e f r x = 0 := by
  simp only [pull, ← sum_div, Equiv.sum_comp e (shifts (c r) f), centered _ _ hf, zero_div]

theorem pullBound (c : Fin 9 → Fin L → ZMod N) (e : ZMod N ≃ ZMod N)
    (f : ZMod N → ℂ) (hf : ∑ x, f x = 0) (hL : 0 < L) (δ : ℝ)
    (hgap : ∀ k : ZMod N, k ≠ 0 →
      9*(L:ℝ)^2*δ ≤ ∑ r, ∑ i, ∑ j, (1 - (stdAddChar ((c r i - c r j)*k)).re)) :
    (∑ r, ∑ x, ‖pull c e f r x‖^2) / 9 ≤ (1-δ) * ∑ x, ‖f x‖^2 := by
  have b : ∀ k : ZMod N, k ≠ 0 → ∑ r, ‖amp (c r) k‖^2 ≤ 9*L^2*(1-δ) := by
    intro k hk
    have t := hgap k hk
    simp only [← gapIdentity] at t
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at t
    linarith
  have t := contraction c f hf _ b
  have eq (r : Fin 9) : ∑ x, ‖pull c e f r x‖^2 =
      (∑ x, ‖shifts (c r) f x‖^2) / (L:ℝ)^2 := by
    simp only [pull, norm_div, Complex.norm_natCast, div_pow, ← sum_div]
    rw [Equiv.sum_comp e (fun x => ‖shifts (c r) f x‖^2)]
  simp_rw [eq]
  rw [← sum_div, div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
  linarith
end R91
