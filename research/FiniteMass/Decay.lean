/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
-- Modified for R94: use R80 at the primitive conductor and retain the exact gap.
import Weighted
import Block93
import CollatzPosDens.Mixing.MxTailDecay
import CollatzPosDens.Mixing.MxDftFiber
import CollatzPosDens.Mixing.MxDftConvolution
import CollatzPosDens.Transfer.S02DFHead
import CollatzPosDens.Characters.FxCharacterSum
open CollatzPosDens Finset ZMod
open scoped FourierTransform
noncomputable section
namespace R94
theorem primitive (ι : FIndex) {n : ℕ} (hn : 1 ≤ n) {ξ : ResidueGroup n} (hξ : IsResidueUnit ξ) :
    ‖refLawDft n ξ‖ ≤ ((DF ι : ℝ) / n) ^ (Aexp ι : ℝ) := by
  rw [refLawDft_eq_tsum_off]
  simpa only [R80.weighted, mul_one] using (R80.weighted_decay (fun _ => 1) (fun _ => by simp) ι hn hξ)
theorem viaR80 (ι : FIndex) {T a : ℕ} (haT : a ≤ T) (ω : ResidueGroup T)
    (hω : ¬ 3 ^ a ∣ ω.val) :
    ‖refLawDft T ω‖ ≤ ((DF ι : ℝ) / ((T + 1 - a : ℕ) : ℝ)) ^ (Aexp ι : ℝ) := by
  have hω0 : ω.val ≠ 0 := fun h => hω (h ▸ dvd_zero _)
  obtain ⟨j, hj1, hj2⟩ : ∃ j, 3 ^ j ∣ ω.val ∧ ¬ 3 ^ (j + 1) ∣ ω.val :=
    ⟨padicValNat 3 ω.val, pow_padicValNat_dvd, pow_succ_padicValNat_not_dvd hω0⟩
  have hja : j < a := not_le.1 fun h => hω ((pow_dvd_pow 3 h).trans hj1)
  obtain ⟨η₀, hη₀⟩ := hj1
  have h3η : ¬ 3 ∣ η₀ := by
    rintro ⟨t, rfl⟩
    exact hj2 ⟨t, by rw [hη₀, pow_succ]; ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, T = r + j := ⟨T - j, by omega⟩
  have hωη : ω = 3 ^ j * (η₀ : ResidueGroup (r + j)) := by
    rw [← ZMod.natCast_zmod_val ω, hη₀]
    push_cast
    rfl
  have hunit : IsResidueUnit (η₀ : ResidueGroup r) := by
    rw [IsResidueUnit, ZMod.val_natCast]
    exact fun h => h3η ((Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))).1 h)
  rw [hωη, refLawDft_three_pow_mul, residueReduction_natCast]
  refine (primitive ι (by omega) hunit).trans ?_
  have hpos : (0 : ℝ) < ((r + j + 1 - a : ℕ) : ℝ) := mod_cast (show 0 < r + j + 1 - a by omega)
  have hDF : (0 : ℝ) ≤ (DF ι : ℝ) := by exact_mod_cast (DF_pos ι).le
  exact Real.rpow_le_rpow (div_nonneg hDF (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_left hDF hpos (mod_cast (show r + j + 1 - a ≤ r by omega)))
    (by exact_mod_cast (Aexp_pos ι).le)

/-- In `G_n`, if the reduction of `ξ` modulo `3^{n-m}` vanishes then `3^m ξ = 0`. -/
private theorem mxTailDecay_three_pow_mul_eq_zero {n m : ℕ} (hmn : m ≤ n) (ξ : ResidueGroup n)
    (hξ : residueReduction (Nat.sub_le n m) ξ = 0) : (3 : ResidueGroup n) ^ m * ξ = 0 := by
  obtain ⟨t, ht⟩ := (residueReduction_eq_zero_iff _ ξ).1 hξ
  rw [← ZMod.natCast_zmod_val ξ, ht]
  have h : (3 : ResidueGroup n) ^ m * ((3 ^ (n - m) * t : ℕ) : ResidueGroup n) =
      ((3 ^ n : ℕ) : ResidueGroup n) * t := by
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  rw [h, ZMod.natCast_self, zero_mul]

theorem tailBound (ι : FIndex) {n k l m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) (hkm : k < m)
    {ξ : ResidueGroup n}
    (hξ : (3 : ResidueGroup n) ^ m * ξ ≠ 0) :
    ‖fxDft n (fun x => ((tailLaw n k l x).toReal : ℂ)) ξ‖ ≤
      ((DF ι : ℝ) / ((m-k:ℕ):ℝ)) ^ (Aexp ι : ℝ) := by
  obtain ⟨T, rfl⟩ : ∃ T, n = T + (k + 1) := ⟨n - (k + 1), by omega⟩
  rw [fxDft_tailLaw_eq_refLawDft]
  have ha : T + (k + 1) - m ≤ T := by omega
  have hnd : ¬ 3 ^ (T + (k + 1) - m) ∣
      (residueReduction (Nat.le_add_right T (k + 1)) (2⁻¹ ^ l * ξ)).val := by
    intro hd
    apply hξ
    apply mxTailDecay_three_pow_mul_eq_zero hmn
    have h0 : residueReduction ha
        (residueReduction (Nat.le_add_right T (k + 1)) (2⁻¹ ^ l * ξ)) = 0 :=
      (residueReduction_eq_zero_iff ha _).2 hd
    rw [residueReduction_residueReduction, map_mul] at h0
    have h2 := congrArg (residueReduction (Nat.sub_le (T + (k + 1)) m))
      (two_pow_mul_inv_two_pow (T + (k + 1)) l)
    rw [map_mul, map_one] at h2
    linear_combination (residueReduction (Nat.sub_le (T + (k + 1)) m) (2 ^ l)) * h0 -
      (residueReduction (Nat.sub_le (T + (k + 1)) m) ξ) * h2
  refine (viaR80 ι ha _ hnd).trans ?_
  rw [show T + 1 - (T + (k + 1) - m) = m - k by omega]

#print axioms tailBound

variable {n m k T : ℕ}
def mult (n m k l : ℕ) (ξ : ResidueGroup n) : ℂ :=
  (if (3:ResidueGroup n)^m * ξ ≠ 0 then 1 else 0) *
    fxDft n (fun x => ((tailLaw n k l x).toReal : ℂ)) ξ

def budget (m k : ℕ) : ℝ :=
  (((DF .b : ℝ) / ((m-k:ℕ):ℝ)) ^ (Aexp .b : ℝ))^2

theorem dec (hm : m ≤ n) (hk : k < m) (l : ℕ) (ξ : ResidueGroup n) :
    ‖mult n m k l ξ‖^2 ≤ budget m k := by
  unfold mult budget
  split
  · rename_i hx
    rw [one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (tailBound .b (by omega) hm hk hx) 2
  · simp [sq_nonneg]

theorem bound (hk : k < m) :
    budget m k ^ 5 * ((m-k:ℕ):ℝ)^17 = (535450934240100:ℝ)^17 := by
  have hp : (0:ℝ) < ((m-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  unfold budget
  rw [DF_b, ← pow_mul, ← Real.rpow_mul_natCast (by positivity),
      show (Aexp .b : ℝ) * ↑(2*5:ℕ) = ↑(17:ℕ) by norm_num [Aexp],
      Real.rpow_natCast, div_pow, div_mul_cancel₀ _ (by positivity)]
  norm_num

def piece (k l : ℕ) (f : ResidueGroup n → ℝ) (x : ResidueGroup n) : ℝ :=
  ∑ y, f y * (tailLaw n k l (x-y)).toReal

def density (k : ℕ) (l : Fin T → ℕ) (F : Fin T → ResidueGroup n → ℝ)
    (x : ResidueGroup n) := ∑ i, piece k (l i) (F i) x

def band (hm : m ≤ n) (c : ResidueGroup n → ℝ) (x : ResidueGroup n) :=
  c x - fiberAvg hm c x

theorem spec (hm : m ≤ n) (l : Fin T → ℕ) (F : Fin T → ResidueGroup n → ℝ)
    (ξ : ResidueGroup n) :
    𝓕 (fun x => (band hm (density k l F) x : ℂ)) ξ =
    ∑ i, 𝓕 (fun x => (F i x : ℂ)) ξ * mult n m k (l i) ξ := by
  have aux : fxDft n (fun x => (density k l F x : ℂ)) ξ =
      ∑ i, fxDft n (fun x => (piece k (l i) (F i) x : ℂ)) ξ := by
    simp only [fxDft_apply, density, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
  rw [← fxDft_eq_dft, fxDft_sub_fiberAvg hm (density k l F) (band hm (density k l F)) (fun _ => rfl), aux, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [fxDft_eq_mul_of_convolution n (fun x => (F i x : ℂ))
    (fun x => ((tailLaw n k (l i) x).toReal : ℂ)) _ (fun x => by simp [piece]),
    ← fxDft_eq_dft]
  unfold mult
  ring
#print axioms spec
#print axioms dec
#print axioms bound
