/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
-- Reuse two local reductions from MxShSliceConvolution for ordinary word splits.
import Clock94
import CollatzPosDens.Mixing.MxDyadicKernel
import CollatzPosDens.Characters.FxOffsetLaw
open CollatzPosDens Finset
open scoped ENNReal
namespace R94
/-- If `k + 1 + T = n`, then for every dyadic rational `q`,
`[3^{k+1} 2^{-l} q]_n = [3^{k+1} 2^{-l}]_n · ([q]_T)~`. -/
private theorem dyadicRed_mul_eq_tailLawCoeff_mul {n k l T : ℕ} (hT : k + 1 + T = n)
    (q : dyadicRationals) :
    dyadicRed n (⟨((3 ^ (k + 1) : ℤ) : ℚ) / 2 ^ l, intCast_div_two_pow_mem _ l⟩ * q) =
      tailLawCoeff n k l * ((dyadicRed T q).val : ResidueGroup n) := by
  set z := dyadicRed T q
  have hz : dyadicRed T (q - (z.val : dyadicRationals)) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q', hq'⟩ := exists_eq_three_pow_mul_of_dyadicRed_eq_zero hz
  have hq : q = z.val + 3 ^ T * q' := by
    rw [← hq']
    ring
  have h3 : (3 : ResidueGroup n) ^ (k + 1) * 3 ^ T = 0 := by
    rw [← pow_add, hT]
    exact three_pow_self_residueGroup n
  rw [map_mul, ← tailLawCoeff, hq, map_add, map_natCast, map_mul, map_pow, map_ofNat, mul_add,
    tailLawCoeff_eq]
  have : (3 : ResidueGroup n) ^ (k + 1) * 2⁻¹ ^ l * (3 ^ T * dyadicRed n q') = 0 := by
    rw [show (3 : ResidueGroup n) ^ (k + 1) * 2⁻¹ ^ l * (3 ^ T * dyadicRed n q') =
      3 ^ (k + 1) * 3 ^ T * dyadicRed n q' * 2⁻¹ ^ l by ring, h3, zero_mul, zero_mul]
  rw [this, add_zero]

/-- The tails of length `n - k - 1`, translated by `y`, carry the tail law:
`∑_{v} 2^{-A(v)} [y + [3^{k+1} 2^{-l}]_n z̃(v) = x] = Tl_{n,k,l}(x - y)`. -/
private theorem tsum_tail_eq_tailLaw (n k l : ℕ) (x y : ResidueGroup n) :
    ∑' v : {v : Word // v.length = n - k - 1},
      (if y + tailLawCoeff n k l *
          ((dyadicRed (n - k - 1) ⟨off v.1, off_mem_dyadicRationals v.1⟩).val : ResidueGroup n) = x
        then (2⁻¹ : ℝ≥0∞) ^ v.1.valSum else 0) = tailLaw n k l (x - y) := by
  rw [tailLaw_eq_sum_ite]
  simp_rw [refLaw_eq_tsum_off]
  have hmove : ∀ z : ResidueGroup (n - k - 1),
      (if tailLawCoeff n k l * (z.val : ResidueGroup n) = x - y then
        ∑' v : {v : Word | v.length = n - k - 1},
          (if dyadicRed (n - k - 1) ⟨off v.1, off_mem_dyadicRationals v.1⟩ = z then
            ((2 : ℝ≥0∞) ^ v.1.valSum)⁻¹ else 0) else 0) =
      ∑' v : {v : Word // v.length = n - k - 1},
        (if dyadicRed (n - k - 1) ⟨off v.1, off_mem_dyadicRationals v.1⟩ = z then
          (if tailLawCoeff n k l * (z.val : ResidueGroup n) = x - y then
            (2⁻¹ : ℝ≥0∞) ^ v.1.valSum else 0) else 0) := by
    intro z
    split_ifs
    · simp only [ENNReal.inv_pow]
      rfl
    · simp
  rw [Finset.sum_congr rfl fun z _ => hmove z,
    ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun v => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, eq_sub_iff_add_eq']

noncomputable def full (h : ℕ) (a : Word) (x : ResidueGroup h) : ℝ≥0∞ :=
  ∑' b : {b : Word // b.length = h - (t h - 1) - 1},
    if red h (a ++ b.val) = x then (2⁻¹ : ℝ≥0∞) ^ Word.valSum (a ++ b.val) else 0

theorem full_eq {h : ℕ} (hh : 2^55 ≤ h) (i : Ix h) (x : ResidueGroup h)
    (a : Word) (ha : a ∈ heads h i) :
    full h a x = (2⁻¹ : ℝ≥0∞)^a.valSum * tailLaw h (t h - 1) (clock h i) (x - red h a) := by
  obtain ⟨hl,he,_,_⟩ := (finiteGood h i).mem_toFinset.mp ha
  have ht : 1 ≤ t h ∧ t h ≤ h := by unfold t; omega
  rw [full, ← tsum_tail_eq_tailLaw, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  have eo : (⟨off (a ++ b.val), off_mem_dyadicRationals _⟩ : dyadicRationals) =
      ⟨off a, off_mem_dyadicRationals _⟩ +
      ⟨((3 ^ (t h - 1 + 1) : ℤ) : ℚ) / 2 ^ clock h i, intCast_div_two_pow_mem _ _⟩ *
      ⟨off b.val, off_mem_dyadicRationals _⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, off_append, Word.weight, hl, he,
      Nat.sub_add_cancel ht.1]
    push_cast
    rfl
  unfold red
  rw [eo, map_add, dyadicRed_mul_eq_tailLawCoeff_mul (T := h - (t h - 1) - 1) (by omega),
    Word.valSum_append, pow_add]
  split <;> simp_all only [mul_zero]

theorem wordLaw {h : ℕ} (hh : 2^55 ≤ h) (x : ResidueGroup h) :
    Q h x = (3:ℝ)^h * ∑ i : Ix h, ∑ a ∈ heads h i, (full h a x).toReal := by
  unfold Q density
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_fiberwise (heads h i) (red h) (fun a => (full h a x).toReal), mul_sum]
  unfold piece F
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha,hy⟩ := mem_filter.mp ha
  rw [full_eq hh i x a ha, hy, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
#print axioms wordLaw
