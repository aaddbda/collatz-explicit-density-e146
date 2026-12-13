/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
-- Modified one-sided proof from Transfer/Concentration with a sharper local mgf.
import Packing
import CollatzPosDens.Transfer.Concentration
open CollatzPosDens Real
open scoped ENNReal
namespace R94

theorem mgf (x : ℝ) (hx : |x| ≤ 1/100) :
    concentrationMgf x ≤ ENNReal.ofReal (exp (1.05 * x^2)) := by
  have a := abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by linarith)
  have b : |exp x - 1| ≤ 1.01*|x| := by
    have q := abs_sub_abs_le_abs_sub (exp x - 1) x
    nlinarith [sq_abs x, mul_le_mul_of_nonneg_left hx (abs_nonneg x)]
  have c : (exp x - 1)^2 ≤ 1.0201*x^2 := by
    have j := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs, mul_pow, sq_abs] at j
    linarith
  have he : exp x < 2 := by linarith [le_abs_self (exp x - 1)]
  rw [concentrationMgf_eq_ofReal he, (fcMgf_hasSum he).tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (add_one_le_exp (1.05*x^2))
  rw [exp_neg, ← one_div, div_div, div_le_iff₀ (mul_pos (exp_pos _) (sub_pos.mpr he))]
  rw [show exp x * (2 - exp x) = 1 - (exp x - 1)^2 by ring]
  have small : x^2 ≤ 0.0001 := by nlinarith [sq_abs x, abs_nonneg x]
  have tiny : (exp x - 1)^2 ≤ 0.001 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left tiny (sq_nonneg x)]

theorem signTail (t : ℕ) (v s θ : ℝ) (hs : |s| = 1) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / 100) :
    geomMass {w : Word | w.length = t ∧ v ≤ s * ((w.valSum : ℝ) - 2 * t)} ≤
      ENNReal.ofReal (exp (1.05 * t * θ ^ 2 - θ * v)) := by
  set L := {w : Word | w.length = t}
  set S := {w : Word | w.length = t ∧ v ≤ s * ((w.valSum : ℝ) - 2 * t)}
  let g : Word → ℝ≥0∞ := fun w =>
    w.massWeight * ENNReal.ofReal (exp ((s * θ) * (w.valSum - 2 * t : ℝ))) *
      ENNReal.ofReal (exp (-(θ * v)))
  have hle : ∀ w : S, (w : Word).massWeight ≤ g w := by
    intro w
    have h1 : 1 ≤ ENNReal.ofReal (exp ((s * θ) * ((w : Word).valSum - 2 * t : ℝ))) *
        ENNReal.ofReal (exp (-(θ * v))) := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [one_le_exp_iff]
      nlinarith [w.2.2]
    exact (le_mul_of_one_le_right' h1).trans_eq (mul_assoc _ _ _).symm
  calc geomMass S = ∑' w : S, (w : Word).massWeight := geomMass_def S
    _ ≤ ∑' w : S, g w := ENNReal.tsum_le_tsum hle
    _ ≤ ∑' w : L, g w := ENNReal.tsum_mono_subtype g fun _ hw => hw.1
    _ = concentrationMgf (s * θ) ^ t * ENNReal.ofReal (exp (-(θ * v))) := by
      rw [ENNReal.tsum_mul_right, tsum_massWeight_mul_exp_valSum]
    _ ≤ ENNReal.ofReal (exp (1.05 * (s * θ) ^ 2)) ^ t * ENNReal.ofReal (exp (-(θ * v))) := by
      gcongr
      exact mgf _ (by rwa [abs_mul, hs, abs_of_nonneg hθ0, one_mul])
    _ = ENNReal.ofReal (exp (1.05 * t * θ ^ 2 - θ * v)) := by
      rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        ← exp_nat_mul, ← exp_add]
      congr 2
      rw [mul_pow, ← sq_abs s, hs, one_pow]
      ring

theorem expSmall : 2 * exp (-94) ≤ 1/2^133 := by
  rw [exp_neg, ← one_div, ← mul_div_assoc, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 94
  rw [← exp_nat_mul] at a
  norm_num at a
  linarith

theorem clockTail {h : ℕ} (hh : 2^55 ≤ h) :
    geomMass {w : Word | w.length = t h ∧ 20*sqrt (t h) ≤ |(w.valSum:ℝ) - 2*t h|} ≤
      ENNReal.ofReal (1/2^133) := by
  have ht : 810000 ≤ t h := by unfold t; omega
  generalize t h = n at *
  have hn : (810000:ℝ) ≤ n := by exact_mod_cast ht
  have hs : 900 ≤ sqrt n := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hp : 0 < sqrt n := by linarith
  let θ := 9 / sqrt n
  let r := 20 * sqrt n
  have hθ : θ ≤ 1/100 := by unfold θ; rw [div_le_iff₀ hp]; linarith
  have aux (s : ℝ) (he : |s| = 1) :
      geomMass {w : Word | w.length = n ∧ r ≤ s * ((w.valSum:ℝ) - 2*n)} ≤
        ENNReal.ofReal (exp (-94)) := by
    apply (signTail n r s θ he (by unfold θ; positivity) hθ).trans
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    unfold θ r
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hn0 : (0:ℝ) < n := by linarith
    field_simp
    nlinarith
  have hsub : {w : Word | w.length = n ∧ r ≤ |(w.valSum:ℝ) - 2*n|} ⊆
      {w : Word | w.length = n ∧ r ≤ 1 * ((w.valSum:ℝ) - 2*n)} ∪
      {w : Word | w.length = n ∧ r ≤ -1 * ((w.valSum:ℝ) - 2*n)} := by
    rintro w ⟨hl, hw⟩
    rcases le_abs'.mp hw with a | a
    · exact Or.inr ⟨hl, by linarith⟩
    · exact Or.inl ⟨hl, by linarith⟩
  apply (geomMass_mono hsub).trans
  apply (geomMass_union_le _ _).trans
  apply (add_le_add (aux 1 (by simp)) (aux (-1) (by simp))).trans
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← two_mul]
  exact ENNReal.ofReal_le_ofReal expSmall
#print axioms clockTail

open Finset
theorem covers {h : ℕ} (hh : 2^55 ≤ h) (w : Word) (hl : w.length = t h)
    (ho : (off w:ℝ) ≤ R) (hw : |(w.valSum:ℝ)-2*t h| ≤ 20*sqrt (t h)) :
    ∃! i : Ix h, w ∈ heads h i := by
  have ht : 10000 ≤ t h := by unfold t; omega
  have hu : 20*u h ≤ 2*t h := by
    unfold u
    nlinarith [Nat.sqrt_le (t h)]
  have hb : sqrt (t h) ≤ (u h:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (show t h ≤ u h ^ 2 by simpa [u, sq] using (Nat.lt_succ_sqrt (t h)).le)
  obtain ⟨a,b⟩ := abs_le.mp hw
  have lo : 2*t h ≤ w.valSum + 20*u h := by exact_mod_cast
    (show (2:ℝ)*t h ≤ w.valSum + 20*(u h:ℝ) by linarith)
  have hi : w.valSum ≤ 2*t h + 20*u h := by exact_mod_cast
    (show (w.valSum:ℝ) ≤ 2*t h + 20*(u h:ℝ) by linarith)
  let i : Ix h := ⟨w.valSum - (2*t h - 20*u h), by omega⟩
  have ei : w.valSum = clock h i := by unfold clock i; simp; omega
  refine ⟨i, (finiteGood h i).mem_toFinset.mpr ⟨hl,ei,ho,hw⟩, ?_⟩
  intro j hj
  exact Fin.ext (Nat.add_left_cancel (((finiteGood h j).mem_toFinset.mp hj).2.1.symm.trans ei))

theorem coarseAt {n : ℕ} (hn : 2^55 ≤ n) (he : n ≤ 2^55) (x : ResidueGroup n) : Q n x ≤ 6767925125 := by
  have single (i : Ix n) : piece (t n - 1) (clock n i) (F n i) x ≤ 1001/1000 := by
    let L := tailLaw n (t n - 1) (clock n i)
    have p : ∑ y : ResidueGroup n, (L (x-y)).toReal = 1 := by
      rw [show (∑ y : ResidueGroup n, (L (x-y)).toReal) = ∑ y, (L y).toReal from
        Equiv.sum_comp (Equiv.subLeft x) (fun y => (L y).toReal),
        ← ENNReal.toReal_sum (fun y _ => tailLaw_ne_top _ _ _ y), sum_tailLaw_eq_one,
        ENNReal.toReal_one]
    unfold piece
    calc
      _ ≤ ∑ y, 1001/1000 * (L (x-y)).toReal :=
        sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right (cap (h := n) hn i y).2
          ENNReal.toReal_nonneg)
      _ = _ := by rw [← mul_sum, p, mul_one]
  apply (sum_le_sum (s := univ) (fun i _ => single i)).trans
  have hnum : 40*u n+1 ≤ 6761163961 := by
    have r : (t n).sqrt < 169029099 := Nat.sqrt_lt.mpr (by unfold t; omega)
    unfold u
    omega
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  linarith [show ((40*u n+1:ℕ):ℝ) ≤ 6761163961 by exact_mod_cast hnum]
#print axioms covers
#print axioms coarseAt

noncomputable def energy {h : ℕ} (hh : 2^55 ≤ h) := 9*R93.avg (fun x => Z hh x ^ 2)
theorem bandEstimate {h : ℕ} (hh : 2^55 ≤ h) :
    energy hh ^ 10 * (157*(h:ℝ))^34 ≤ 324^10*(h:ℝ)^5*(535450934240100000:ℝ)^34 := by
  apply R93.bandOfBlock (block hh)
  unfold R93.avg
  positivity
#print axioms bandEstimate
