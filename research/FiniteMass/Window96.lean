/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
-- Modified one-sided proof from Transfer/Concentration with a sharper local mgf.
-- R96. Allow asymmetric tilt and varying quadratic costs for 410 letters.
import Pair96
open CollatzPosDens Real R95
open scoped ENNReal Classical
namespace R96

theorem tilted (x c : ℝ) (he : exp x < 2)
    (a : (exp x - 1)^2 ≤ c) (z : ℝ) (hz : 0 ≤ z)
    (hb : 1 ≤ (z*x^2 + 1)*(1-c)) :
    concentrationMgf x ≤ ENNReal.ofReal (exp (z * x^2)) := by
  rw [concentrationMgf_eq_ofReal he, (fcMgf_hasSum he).tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (add_one_le_exp _)
  rw [exp_neg, ← one_div, div_div, div_le_iff₀ (mul_pos (exp_pos _) (sub_pos.mpr he))]
  rw [show exp x * (2 - exp x) = 1 - (exp x - 1)^2 by ring]
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem signed (t : ℕ) (v s θ : ℝ) (hs : |s| = 1) (hθ0 : 0 ≤ θ)
    (z : ℝ) (mg : concentrationMgf (s*θ) ≤ ENNReal.ofReal (exp (z*(s*θ)^2))) :
    geomMass {w : Word | w.length = t ∧ v ≤ s * ((w.valSum : ℝ) - 2 * t)} ≤
      ENNReal.ofReal (exp (z * t * θ ^ 2 - θ * v)) := by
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
    _ ≤ ENNReal.ofReal (exp (z * (s * θ) ^ 2)) ^ t * ENNReal.ofReal (exp (-(θ * v))) := by
      gcongr
    _ = ENNReal.ofReal (exp (z * t * θ ^ 2 - θ * v)) := by
      rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
        ← exp_nat_mul, ← exp_add]
      congr 2
      rw [mul_pow, ← sq_abs s, hs, one_pow]
      ring

theorem longTail (n : ℕ) (ht : 810000 ≤ n) :
    geomMass {w : Word | w.length = n ∧ 20*sqrt n ≤ |(w.valSum:ℝ) - 2*n|} ≤
      ENNReal.ofReal (1/2^133) := by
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
    apply (R94.signTail n r s θ he (by unfold θ; positivity) hθ).trans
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
  exact ENNReal.ofReal_le_ofReal R94.expSmall
#print axioms longTail

lemma small11 : ENNReal.ofReal (exp (-11)) ≤ ENNReal.ofReal (1/50000) := by
  apply ENNReal.ofReal_le_ofReal
  rw [exp_neg,← one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  have j := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 11
  rw [← exp_nat_mul] at j
  norm_num at j
  linarith

def miss (a : Word) := a.valSum ∉ Finset.Ico 680 1001
theorem window : P 410 miss ≤ ENNReal.ofReal (2/50000) := by
  have neg : concentrationMgf (-1*0.16) ≤ ENNReal.ofReal (exp (1.04*(-1*0.16)^2)) := by
    have a := add_one_le_exp (-1*0.16)
    have b : exp (-1*0.16) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    apply tilted _ 0.0256 (by linarith) _ _ (by norm_num) (by norm_num)
    nlinarith
  have pos : concentrationMgf (1*0.12) ≤ ENNReal.ofReal (exp (1.30*(1*0.12)^2)) := by
    have a := abs_le.mp (abs_exp_sub_one_sub_id_le (show |(1:ℝ)*0.12| ≤ 1 by norm_num))
    apply tilted _ 0.0181 (by linarith) _ _ (by norm_num) (by norm_num)
    nlinarith
  have a := signed 410 141 (-1) 0.16 (by norm_num) (by norm_num) 1.04 neg
  have b := signed 410 181 1 0.12 (by norm_num) (by norm_num) 1.30 pos
  rw [toGeom]
  apply le_trans _ (show ENNReal.ofReal (1/50000) + ENNReal.ofReal (1/50000) ≤
      ENNReal.ofReal (2/50000) by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  apply le_trans _ (add_le_add (a.trans ((ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by norm_num))).trans small11))
    (b.trans ((ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by norm_num))).trans small11)))
  apply le_trans _ (geomMass_union_le _ _)
  apply geomMass_mono
  rintro w ⟨l,z⟩
  unfold miss at z
  rw [Finset.mem_Ico] at z
  by_cases t : w.valSum ≤ 679
  · exact Or.inl ⟨l,by push_cast; linarith [show (w.valSum:ℝ) ≤ 679 by exact_mod_cast t]⟩
  · exact Or.inr ⟨l,by push_cast; linarith [show (1001:ℝ) ≤ w.valSum by exact_mod_cast (show 1001 ≤ w.valSum by omega)]⟩
#print axioms window

open R93 Finset
lemma shift {n l : ℕ} (h : l ≤ n) (p : Event) :
    P n (fun w => p (w.drop l)) = P (n-l) p := by
  rw [R95.cut h]
  have a (u : R95.W l) (v : R95.W (n-l)) : (u.val ++ v.val).drop l = v.val := by
    simpa only [show u.val.length = l from u.property] using List.drop_left (l₁ := u.val) (l₂ := v.val)
  simp only [a,Word.massWeight, Word.valSum_append,pow_add,← mul_ite_zero]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right,R95.one,one_mul]
  rfl

lemma segment {l r n : ℕ} (len : 810000 ≤ r-l) (hr : r ≤ n) :
    P n (fun w => ¬ clock (nums w) l r) ≤ ENNReal.ofReal (1/2^133) := by
  let p := fun a : Word => ¬ ((a.valSum:ℤ)-2*↑(r-l:ℕ))^2 ≤ 400*↑(r-l:ℕ)
  have e : (fun w => ¬ clock (nums w) l r) = fun w : Word => p ((w.drop l).take (r-l)) := by
    funext w
    simp [p,clock,nums,Word.valSum,List.map_take,List.map_drop]
  rw [e,shift (show l ≤ n by omega) (fun w => p (w.take (r-l))),front (by omega),toGeom]
  apply le_trans _ (longTail _ len)
  apply geomMass_mono
  rintro w ⟨hl,h⟩
  refine ⟨hl,?_⟩
  have j : 400*↑(r-l:ℕ) < ((w.valSum:ℝ)-2*↑(r-l:ℕ))^2 :=
    by exact_mod_cast lt_of_not_ge h
  apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (abs_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq_abs]
  linarith

lemma unionP (n : ℕ) (p q : Event) : P n (fun a => p a ∨ q a) ≤ P n p + P n q := by
  rw [toGeom,toGeom,toGeom]
  refine le_trans (geomMass_mono ?_) (geomMass_union_le _ _)
  rintro w ⟨l,a|b⟩
  · exact Or.inl ⟨l,a⟩
  · exact Or.inr ⟨l,b⟩

lemma clocks96 : P (grid 0) (fun w => ¬ clocks (nums w)) ≤ ENNReal.ofReal (25/2^133) := by
  let q := fun i : Fin 24 => fun w : Word => ¬ clock (nums w) (grid (i.val+1)) (grid i.val)
  have each (i : Fin 24) : P (grid 0) (q i) ≤ ENNReal.ofReal (1/2^133) := by
    apply segment _ (gridMono (Nat.zero_le _))
    have u := (bounds i.isLt.le).1
    rw [show grid (i.val+1) = 9*grid i.val/10 by rfl]
    omega
  have any : P (grid 0) (fun w => ∃ i, q i w) ≤ ∑ i, P (grid 0) (q i) := by
    unfold P
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine ENNReal.tsum_le_tsum fun w => ?_
    split
    · rename_i h
      obtain ⟨i,e⟩ := h
      apply le_trans _ (single_le_sum (fun _ _ => bot_le) (mem_univ i))
      rw [ite_eq_left e]
    · exact bot_le
  have e : (fun w => ¬ clocks (nums w)) =
      fun w => (¬ clock (nums w) 0 (grid 24)) ∨ ∃ i, q i w := by
    funext w
    simp only [clocks,q,not_and_or,not_forall]
  rw [e]
  apply (unionP _ _ _).trans
  apply (add_le_add (segment (show 810000 ≤ grid 24-0 by decide) (gridMono (Nat.zero_le _)))
    (any.trans (sum_le_sum (fun i _ => each i)))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
#print axioms clocks96
