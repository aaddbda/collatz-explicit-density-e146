/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
-- Modified for R94 to separate prefix length j from modulus height n.
import Decay
import CollatzPosDens.Mixing.MxDegreeOffsetPacking
open CollatzPosDens Finset
noncomputable section
namespace R94
set_option exponentiation.threshold 2000
theorem pack (j n : ℕ) (y : ResidueGroup n) (A : ℕ) {R : ℝ}
    (hR : 0 ≤ R) :
    ({u : Word | u.length = j ∧ dyadicRed n ⟨off u, off_mem_dyadicRationals u⟩ = y ∧
        u.valSum = A ∧ (off u : ℝ) ≤ R}.ncard : ℝ) ≤ 2 ^ A * R * 3⁻¹ ^ n + 1 := by
  choose t ht using exists_intCast_eq_off_mul_two_pow_valSum
  set c : ℤ := ((y * 2 ^ A).val : ℤ)
  set T := {s : ℤ | (0 : ℝ) ≤ s ∧ (s : ℝ) ≤ 0 + 2 ^ A * R ∧ s ≡ c [ZMOD 3 ^ n]}
  have hmaps : ∀ u ∈ {u : Word | u.length = j ∧
      dyadicRed n ⟨off u, off_mem_dyadicRationals u⟩ = y ∧ u.valSum = A ∧ (off u : ℝ) ≤ R},
      t u ∈ T := by
    rintro u ⟨hlen, hy, hA, hoff⟩
    have htR : (t u : ℝ) = (off u : ℝ) * 2 ^ A := by
      rw [← hA]; exact_mod_cast (ht u).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [htR]; exact mul_nonneg (by exact_mod_cast off_nonneg u) (by positivity)
    · rw [htR, zero_add, mul_comm (2 ^ A : ℝ)]
      exact mul_le_mul_of_nonneg_right hoff (by positivity)
    · have hsub : (⟨(t u : ℚ), by simp⟩ : dyadicRationals) =
          ⟨off u, off_mem_dyadicRationals u⟩ * 2 ^ A := by
        apply Subtype.ext
        have h2 : ((2 : dyadicRationals) : ℚ) = 2 := rfl
        simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, h2, ← ht u, hA]
      have hred := dyadicRed_intCast n (t u)
      rw [hsub, map_mul, map_pow, map_ofNat, hy] at hred
      have hc : ((c : ℤ) : ResidueGroup n) = y * 2 ^ A := by
        simp only [c, Int.cast_natCast, ZMod.natCast_zmod_val]
      have := (ZMod.intCast_eq_intCast_iff (t u) c (3 ^ n)).1 (by rw [← hred, hc])
      simpa using this
  have hinj : Set.InjOn t {u : Word | u.length = j ∧
      dyadicRed n ⟨off u, off_mem_dyadicRationals u⟩ = y ∧ u.valSum = A ∧ (off u : ℝ) ≤ R} := by
    rintro u ⟨hlen, -, hA, -⟩ u' ⟨hlen', -, hA', -⟩ h
    refine off_injective_of_length_eq (hlen.trans hlen'.symm) ?_
    have e := ht u
    have e' := ht u'
    rw [h, hA, ← e', hA'] at e
    exact mul_right_cancel₀ (by positivity) e
  have hT : T.Finite := finite_setOf_modEq_of_mem_Icc _ _ _ _
  have hle := Set.ncard_le_ncard_of_injOn t hmaps hinj hT
  have hcount := ncard_setOf_modEq_pow_three_le n c (α := 0) (L := 2 ^ A * R) (by positivity)
  exact (Nat.cast_le.2 hle).trans hcount

def t (h : ℕ) := 793*h/1000
def v (h : ℕ) := max (2^55) (95*h/100)
def u (h : ℕ) := (t h).sqrt + 1
abbrev Ix (h : ℕ) := Fin (40*u h+1)
def clock (h : ℕ) (i : Ix h) := 2*t h - 20*u h + i.val
def R : ℝ := 1 + (2:ℝ)⁻¹ ^ 900
def red (h : ℕ) (w : Word) := dyadicRed h ⟨off w, off_mem_dyadicRationals w⟩
def good (h : ℕ) (i : Ix h) : Set Word :=
  {w | w.length = t h ∧ w.valSum = clock h i ∧ (off w : ℝ) ≤ R ∧
    |(w.valSum:ℝ)-2*t h| ≤ 20*Real.sqrt (t h)}
theorem finiteGood (h : ℕ) (i : Ix h) : (good h i).Finite :=
  (Word.finite_setOf_valSum_le _).subset fun _ hw => hw.2.1.le
def heads (h : ℕ) (i : Ix h) := (finiteGood h i).toFinset
def F (h : ℕ) (i : Ix h) (x : ResidueGroup h) : ℝ :=
  3^h * ∑ w ∈ heads h i with red h w = x, (2:ℝ)⁻¹ ^ w.valSum

theorem mass (h : ℕ) : ∑ i, ∑ x, F h i x ≤ (3:ℝ)^h := by
  classical
  have hd : (↑(univ : Finset (Ix h)) : Set (Ix h)).PairwiseDisjoint (heads h) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hi hj
    have eq := ((finiteGood h i).mem_toFinset.mp hi).2.1.symm.trans
      ((finiteGood h j).mem_toFinset.mp hj).2.1
    exact hij (Fin.ext (Nat.add_left_cancel eq))
  have sub : (↑(univ.biUnion (heads h)) : Set Word) ⊆ {w | w.length = t h} := by
    intro w hw
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
    exact ((finiteGood h i).mem_toFinset.mp hi).1
  have p := geomMass_mono sub
  rw [geomMass_setOf_length_eq] at p
  have q := ENNReal.toReal_mono ENNReal.one_ne_top p
  rw [toReal_geomMass_coe_finset, sum_biUnion hd, ENNReal.toReal_one] at q
  unfold F
  simp_rw [← mul_sum, sum_fiberwise_of_maps_to (fun w _ => mem_univ (red h w))]
  exact mul_le_of_le_one_right (by positivity) q

theorem size {h : ℕ} (hh : 2^55 ≤ h) (i : Ix h) :
    (3:ℝ)^h * 2⁻¹ ^ clock h i ≤ 1/4096 := by
  have hs : 200000 * (t h).sqrt ≤ h := by
    have a := Nat.sqrt_le (t h)
    have b : t h ≤ h := by unfold t; omega
    nlinarith [Nat.mul_le_mul_left h (show 200000^2 ≤ h by omega)]
  have he : 1585*h + 12000 ≤ 1000*clock h i := by
    unfold clock u
    unfold t at *
    omega
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply le_of_pow_le_pow_left₀ (show 1000 ≠ 0 by decide) (by positivity)
  rw [mul_pow, pow_right_comm, ← pow_mul (2:ℝ), mul_comm (clock h i)]
  calc
    _ ≤ ((2:ℝ)^1585)^h * (2^12)^1000 := by
      have h3 : (3:ℝ)^1000 ≤ 2^1585 := by norm_num
      rw [show (4096:ℝ) = 2^12 by norm_num]
      gcongr
    _ ≤ _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; gcongr; norm_num

theorem cap {h : ℕ} (hh : 2^55 ≤ h) (i : Ix h) (x : ResidueGroup h) :
    0 ≤ F h i x ∧ F h i x ≤ 1001/1000 := by
  unfold F
  refine ⟨by positivity, ?_⟩
  let S := (heads h i).filter (fun w => red h w = x)
  have c : (S.card:ℝ) ≤ 2 ^ clock h i * R * 3⁻¹ ^ h + 1 := by
    refine le_trans ?_ (pack (t h) h x (clock h i) (show 0 ≤ R by unfold R; positivity))
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((Word.finite_setOf_valSum_le _).subset
      fun _ hw => hw.2.2.1.le))
    intro w hw
    obtain ⟨hw, hx⟩ := mem_filter.mp hw
    obtain ⟨a,b,d,_⟩ := (finiteGood h i).mem_toFinset.mp hw
    exact ⟨a,hx,b,d⟩
  have e : ∑ w ∈ S, (2:ℝ)⁻¹ ^ w.valSum = S.card * (2:ℝ)⁻¹ ^ clock h i := by
    rw [sum_congr rfl fun w hw => by
      rw [((finiteGood h i).mem_toFinset.mp (mem_filter.mp hw).1).2.1], sum_const, nsmul_eq_mul]
  change 3^h * (∑ w ∈ S, (2:ℝ)⁻¹ ^ w.valSum) ≤ _
  rw [e]
  calc
    _ ≤ 3^h * ((2 ^ clock h i * R * 3⁻¹ ^ h + 1) * 2⁻¹ ^ clock h i) := by gcongr
    _ = R + 3^h * 2⁻¹ ^ clock h i := by simp only [inv_pow]; field_simp
    _ ≤ _ := by unfold R; have j : (2:ℝ)⁻¹ ^ 900 ≤ 2⁻¹ ^ 12 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide); exact le_trans (add_le_add (add_le_add le_rfl j) (size hh i)) (by norm_num)

theorem vm {h : ℕ} (hh : 2^55 ≤ h) : v h ≤ h := by unfold v; omega
def Q (h : ℕ) := density (t h - 1) (clock h) (F h)
def Z {h : ℕ} (hh : 2^55 ≤ h) := band (vm hh) (Q h)
theorem gap {h : ℕ} (_hh : 2^55 ≤ h) : t h - 1 < v h := by unfold t v; omega

def block {h : ℕ} (hh : 2^55 ≤ h) : R93.Block (9*R93.avg (fun x => Z hh x ^ 2)) h where
  u := u h
  base := hh
  up := by change u h ^ 2 ≤ t h + 2*u h + 1; unfold u; nlinarith [Nat.sqrt_le (t h)]
  F := F h
  Z := Z hh
  w i := mult h (v h) (t h - 1) (clock h i)
  B := budget (v h) (t h - 1)
  cap := cap hh
  mass := mass h
  dec i := dec (vm hh) (gap hh) _
  spec := spec (vm hh) (clock h) (F h)
  hb := sq_nonneg _
  bound := by
    have e : max (2^55) (95*h/100)+1-793*h/1000 = v h - (t h - 1) := by unfold v t; omega
    rw [e]
    exact (bound (gap hh)).le
  restrict := le_rfl
#print axioms block
