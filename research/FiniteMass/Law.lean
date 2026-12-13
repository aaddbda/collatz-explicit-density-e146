/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
-- Adapt the word split from MxPushforward for arbitrary filtered events.
import Projection
open CollatzPosDens Finset R94
open scoped ENNReal
noncomputable section
namespace R95
open scoped Classical
def joinW {m q : ℕ} (h : m ≤ q) :
    {u : Word | u.length = m} × {v : Word | v.length = q - m} ≃
      {w : Word | w.length = q} where
  toFun p := ⟨p.1.1 ++ p.2.1, by
    have h₁ : p.1.1.length = m := p.1.2
    have h₂ : p.2.1.length = q - m := p.2.2
    simp only [Set.mem_ofPred_eq, List.length_append, h₁, h₂]
    omega⟩
  invFun w := (⟨w.1.take m, by
    have h₁ : w.1.length = q := w.2
    simp only [Set.mem_ofPred_eq, List.length_take, h₁]
    omega⟩, ⟨w.1.drop m, by
    have h₁ : w.1.length = q := w.2
    simp only [Set.mem_ofPred_eq, List.length_drop, h₁]⟩)
  left_inv p := by
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := p
    simp only [Set.mem_ofPred_eq] at hu
    ext <;> simp [← hu]
  right_inv w := by
    ext1
    simp

abbrev W (n : ℕ) := {w : Word | w.length = n}
abbrev Event := Word → Prop
variable {m n : ℕ}
def P (n : ℕ) (p : Event) : ℝ≥0∞ :=
  ∑' w : W n, if p w.val then w.val.massWeight else 0
lemma one (n : ℕ) : ∑' w : W n, w.val.massWeight = 1 := geomMass_setOf_length_eq n
lemma small (n : ℕ) (p : Event) : P n p ≤ 1 := by
  rw [← one n]
  exact ENNReal.tsum_le_tsum fun w => by split <;> simp
lemma fin (n : ℕ) (p : Event) : P n p ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (small n p)

lemma cut (h : m ≤ n) (p : Event) :
    P n p = ∑' a : W m, ∑' b : W (n-m),
      if p (a.val ++ b.val) then (a.val ++ b.val : Word).massWeight else 0 := by
  rw [P, ← (joinW h).tsum_eq]
  exact ENNReal.tsum_prod (f := fun a : W m => fun b : W (n-m) =>
    if p (a.val ++ b.val) then (a.val ++ b.val : Word).massWeight else 0)

lemma front (h : m ≤ n) (p : Event) :
    P n (fun w => p (w.take m)) = P m p := by
  rw [cut h,P]
  refine tsum_congr fun a => ?_
  have l : a.val.length = m := a.property
  have e (b : W (n-m)) : (a.val ++ b.val).take m = a.val := by
    simpa only [l] using List.take_left (l₁ := a.val) (l₂ := b.val)
  simp only [e, Word.massWeight, Word.valSum_append, pow_add]
  split_ifs
  · rw [ENNReal.tsum_mul_left,one,mul_one]
  · simp

def cell (n : ℕ) (p : Event) (x : G n) := P n (fun w => p w ∧ red n w = x)
def dens (n : ℕ) (p : Event) (x : G n) := (3:ℝ)^n * (cell n p x).toReal

lemma group (n : ℕ) (p : Event) (s : Finset (G n)) :
    ∑ x ∈ s, cell n p x = P n (fun w => p w ∧ red n w ∈ s) := by
  unfold cell P
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun a => ?_
  by_cases ha : p a.val <;> simp [ha]

lemma average (n : ℕ) (p : Event) : R93.avg (dens n p) = (P n p).toReal := by
  unfold R93.avg dens
  rw [← mul_sum, ← ENNReal.toReal_sum (fun x _ => show cell n p x ≠ ⊤ from fin _ _), group, ZMod.card]
  simp only [mem_univ,and_true,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

def gate (n : ℕ) (a : Word) := (off a:ℝ) ≤ R ∧
    |(a.valSum:ℝ) - 2*t n| ≤ 20*Real.sqrt (t n)
def keep (n : ℕ) (w : Word) := gate n (w.take (t n))
def bad (n : ℕ) (w : Word) :=
    20*Real.sqrt (t n) ≤ |(Word.valSum (w.take (t n)):ℝ) - 2*t n|
def D (n : ℕ) := dens n (bad n)

lemma badBound (hn : 2^55 ≤ n) : R93.avg (D n) ≤ 1/2^133 := by
  rw [D,average]
  let p : Event := fun a => 20*Real.sqrt (t n) ≤ |(a.valSum:ℝ) - 2*t n|
  change (P n (fun w => p (w.take (t n)))).toReal ≤ _
  rw [front (show t n ≤ n by unfold t; omega)]
  have le : P (t n) p ≤ geomMass {w : Word | w.length = t n ∧ p w} := by
    rw [P,tsum_subtype (s := {w : Word | w.length = t n})
      (f := fun w => if p w then w.massWeight else 0),geomMass_eq_tsum_indicator]
    apply ENNReal.tsum_le_tsum
    intro a
    by_cases h : a.length = t n <;> by_cases k : p a <;> simp [Set.indicator,h,k]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (le.trans (clockTail hn))).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])
#print axioms badBound

lemma redTake (h : m ≤ n) (w : W n) :
    residueReduction h (red n w.val) = red m (w.val.take m) := by
  unfold red
  rw [residueReduction_dyadicRed]
  have l : (w.val.take m).length = m := by
    rw [List.length_take, show w.val.length = n from w.property, min_eq_left h]
  have e (a b : Word) (ha : a.length = m) : red m (a ++ b) = red m a := by
    unfold red
    rw [dyadicRed_off_append, dyadicRed_weight, ha, three_pow_self_residueGroup,
      zero_mul,zero_mul,add_zero]
  change red m w.val = red m (w.val.take m)
  simpa only [List.take_append_drop] using e (w.val.take m) (w.val.drop m) l

lemma fiber (h : m ≤ n) (p : Event) (x : G n) :
    fiberAvg h (dens n p) x = (3:ℝ)^m *
      (P n (fun w => p w ∧ residueReduction h (red n w) = residueReduction h x)).toReal := by
  unfold fiberAvg dens
  rw [← mul_sum, ← ENNReal.toReal_sum (fun y _ => show cell n p y ≠ ⊤ from fin _ _),
    group, ← mul_assoc,three_zpow_sub_eq_inv h]
  simp only [mem_filter,mem_univ,true_and]
  rw [show (3:ℝ)^n = 3^(n-m)*3^m by rw [← pow_add,Nat.sub_add_cancel h],
      inv_mul_cancel_left₀ (by positivity)]

lemma nestedD (h : m ≤ n) (x : G n) :
    fiberAvg h (dens n (keep n)) x ≤ dens m (keep m) (residueReduction h x) +
      D m (residueReduction h x) := by
  rw [fiber]
  unfold D dens cell
  rw [← mul_add, ← ENNReal.toReal_add (fin _ _) (fin _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _,fin _ _⟩)
  rw [← front h (fun a => keep m a ∧ red m a = residueReduction h x),
      ← front h (fun a => bad m a ∧ red m a = residueReduction h x)]
  unfold P
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun w => ?_
  split
  · rename_i hw
    have e := (redTake h w).symm.trans hw.2
    have tm : t m ≤ m := by unfold t; omega
    have tn : t m ≤ t n := by unfold t; omega
    have be : (off (w.val.take (t m)):ℝ) ≤ R := by
      refine le_trans ?_ hw.1.1
      have cmp : off (w.val.take (t m)) ≤ off (w.val.take (t n)) := by
        have a := off_append (w.val.take (t m)) ((w.val.take (t n)).drop (t m))
        have b : w.val.take (t m) ++ (w.val.take (t n)).drop (t m) = w.val.take (t n) := by
          simpa only [List.take_take,min_eq_left tn] using List.take_append_drop (t m) (w.val.take (t n))
        rw [b] at a
        rw [a]
        exact le_add_of_nonneg_right (mul_nonneg (by unfold Word.weight; positivity) (off_nonneg _))
      exact_mod_cast cmp
    by_cases c : keep m (w.val.take m)
    · rw [ite_eq_left ⟨c,e⟩]; exact le_self_add
    · have b : bad m (w.val.take m) := by
        unfold keep gate at c
        unfold bad
        simp only [List.take_take,min_eq_left tm] at c ⊢
        exact le_of_not_ge (fun z => c ⟨be,z⟩)
      rw [ite_eq_right (fun z => c z.1),ite_eq_left ⟨b,e⟩]; exact le_add_self
  · exact bot_le
#print axioms nestedD

theorem law (hn : 2^55 ≤ n) : Q n = dens n (keep n) := by
  classical
  funext x
  rw [wordLaw hn]
  unfold dens cell
  congr 1
  have lt : 1 ≤ t n ∧ t n ≤ n := by unfold t; omega
  let f := fun a : Word => if a.length = t n ∧ gate n a then full n a x else (0:ℝ≥0∞)
  have eq : P n (fun w => keep n w ∧ red n w = x) = ∑' a : Word, f a := by
    rw [cut lt.2]
    have s : ∑' a : Word, f a = ∑' a : W (t n), f a.val := by
      rw [tsum_subtype (W (t n)) f]
      refine tsum_congr fun a => ?_
      by_cases l : a.length = t n <;> simp [Set.indicator,W,l,f]
    rw [s]
    refine tsum_congr fun a => ?_
    have l : a.val.length = t n := a.property
    have e (b : Word) : (a.val ++ b).take (t n) = a.val := by
      simpa only [l] using List.take_left (l₁ := a.val) (l₂ := b)
    by_cases z : gate n a.val
    · simp only [keep,e,z,true_and,f,l,ite_true,full]
      let L := fun k : ℕ => ∑' b : W k, if red n (a.val ++ b.val) = x then (a.val ++ b.val : Word).massWeight else 0
      exact congrArg L (show n-t n = n-(t n-1)-1 by omega)
    · simp [keep,e,z,f]
  let S := univ.biUnion (heads n)
  have hd : (↑(univ : Finset (Ix n)) : Set (Ix n)).PairwiseDisjoint (heads n) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hi hj
    have u := ((finiteGood n i).mem_toFinset.mp hi).2.1.symm.trans
      ((finiteGood n j).mem_toFinset.mp hj).2.1
    exact hij (Fin.ext (Nat.add_left_cancel u))
  have hs : ∀ a ∉ S, f a = 0 := by
    intro a ha
    unfold f
    split
    · rename_i z
      obtain ⟨i,hi,_⟩ := covers hn a z.1 z.2.1 z.2.2
      exact (ha (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)).elim
    · rfl
  rw [eq,tsum_eq_sum hs,ENNReal.toReal_sum (fun a ha => ?_),sum_biUnion hd]
  · refine sum_congr rfl fun i _ => sum_congr rfl fun a ha => ?_
    obtain ⟨l,_,b,c⟩ := (finiteGood n i).mem_toFinset.mp ha
    simp [f,l,gate,b,c]
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    unfold f
    split
    · rw [full_eq hn i x a hi]
      exact ENNReal.mul_ne_top (by finiteness) (tailLaw_ne_top _ _ _ _)
    · simp
#print axioms law
