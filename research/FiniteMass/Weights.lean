import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
namespace R91

def good (L h : ℕ) := (range L).filter (fun m => ¬ 3^h ∣ m)

lemma partialWeight (L k : ℕ) :
    (∑ m ∈ (range (3*k)).filter (fun m => ¬ 3 ∣ m), ((L:ℝ)-m)) =
    2*k*L-3*(k:ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_filter]
    rw [sum_filter] at ih
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih]
    simp only [ite_eq_right (not_not.mpr (dvd_mul_right 3 k)),
      ite_eq_left (show ¬ 3 ∣ 3*k+1 by omega), ite_eq_left (show ¬ 3 ∣ 3*k+2 by omega)]
    push_cast
    ring

lemma allWeight (L : ℕ) : (∑ m ∈ range L, ((L:ℝ)-m)) = (L:ℝ)*(L+1)/2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    push_cast
    simp_rw [show ∀ m : ℕ, (L:ℝ)+1-m = (L-m)+1 from fun m => by ring, sum_add_distrib]
    rw [ih]
    simp
    ring

lemma weights (L D h n : ℕ) (hd : 1000000 ≤ D) (el : L = 32*D)
    (hh : 0 < h) (hh' : h ≤ D) (hn : 1000*n ≤ 793*h+1000)
    (big : D < 2*h → L < 3^h) :
    126/100 * (n+4:ℝ)*L^2 ≤ 2*D*(∑ m ∈ good L h, ((L:ℝ)-m)) := by
  have de : (L:ℝ) = 32*D := by exact_mod_cast el
  have d : (1000000:ℝ) ≤ D := by exact_mod_cast hd
  have l : (1000000:ℝ) ≤ L := by linarith
  by_cases c : D < 2*h
  · have eq : good L h = (range L).erase 0 := by
      ext m
      simp only [good, mem_filter, mem_range, mem_erase]
      constructor
      · exact fun ⟨u,v⟩ => ⟨fun e => v (e.symm ▸ dvd_zero _), u⟩
      intro ⟨u,v⟩
      exact ⟨v, fun dv => (big c).not_ge ((Nat.le_of_dvd (by omega) dv).trans v.le)⟩
    have t := add_sum_erase (range L) (fun m => (L:ℝ)-m) (show 0 ∈ range L by simp; omega)
    rw [allWeight] at t
    rw [eq, show (∑ m ∈ (range L).erase 0, ((L:ℝ)-m)) = L*(L-1:ℝ)/2 by push_cast at t; linarith]
    have b : 100000*(n+4:ℝ) ≤ 79301*D := by exact_mod_cast (show 100000*(n+4) ≤ 79301*D by omega)
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (L:ℝ)),
      mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ D*L), show (0:ℝ) ≤ D*L by positivity]
  let k := L/3
  have sub : (range (3*k)).filter (fun m => ¬ 3 ∣ m) ⊆ good L h := by
    intro m hm
    obtain ⟨u,v⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨range_mono (Nat.mul_div_le L 3) u,
      fun dv => v ((dvd_pow_self 3 hh.ne').trans dv)⟩
  have t := sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (L:ℝ)-m) sub
    (fun m hm _ => sub_nonneg.mpr (by exact_mod_cast (mem_range.mp (mem_filter.mp hm).1).le))
  rw [partialWeight] at t
  apply le_trans _ (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2*D))
  have b : 10*(n+4:ℝ) ≤ 4*D := by exact_mod_cast (show 10*(n+4) ≤ 4*D by omega)
  have a : (3:ℝ)*k ≤ L := by exact_mod_cast Nat.mul_div_le L 3
  have r : (L:ℝ) ≤ 3*k+2 := by exact_mod_cast (show L ≤ 3*k+2 by unfold k; omega)
  have w : (3:ℝ)*L^2 ≤ 10*(2*k*L-3*(k:ℝ)^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr r)]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (L:ℝ)),
    mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) D),
    show (0:ℝ) ≤ D*L^2 by positivity]
end R91
