import Orbit
import Lags
import Spectrum
import Iteration
open Finset ZMod
noncomputable section
namespace R91
lemma numeric (D L B W S : ℝ) (hd : 0 < D) (hb : 0 < B) (el : L = 32*D)
    (hw : 126/100 * B*L^2 ≤ 2*D*W)
    (hs : 529/500*(9*W-L*B) ≤ B*S) :
    9*L^2*(53/(40*D)) ≤ 2*S := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hb
  subst L
  linarith only [hw, mul_le_mul_of_nonneg_left hs hd.le,
    mul_pos hb (pow_pos hd 2)]

theorem aggregate (D L n h : ℕ) (hd : 0 < D) (el : L = 32*D)
    (a : 793*h ≤ 1000*n)
    (G : Finset ℕ) (sub : G ⊆ range L)
    (weight : 126/100 * (n+4:ℝ)*L^2 ≤ 2*D*(∑ m ∈ G, ((L:ℝ)-m)))
    (F : ℕ → ℕ → ℝ) (pos : ∀ i j, 0 ≤ F i j)
    (sym : ∀ i j, F i j = F j i) (diag : ∀ i, F i i = 0)
    (rows : ∀ m ∈ G, ∃ θ : ℝ,
      (∑ i ∈ range (L-m), F i (i+m)) = ∑ i ∈ range (9*(L-m)), loss (4^i*θ) ∧
      ∀ s : ℕ, ∃ z : ℤ, 3^h*(4^(s+1)*θ) = (z:ℝ) ∧ ¬ (3:ℤ)^h ∣ z) :
    9*(L:ℝ)^2*(53/(40*D)) ≤ ∑ i ∈ range L, ∑ j ∈ range L, F i j := by
  rw [lags F sym diag]
  apply numeric _ _ _ _ _ (by exact_mod_cast hd) (by positivity) (by exact_mod_cast el) weight
  let A := fun m => ∑ i ∈ range (L-m), F i (i+m)
  have r : ∀ m ∈ G, 529/500*(9*((L:ℝ)-m)-(n+4)) ≤ (n+4:ℝ)*A m := by
    intro m hm
    obtain ⟨θ,e,v⟩ := rows m hm
    have b := row θ h n (9*(L-m)) a v
    rw [← e, Nat.cast_mul, Nat.cast_sub (mem_range.mp (sub hm)).le, Nat.cast_ofNat] at b
    exact b
  have t := sum_le_sum r
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at t
  have count : (G.card:ℝ) ≤ L := by exact_mod_cast (card_le_card sub).trans_eq (card_range L)
  have less : ∑ m ∈ G, A m ≤ ∑ m ∈ range L, A m :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sum_nonneg (fun _ _ => pos _ _))
  apply le_trans _ (mul_le_mul_of_nonneg_left less (by positivity : (0:ℝ) ≤ n+4))
  linarith [mul_le_mul_of_nonneg_right count (by positivity : (0:ℝ) ≤ n+4)]
end R91
