import Joint93
open Finset R91
noncomputable section
namespace R93
-- Sum over two independent uniform draws. Fixing the second draw, group
-- the first in consecutive q-blocks. Exactly one retained index per block.
theorem triangle {q : ℕ} (P : Turn q) (m r z t e : ℕ) (F : ℕ → ℝ) :
    (∑ a : Fin (m*q), ∑ b : Fin (q*m),
      if 4^(a.val+b.val)*(1+3*(t+2^e*(r+q*z)))%(3*q)=4 then F (a.val+b.val) else 0) =
    ∑ u : Fin m, ∑ b : Fin (q*m), F (j P (t+2^e*r) (q*u.val+b.val)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  let s := q*u.val+b.val
  have h (i : Fin q) : (finProdFinEquiv (u,i)).val+b.val = s+i.val := by
    rw [finProdFinEquiv_apply_val]; unfold s; simp only; ring
  simp_rw [h, actualDigit P, j, Nat.add_left_cancel_iff, ← Fin.ext_iff]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]

theorem atomScale (h : ℕ) (F : X h → ℝ) (d : X h)
    (e : ∀ y, F y = if y=d then (3:ℝ)^(h+2) else 0) : avg F = 9 := by
  unfold avg
  simp_rw [e]
  rw [sum_ite_eq', ite_eq_left (mem_univ _), ZMod.card, pow_add]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]
  norm_num

-- Clear fifth roots in the R90 estimate, then square to remove sqrt h.
lemma spectralConversion (h K a d : ℝ) (hd : 0 < d) (hh : 0 < h) (ha : 0 ≤ a)
    (gap : 157*h ≤ 1000*d)
    (cap : (9*K)^2 ≤ 324^2*h)
    (input : a^5*d^17 ≤ (9*K)^5*(535450934240100:ℝ)^17) :
    a^10*(157*h)^34 ≤ 324^10*h^5*(535450934240100000:ℝ)^34 := by
  have u := pow_le_pow_left₀ (by positivity) input 2
  have v := pow_le_pow_left₀ (by positivity) cap 5
  have w := pow_le_pow_left₀ (by positivity) gap 34
  calc
    _ ≤ a^10*(1000*d)^34 := mul_le_mul_of_nonneg_left w (by positivity)
    _ = (a^5*d^17)^2 * 1000^34 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ 1000^34)
    _ = ((9*K)^2)^5 * (535450934240100000:ℝ)^34 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right v (by positivity : (0:ℝ) ≤ 535450934240100000^34)
    _ = _ := by ring
#print axioms triangle
#print axioms spectralConversion
end R93
namespace R93
lemma prefactor (h t u : ℕ) (base : 2^55 ≤ h) (cut : 1000*t ≤ 793*h)
    (up : u^2 ≤ t+2*u+1) :
    (9*((1001/1000:ℝ)*(40*u+1)))^2 ≤ 324^2*h := by
  have e : (2:ℝ)^55 ≤ h := by exact_mod_cast base
  have a : 1000*(t:ℝ) ≤ 793*h := by exact_mod_cast cut
  have b : (u:ℝ)^2 ≤ t+2*u+1 := by exact_mod_cast up
  nlinarith only [e,a,b,sq_nonneg ((u:ℝ)-100000)]

lemma gapFloor (h : ℕ) :
    157*(h:ℝ) ≤ 1000*((↑(max (2^55) (95*h/100)+1-793*h/1000):ℝ)) := by
  exact_mod_cast (show 157*h ≤ 1000*(max (2^55) (95*h/100)+1-793*h/1000) by omega)

theorem bandReduction (h u : ℕ) (base : 2^55 ≤ h) (up : u^2 ≤ 793*h/1000+2*u+1)
    (a : ℝ) (ha : 0 ≤ a)
    (input : a^5 * (↑(max (2^55) (95*h/100)+1-793*h/1000):ℝ)^17 ≤
      (9*((1001/1000:ℝ)*(40*u+1)))^5 * (535450934240100:ℝ)^17) :
    a^10*(157*(h:ℝ))^34 ≤ 324^10*(h:ℝ)^5*(535450934240100000:ℝ)^34 := by
  have hh : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  exact spectralConversion _ _ _ _ (by linarith [gapFloor h]) hh ha (gapFloor h)
    (prefactor h _ _ base (by omega) up) input
#print axioms bandReduction
end R93
