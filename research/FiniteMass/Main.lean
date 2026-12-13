import Operator
open Finset ZMod
noncomputable section
namespace R91

def mean (D : ℕ) (f : X D → ℂ) := (∑ x, f x)/(3:ℂ)^D
def variance (D : ℕ) (f : X D → ℂ) := energyMean D (fun x => f x - mean D f)

lemma zeroMean (D : ℕ) (f : X D → ℂ) : ∑ x, (f x - mean D f) = 0 := by
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mean]
  push_cast
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (3:ℂ) ≠ 0)), sub_self]

lemma subConst (D : ℕ) (hd : 0 < D) (f : X D → ℂ) (b : ℂ) (x : X (D+2)) :
    T D (fun y => f y - b) x = T D f x - b := by
  simp only [T, pull, shifts, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_div]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast (show 32*D ≠ 0 by omega))]

theorem preserves (D : ℕ) (hd : 0 < D) (f : X D → ℂ) :
    mean (D+2) (T D f) = mean D f := by
  have e := Tcenter D _ (zeroMean D f)
  simp_rw [subConst D hd, sum_sub_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul] at e
  push_cast at e
  rw [mean, sub_eq_zero.mp e, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num : (3:ℂ) ≠ 0))]

theorem varianceStep (D : ℕ) (hd : 1000000 ≤ D) (f : X D → ℂ) :
    variance (D+2) (T D f) ≤ (1-53/(40*(D:ℝ))) * variance D f := by
  have t := Tbound D hd _ (zeroMean D f)
  rw [variance, preserves D (by omega)]
  simp_rw [← subConst D (by omega)]
  exact t

def chain (D : ℕ) (f : X D → ℂ) : (n : ℕ) → X (D+2*n) → ℂ
  | 0 => f
  | n+1 => T (D+2*n) (chain D f n)

theorem varianceChain (D : ℕ) (hd : 1000000 ≤ D) (f : X D → ℂ) (n : ℕ) :
    variance (D+2*n) (chain D f n) ≤
      ((D:ℝ)/(D+2*n)) ^ (53/80:ℝ) * variance D f := by
  let V := fun i => variance (D+2*i) (chain D f i)
  have hv (i) : 0 ≤ V i := by unfold V variance energyMean; positivity
  have t := iterate D (by exact_mod_cast (show 2 ≤ D by omega)) V hv n
  apply t
  intro i _
  have s := varianceStep (D+2*i) (by omega) (chain D f i)
  push_cast at s
  exact s

theorem meanChain (D : ℕ) (hd : 0 < D) (f : X D → ℂ) (n : ℕ) :
    mean (D+2*n) (chain D f n) = mean D f := by
  induction n with
  | zero => rfl
  | succ n ih => exact (preserves (D+2*n) (by omega) _).trans ih
#print axioms varianceChain
#print axioms meanChain
end R91
