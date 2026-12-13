import Moment
open R91 Finset
noncomputable section
namespace R93

lemma cancel {U L H : Type} [Fintype U] [Fintype L] [Fintype H] [Nonempty H]
    (e : U ≃ L × H) (f g : U → ℝ)
    (low : ∀ x y, (e x).1 = (e y).1 → g x = g y) :
    avg (fun x => g x * diff e f x) = 0 := by
  rw [prod e]
  have t (l : L) : avg (fun h => g (e.symm (l,h)) * diff e f (e.symm (l,h))) = 0 := by
    let h₀ := Classical.arbitrary H
    have r (h : H) : g (e.symm (l,h)) = g (e.symm (l,h₀)) := low _ _ (by simp)
    let a := fun h => f (e.symm (l,h))
    simp only [r,diff,proj,Equiv.apply_symm_apply]
    have c := constAvg (A := H) (avg a)
    change avg (fun h => g (e.symm (l,h₀))*(a h - avg a)) = 0
    unfold avg at *
    rw [← mul_sum, sum_sub_distrib, mul_div_assoc, sub_div,c,sub_self,mul_zero]
  simp_rw [t]
  simp [avg]

-- Ascending bands. The split at i retains the lower endpoint's digits.
structure Inputs {U : Type} [Fintype U] (f : U → ℝ) where
  n : ℕ
  count : n ≤ 494
  height : ℕ → ℝ
  base : 2^55 ≤ height 0
  grow : ∀ i, i+1 < n → height i ≤ height (i+1)*(95/100)
  l : ℕ → ℕ
  b : ℕ → ℕ
  fibers : ∀ i, U ≃ Fin (l i) × Fin (b i + 1)
  Q : ℕ → U → ℝ
  D : ℕ → U → ℝ
  coarse : ∀ x, Q 0 x ≤ 6767925125
  top : ∀ x, f x ≤ Q n x + D n x
  nested : ∀ i < n, ∀ x, proj (fibers i) (Q (i+1)) x ≤ Q i x + D i x
  adapted : ∀ i j, i < j → j < n → ∀ x y, (fibers j x).1 = (fibers j y).1 →
    diff (fibers i) (Q (i+1)) x = diff (fibers i) (Q (i+1)) y
  spectral : ∀ i < n,
    avg (fun x => diff (fibers i) (Q (i+1)) x ^ 2)^10 * (157*height i)^34 ≤
      324^10*height i^5*(535450934240100000:ℝ)^34
  cap : ∀ x, f x ≤ 2^60
  pos : ∀ i ≤ n, ∀ x, 0 ≤ D i x
  clockBad : ∀ i ≤ n, avg (D i) ≤ 9/2^133

variable {U : Type} [Fintype U] {f : U → ℝ}
def peel [Nonempty U] (P : Inputs f) : Envelope f where
  n := P.n
  height := P.height
  band i := diff (P.fibers i) (P.Q (i+1))
  err x := ∑ i ∈ range (P.n+1), P.D i x
  start i hi := by
    induction i with
    | zero => simpa using P.base
    | succ i ih =>
      apply (ih (by omega)).trans
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (P.grow i hi) (by positivity)
  orth i j hij hj := cancel _ _ _ (P.adapted i j hij hj)
  cost := P.spectral
  major x := by
    have u (m : ℕ) (hm : m ≤ P.n) :
        P.Q m x ≤ 6767925125 +
          (∑ i ∈ range m, diff (P.fibers i) (P.Q (i+1)) x) + ∑ i ∈ range m, P.D i x := by
      induction m with
      | zero => simpa using P.coarse x
      | succ m ih =>
        rw [sum_range_succ,sum_range_succ]
        unfold diff at *
        linarith only [ih (by omega), P.nested m hm x]
    rw [sum_range_succ]
    linarith only [P.top x, u P.n le_rfl]
  rare := by
    have p (x : U) : 0 ≤ ∑ i ∈ range (P.n+1), P.D i x :=
      sum_nonneg (fun i hi => P.pos i (Nat.le_of_lt_succ (mem_range.mp hi)) x)
    apply (mono (fun x => mul_le_mul_of_nonneg_right (P.cap x) (p x))).trans
    have b := sum_le_sum (s := range (P.n+1))
      (fun i hi => P.clockBad i (Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [sum_const, card_range, nsmul_eq_mul, ← sumAvg] at b
    rw [show avg (fun x => 2^60 * ∑ i ∈ range (P.n+1), P.D i x) =
      2^60 * avg (fun x => ∑ i ∈ range (P.n+1), P.D i x) by
        unfold avg; rw [← mul_sum, mul_div_assoc]]
    have hn : (↑(P.n+1):ℝ) ≤ 495 := by exact_mod_cast Nat.succ_le_succ P.count
    linarith only [b,hn]
#print axioms peel
end R93
