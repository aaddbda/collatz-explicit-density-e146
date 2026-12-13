import FiniteAvg
open Finset
noncomputable section
namespace R93

-- Squared L2 cost, with the rational exponent 17/5 cleared.
lemma single (h a : ℝ) (hh : 0 < h)
    (bound : a^10*(157*h)^34 ≤ 324^10*h^5*(535450934240100000:ℝ)^34) :
    a^10*h^29 ≤ (20500000:ℝ)^10*(2^55)^29 := by
  have num : (324:ℝ)^10*535450934240100000^34 ≤
      20500000^10*(2^55)^29*157^34 := by norm_num
  apply le_of_mul_le_mul_right _ (show 0 < (157:ℝ)^34*h^5 by positivity)
  calc
    _ = a^10*(157*h)^34 := by ring
    _ ≤ _ := bound
    _ = (324^10*535450934240100000^34)*h^5 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right num (pow_pos hh 5).le).trans_eq (by ring)

lemma decay (h a : ℝ) (i : ℕ) (hh : 0 < h)
    (sep : (2:ℝ)^55 ≤ h*(95/100)^i)
    (bound : a^10*(157*h)^34 ≤ 324^10*h^5*(535450934240100000:ℝ)^34) :
    a ≤ 20500000*(863/1000)^i := by
  have num : (95/100:ℝ)^29 ≤ (863/1000)^10 := by norm_num
  have b := single h a hh bound
  have l := pow_le_pow_left₀ (by positivity) sep 29
  rw [mul_pow, ← pow_mul _ i 29, Nat.mul_comm i, pow_mul] at l
  have t := l.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) num i) (by positivity))
  have u := b.trans (mul_le_mul_of_nonneg_left t (by positivity))
  by_contra! bad
  have w := pow_lt_pow_left₀ bad (by positivity) (by decide : (10:ℕ) ≠ 0)
  rw [mul_pow, ← pow_mul _ i 10, Nat.mul_comm i, pow_mul] at w
  exact u.not_gt ((show 20500000^10*(h^29*((863/1000:ℝ)^10)^i) = 20500000^10*((863/1000:ℝ)^10)^i*h^29 from by ring).trans_lt (mul_lt_mul_of_pos_right w (pow_pos hh 29)))

lemma total (n : ℕ) :
    ∑ i ∈ range n, (20500000:ℝ)*(863/1000)^i ≤ 150000000 := by
  suffices (∑ i ∈ range n, (20500000:ℝ)*(863/1000)^i) ≤
      150000000*(1-(863/1000)^n) by
    linarith [show 0 ≤ (863/1000:ℝ)^n by positivity]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith [show 0 ≤ (863/1000:ℝ)^n by positivity]

variable {U : Type} [Fintype U] [Nonempty U]

omit [Nonempty U] in
lemma sumAvg (z : ℕ → U → ℝ) (n : ℕ) :
    avg (fun x => ∑ i ∈ range n, z i x) = ∑ i ∈ range n, avg (z i) := by
  unfold avg
  rw [sum_comm, sum_div]

omit [Nonempty U] in
lemma orthogonal (z : ℕ → U → ℝ) (n : ℕ)
    (orth : ∀ i j, i < j → j < n → avg (fun x => z i x * z j x) = 0) :
    avg (fun x => (∑ i ∈ range n, z i x)^2) =
      ∑ i ∈ range n, avg (fun x => z i x^2) := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    have t : avg (fun x => (∑ i ∈ range n, z i x)*z n x) = 0 := by
      simp_rw [sum_mul]
      rw [sumAvg (fun i x => z i x * z n x)]
      exact sum_eq_zero (fun i hi => orth i n (mem_range.mp hi) (by omega))
    have b := ih (fun i j e h => orth i j e (by omega))
    simp_rw [sum_range_succ,add_sq', ← b]
    unfold avg at *
    simp only [sum_add_distrib, mul_assoc, ← mul_sum, add_div, mul_div_assoc] at t ⊢
    linarith
end R93
