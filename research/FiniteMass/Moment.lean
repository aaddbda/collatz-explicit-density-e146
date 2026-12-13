import Bands
import Mass
open Finset R91
noncomputable section
namespace R93

lemma positive (h N n : ℕ) (x : X h) : 0 ≤ fieldX h N n x := by
  have d (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (u : r ≤ 1) (f : ℕ → X h → ℝ)
      (t : ∀ i, 0 ≤ f i x) : 0 ≤ draw r k f x := by
    induction k generalizing f with
    | zero => exact le_rfl
    | succ k ih =>
      rw [draw]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr u) (t _))
        (mul_nonneg hr (ih _ (fun i => t (i+1))))
  have tt (m : ℕ) (w : List ℕ) : 0 ≤ tail h (N+3) m w x := by
    induction m generalizing w with
    | zero => rw [tail]; unfold atom; split <;> positivity
    | succ m ih =>
      rw [tail]
      exact d _ _ (by norm_num) (by norm_num) _ (fun _ => ih _)
  unfold fieldX
  apply add_nonneg <;> apply mul_nonneg (by norm_num) <;>
    exact d _ _ (by norm_num) (by norm_num) _ (fun _ => tt _ _)

variable {U : Type} [Fintype U] [Nonempty U]
-- The only inputs for the moment argument. The error is allowed to correlate with f.
structure Envelope (f : U → ℝ) where
  n : ℕ
  height : ℕ → ℝ
  band : ℕ → U → ℝ
  err : U → ℝ
  start : ∀ i < n, (2:ℝ)^55 ≤ height i * (95/100)^i
  orth : ∀ i j, i < j → j < n → avg (fun x => band i x * band j x) = 0
  cost : ∀ i < n, avg (fun x => band i x ^ 2)^10 * (157*height i)^34 ≤
    324^10*height i^5*(535450934240100000:ℝ)^34
  major : ∀ x, f x ≤ 6767925125 + (∑ i ∈ range n, band i x) + err x
  rare : avg (fun x => f x * err x) ≤ 1

omit [Nonempty U] in
lemma bands {f : U → ℝ} (E : Envelope f) :
    avg (fun x => (∑ i ∈ range E.n, E.band i x)^2) ≤ 150000000 := by
  rw [orthogonal E.band E.n E.orth]
  apply le_trans _ (total E.n)
  apply sum_le_sum
  intro i hi
  have h := E.start i (mem_range.mp hi)
  apply decay _ _ _ _ h (E.cost i (mem_range.mp hi))
  by_contra! bad
  exact (lt_of_lt_of_le (by positivity) h).not_ge
    (mul_nonpos_of_nonpos_of_nonneg bad (by positivity))

lemma young (x z e : ℝ) (hx : 0 ≤ x) (h : x ≤ 6767925125 + z + e) :
    155750*x^2 ≤ 168000*6767925125*x + (84000:ℝ)^2/12250*z^2 + 168000*(x*e) := by
  nlinarith only [mul_le_mul_of_nonneg_left h hx,sq_nonneg (12250*x-84000*z)]

theorem moment (h N n : ℕ) (E : Envelope (fieldX h N n)) :
    avg (fun x => fieldX h N n x ^ 2) < 84000^2 := by
  let f := fieldX h N n
  let z := fun x => ∑ i ∈ range E.n, E.band i x
  have a := mono (fun x => young (f x) (z x) (E.err x) (positive _ _ _ x) (E.major x))
  have l := bands E
  have m := massMean h N n
  have r := E.rare
  change avg (fun x => f x ^ 2) < 84000^2
  change avg (fun x => z x ^ 2) ≤ 150000000 at l
  change avg f ≤ _ at m
  change avg (fun x => f x * E.err x) ≤ 1 at r
  unfold avg at a l m r ⊢
  simp only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc] at a
  linarith only [a,l,m,r]
#print axioms moment
end R93
