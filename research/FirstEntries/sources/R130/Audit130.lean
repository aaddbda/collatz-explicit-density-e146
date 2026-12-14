module
import Hit130
import Transfer130
open Finset
-- Re-state both conclusions independently of the project event predicates.
private def C (x : ℕ) := if x % 2 = 0 then x/2 else 3*x+1
private def S (x : ℕ) := (3*x+1) / 2^padicValNat 2 (3*x+1)

example {b B N : ℕ} (h : Odd b) (hu : ¬3 ∣ b) (hb : b ≤ B)
    (hn : 2^764137*B ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3*n ∧ n < N ∧ Odd n ∧
      (∃ i : ℕ, S^[i] n = b ∧ (∀ j < i, B < S^[j] n) ∧
        (i:ℝ) ≤ 3.47606*Real.log ((n:ℝ)/B)) ∧
      (∃ k ≤ ⌊(10.42818:ℝ)*Real.log ((n:ℝ)/b)⌋₊, C^[k] n = b)) ∧
      (N:ℝ) ≤ 2^(425280:ℕ)*B*(A.card:ℝ) :=
  R130.first_entry h hu hb hn

example {b B N : ℕ} (hb : b ≤ B) (h : B < 2*b) (hu : ¬3 ∣ b)
    (hn : 2^764137*(22*b) ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3*n ∧ n < N ∧ Odd n ∧
      ∃ k : ℕ, (C^[k] n = b ∧ ∀ j < k, B < C^[j] n) ∧
      k ≤ ⌊(10.42818:ℝ)*Real.log ((n:ℝ)/b)⌋₊) ∧
      N ≤ 2^425280*(22*b)*A.card :=
  R130.fast_landing hb h hu hn

#print axioms R130.first_entry
#print axioms R130.fast_landing
open scoped Classical
example {u N : ℕ} (hu : ¬3 ∣ u) (hn : 2^764137*u ≤ N) :
    N ≤ 2^425280*u*#{n ∈ range N | N < 3*n ∧ Odd n ∧
      (∃ k ≤ ⌊(10.42818:ℝ)*Real.log ((n:ℝ)/u)⌋₊, C^[k] n = u) ∧
      (∃ i ≤ ⌊(3.47606:ℝ)*Real.log ((n:ℝ)/u)⌋₊, S^[i] n = u / 2^padicValNat 2 u)} :=
  R130.fixedTarget hu hn
#print axioms R130.fixedTarget
#print axioms R127.receivers127
#print axioms R130.rich
#print axioms R122.synchronize
#print axioms R130.Ceiling.fixed_iff_average
#print axioms R130.Ceiling.repeats_of_small_means
#print axioms R130.Descent.meet_above
#print axioms R130.Descent.first_landing
#print axioms R130.Ceiling.count_minima
#print axioms R130.Ceiling.cost_of_escape

open CollatzLocal.Narrow
-- Expand the revised clock in the same existential as the arithmetic deficit.
example : ∃ F : Finset ℕ, Deficit F 2400 9591 436682 127891454 ∧
    ∀ y ∈ F, ∀ N t : ℕ, 1024 ≤ t → t % 3^2400 = y →
      322071 ≤ Real.logb 2 ((N:ℝ)/(9/4)/t) → VisitPack N t :=
  R127.receivers127
#print axioms R130.recover
#print axioms R130.select
#print axioms CollatzLocal.Narrow.visit123
#print axioms CollatzLocal.Narrow.at_level123
