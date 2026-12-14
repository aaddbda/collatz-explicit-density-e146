module
public import Hit130
public import Transfer130
public import Tree121
public import Reverse127
public import Weighted128
@[expose] public section
namespace Release130
open Finset
def C (x : ℕ) := if x % 2 = 0 then x/2 else 3*x+1
def S (x : ℕ) := (3*x+1) / 2^padicValNat 2 (3*x+1)

theorem oddEntry {b B N : ℕ} (h : Odd b) (hu : ¬3 ∣ b) (hb : b ≤ B)
    (hn : 2^764137*B ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3*n ∧ n < N ∧ Odd n ∧
      (∃ i : ℕ, S^[i] n = b ∧ (∀ j < i, B < S^[j] n) ∧
        (i:ℝ) ≤ 3.47606*Real.log ((n:ℝ)/B)) ∧
      (∃ k ≤ ⌊(10.42818:ℝ)*Real.log ((n:ℝ)/b)⌋₊, C^[k] n = b)) ∧
      (N:ℝ) ≤ 2^(425280:ℕ)*B*(A.card:ℝ) :=
  R130.first_entry h hu hb hn

theorem ordinaryEntry {b B N : ℕ} (hb : b ≤ B) (h : B < 2*b) (hu : ¬3 ∣ b)
    (hn : 2^764137*(22*b) ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3*n ∧ n < N ∧ Odd n ∧
      ∃ k : ℕ, (C^[k] n = b ∧ ∀ j < k, B < C^[j] n) ∧
      k ≤ ⌊(10.42818:ℝ)*Real.log ((n:ℝ)/b)⌋₊) ∧
      N ≤ 2^425280*(22*b)*A.card :=
  R130.fast_landing hb h hu hn

open scoped Classical
theorem prescribedVisit {u N : ℕ} (hu : ¬3 ∣ u) (hn : 2^764137*u ≤ N) :
    N ≤ 2^425280*u*#{n ∈ range N | N < 3*n ∧ Odd n ∧
      (∃ k ≤ ⌊(10.42818:ℝ)*Real.log ((n:ℝ)/u)⌋₊, C^[k] n = u) ∧
      (∃ i ≤ ⌊(3.47606:ℝ)*Real.log ((n:ℝ)/u)⌋₊, S^[i] n = u / 2^padicValNat 2 u)} :=
  R130.fixedTarget hu hn
#print axioms oddEntry
#print axioms ordinaryEntry
#print axioms prescribedVisit
end Release130
end
