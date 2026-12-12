import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace R74
open Classical in
theorem bridge (P : ℕ → Prop) (b D K : ℕ) (hb : 0 < b) (hp : P b) (hd : 0 < D)
    (h : ∀ X : ℕ, X ≤ D * ((Ico 1 X).filter P).card + K) :
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      ∑ n ∈ Ico 1 X, (1 : ℚ) / n ≤
      (d : ℚ) * ∑ n ∈ (Ico 1 X).filter P, (1 : ℚ) / n := by
  let A := fun X => ((Ico 1 X).filter P).card
  let H := fun (X : ℕ) => ∑ n ∈ Ico 1 X, (1 : ℚ) / n
  let F := fun X => ∑ n ∈ (Ico 1 X).filter P, (1 : ℚ) / n
  let S := fun X => (D : ℚ) * A X + K - X
  have hs (X : ℕ) : 0 ≤ S X := by
    apply sub_nonneg.mpr
    exact_mod_cast h X
  have aux (X : ℕ) (hx : 1 ≤ X) : H X + S X / X ≤ D * F X + K := by
    induction X, hx using Nat.le_induction with
    | base =>
      simp [H,S,A,F]
    | succ X hx ih =>
      have xp : (0 : ℚ) < X := by exact_mod_cast hx
      have drop : S (X+1) / (↑(X+1 : ℕ) : ℚ) ≤ S (X+1) / X :=
        div_le_div_of_nonneg_left (hs _) xp (by simp)
      have step : H (X+1) + S (X+1) / X - D * F (X+1) =
          H X + S X / X - D * F X := by
        have inc : Ico 1 (X+1) = insert X (Ico 1 X) := by
          ext i; simp only [mem_Ico, mem_insert]; omega
        have hn : X ∉ Ico 1 X := by simp
        by_cases ht : P X <;>
          simp [H,S,A,F, inc, filter_insert,ht,hn] <;>
          field_simp <;> ring
      linarith
  refine ⟨D + K*b, by omega, fun N => ⟨N+b+1, by omega, ?_⟩⟩
  let X := N+b+1
  have mem : b ∈ (Ico 1 X).filter P := mem_filter.mpr ⟨mem_Ico.mpr ⟨hb,by unfold X; omega⟩,hp⟩
  have low : (1 : ℚ) / b ≤ F X :=
    single_le_sum (f := fun n : ℕ => (1 : ℚ) / n) (fun _ _ => by positivity) mem
  have bp : (0 : ℚ) < b := by exact_mod_cast hb
  have plus := mul_le_mul_of_nonneg_left ((div_le_iff₀ bp).mp low) (Nat.cast_nonneg (α := ℚ) K)
  have z : 0 ≤ S X / X := div_nonneg (hs _) (by positivity)
  change H X ≤ (↑(D+K*b : ℕ) : ℚ) * F X
  push_cast
  linarith [aux X (by unfold X; omega)]
#print axioms bridge
end R74
