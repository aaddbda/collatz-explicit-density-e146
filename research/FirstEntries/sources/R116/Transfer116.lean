module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Dynamics.FixedPoints.Basic

/-! Two finite deductions for synchronization. No Collatz routing hypothesis is proved here. -/
@[expose] public section
namespace SynchronizedPaths
open Finset

/-- A hitting theorem against arbitrary large sets bounds the entire missed set. -/
theorem missed {α : Type*} [DecidableEq α] (S : Finset α) (R : α → Prop)
    [DecidablePred R] (b k : ℕ)
    (hit : ∀ A : Finset α, b ≤ k * A.card → ∃ a ∈ A, R a) :
    k * (S.filter (fun a => ¬ R a)).card < b := by
  by_contra! h
  obtain ⟨a, ha, hr⟩ := hit _ h
  exact (mem_filter.mp ha).2 hr

/-- A forward orbit can visit at most one member of a fixed-depth fibre
over a nonperiodic target. -/
theorem separated {α : Type*} (T : α → α) {v : α}
    (simple : ∀ d : ℕ, 0 < d → T^[d] v ≠ v)
    {e i j : ℕ} {x y z : α} (hx : T^[e] x = v) (hy : T^[e] y = v)
    (hi : T^[i] z = x) (hj : T^[j] z = y) : x = y := by
  have uniq : ∀ a b : ℕ, T^[a] z = v → T^[b] z = v → b ≤ a := by
    intro a b ha hb
    by_contra! h
    apply simple (b-a) (by omega)
    calc
      T^[b-a] v = T^[b-a] (T^[a] z) := congrArg _ ha.symm
      _ = T^[b-a+a] z := (Function.iterate_add_apply T _ _ _).symm
      _ = v := by rwa [Nat.sub_add_cancel h.le]
  have h1 : T^[e+i] z = v := by rw [Function.iterate_add_apply, hi, hx]
  have h2 : T^[e+j] z = v := by rw [Function.iterate_add_apply, hj, hy]
  have eq : i = j := Nat.add_left_cancel (Nat.le_antisymm (uniq _ _ h2 h1) (uniq _ _ h1 h2))
  exact hi.symm.trans (eq.symm ▸ hj)

#print axioms missed
#print axioms separated

/-- Removing the missed elements preserves a requested lower bound. -/
theorem many {α : Type*} [DecidableEq α] (S : Finset α) (R : α → Prop)
    [DecidablePred R] (b k m : ℕ)
    (hit : ∀ A : Finset α, b ≤ k * A.card → ∃ a ∈ A, R a)
    (budget : b + k * m ≤ k * S.card) :
    m < (S.filter R).card := by
  have hm := missed S R b k hit
  have h := Finset.card_filter_add_card_filter_not (s := S) R
  rw [← h, Nat.mul_add] at budget
  by_contra! he
  have := Nat.mul_le_mul_left k he
  omega

/-- Every fixed-time fibre over a nonperiodic target gives disjoint
families of earlier starts. The map may be any deterministic map. -/
theorem sum_bound {α : Type*} [DecidableEq α] (T : α → α) {v : α}
    (simple : ∀ d : ℕ, 0 < d → T^[d] v ≠ v)
    (A U : Finset α) (B : α → Finset α) (e n c : ℕ)
    (sync : ∀ x ∈ A, T^[e] x = v)
    (sub : ∀ x ∈ A, B x ⊆ U)
    (reach : ∀ x ∈ A, ∀ z ∈ B x, ∃ i : ℕ, T^[i] z = x)
    (size : ∀ x ∈ A, n ≤ c * (B x).card) :
    A.card * n ≤ c * U.card := by
  have dis : (A : Set α).PairwiseDisjoint B := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro z hzx hzy
    obtain ⟨i,hi⟩ := reach x hx z hzx
    obtain ⟨j,hj⟩ := reach y hy z hzy
    exact ne (separated T simple (sync x hx) (sync y hy) hi hj)
  have incl : A.biUnion B ⊆ U := by
    intro z hz
    obtain ⟨x, hx, h⟩ := mem_biUnion.mp hz
    exact sub x hx h
  calc
    _ = ∑ _x ∈ A, n := by simp
    _ ≤ ∑ x ∈ A, c * (B x).card := Finset.sum_le_sum size
    _ = c * (A.biUnion B).card := by rw [Finset.card_biUnion dis, Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card incl)

#print axioms many
#print axioms sum_bound

/-- Combine the hitting and orbit arguments. R is reachability of a label.
The chosen representatives must be injective on the reached part of S. -/
theorem transfer {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (R : α → Prop) [DecidablePred R] (b k m : ℕ)
    (hit : ∀ A : Finset α, b ≤ k * A.card → ∃ a ∈ A, R a)
    (budget : b + k * m ≤ k * S.card)
    (T : β → β) {v : β} (simple : ∀ d : ℕ, 0 < d → T^[d] v ≠ v)
    (f : α → β) (U : Finset β) (B : β → Finset β) (e n c : ℕ)
    (inj : Set.InjOn f ↑(S.filter R))
    (sync : ∀ a ∈ S.filter R, T^[e] (f a) = v)
    (sub : ∀ a ∈ S.filter R, B (f a) ⊆ U)
    (reach : ∀ a ∈ S.filter R, ∀ z ∈ B (f a), ∃ i : ℕ, T^[i] z = f a)
    (size : ∀ a ∈ S.filter R, n ≤ c * (B (f a)).card) :
    (m + 1) * n ≤ c * U.card := by
  let A := (S.filter R).image f
  have ha : m + 1 ≤ A.card := by
    unfold A
    rw [card_image_of_injOn inj]
    exact many S R b k m hit budget
  apply (Nat.mul_le_mul_right n ha).trans
  apply sum_bound T simple A U B e n c
  all_goals
    intro x hx
    obtain ⟨a, ha', rfl⟩ := mem_image.mp hx
    first | exact sync a ha' | exact sub a ha' | exact reach a ha' | exact size a ha'

#print axioms transfer
end SynchronizedPaths
end
