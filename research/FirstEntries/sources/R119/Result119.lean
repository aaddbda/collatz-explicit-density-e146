module
public import Population119
public import Bridge119
public import Landing118
/- The ordinary landing reduction follows Banthia, Descent/Landings/Landing
   at 11411b5 (Apache-2.0) with the new bounds. -/
@[expose] public section
namespace R119
open Finset R118.First CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
variable {b B N : ℕ}

theorem count (hb : Odd b) (hu : ¬3 ∣ b) (hbB : b ≤ B)
    (hN : 2^865952 * B ≤ N) :
    N ≤ 2^449261 * B * (starts B b N).card := by
  apply conditional _ hb hu hbB hN
  intro v hv hl _ _
  exact population hv ((Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _
    (show 1 ≤ B from hb.pos.trans_le hbB))).trans_lt hl)

theorem first_entry (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B)
    (hN : 2 ^ (865952 : ℕ) * B ≤ N) :
    ∃ A : Finset ℕ,
      (∀ n ∈ A, N < 3 * n ∧ n < N ∧ Odd n ∧ Enters B b n) ∧
      (N : ℝ) ≤ 2 ^ (449261 : ℕ) * B * (A.card : ℝ) := by
  refine ⟨starts B b N,?_,?_⟩
  · intro n hn
    obtain ⟨hi,lo,h⟩ := mem_filter.mp hn
    exact ⟨lo,mem_range.mp hi,h⟩
  exact_mod_cast R119.count hb hu hbB hN

theorem fast_landing (_hb : b ≤ B) (hB : B < 2 * b) (hu : ¬ 3 ∣ b)
    (hn : 2 ^ (865952 : ℕ) * (22 * b) ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3 * n ∧ n < N ∧ Odd n ∧ FastAt B b n) ∧
      N ≤ 2 ^ (449261 : ℕ) * (22 * b) * A.card := by
  obtain ⟨z,k,ho,hz,hl,hh,hk,he⟩ := last_predecessor hu
  have final : FirstAt B b z (k+1) := by
    apply FirstAt.prepend _ (hB.trans_le hl)
    rw [collatz_of_odd ho, he]
    have e : FirstAt B b b 0 := ⟨rfl, fun j h => (Nat.not_lt_zero _ h).elim⟩
    simpa only [zero_add] using e.halves hB k
  obtain ⟨A,ha,hc⟩ := R119.first_entry ho hz le_rfl
    ((Nat.mul_le_mul_left (2 ^ (865952 : ℕ)) hh).trans hn)
  refine ⟨A, fun n h => ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4⟩ := ha n h
    exact ⟨h1,h2,h3, fast_join h3.pos (by clear * - hB; omega) hl
      (Nat.succ_le_succ hk) final hB
      (fast_of_entry ho h3 h4)⟩
  · have ha' : N ≤ 2 ^ (449261 : ℕ) * z * A.card := by exact_mod_cast hc
    exact ha'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 ^ (449261 : ℕ)) hh))

#print axioms R119.count
#print axioms R119.first_entry
#print axioms R119.fast_landing
end R119
end
