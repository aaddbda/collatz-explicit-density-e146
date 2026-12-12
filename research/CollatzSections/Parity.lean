import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! A cost obstruction for paths of a common depth. -/

open Finset

def walk (t y d e : ℕ) : Prop :=
  ∃ x a : ℕ → ℕ, x 0 = t ∧ x d = y ∧ (∑ i ∈ range d, a i) = e ∧
    ∀ i < d, 0 < a i ∧ 3*x (i+1)+1 = 2^(a i)*x i

namespace ParityBound

inductive Trace : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (t : ℕ) : Trace t t 0 0
  | step {t x y d a e : ℕ} (ha : 0 < a) (hx : 3*x+1 = 2^a*t) (h : Trace x y d e) :
      Trace t y (d+1) (a+e)

theorem trace {t y d e : ℕ} (h : walk t y d e) : Trace t y d e := by
  induction d generalizing t e with
  | zero =>
    obtain ⟨x,a,hx,hy,hs,-⟩ := h
    rw [sum_range_zero] at hs
    rw [← hx, ← hy, ← hs]
    exact .nil _
  | succ d ih =>
    obtain ⟨x,a,hx,hy,hs,hg⟩ := h
    rw [sum_range_succ', add_comm] at hs
    rw [← hs, ← hx]
    exact .step (hg 0 (by omega)).1 (hg 0 (by omega)).2
      (ih ⟨fun i => x (i+1), fun i => a (i+1), rfl, hy, rfl,
        fun i hi => hg (i+1) (by omega)⟩)

private theorem small {a x t : ℕ} (ha : 0 < a) (hu : a ≤ 2)
    (hx : 3 * x + 1 = 2 ^ a * t) : x = (if t % 3 = 2 then 2 * t else 4 * t) / 3 := by
  rcases (show a = 1 ∨ a = 2 by omega) with rfl | rfl <;> simp only [Nat.reducePow] at hx <;>
    split <;> omega

/-- Pascal recursion. The first exponent is either the unique short choice,
or can be reduced by two at the expense of multiplying the input by four. -/
theorem count (n d t : ℕ) : ∃ s : Finset ℕ, s.card ≤ n.choose d ∧
    ∀ y e, Trace t y d e → e+d ≤ 2*n+1 → y ∈ s := by
  induction n generalizing d t with
  | zero =>
    cases d with
    | zero =>
      refine ⟨{t}, by simp, ?_⟩
      intro y e p _
      cases p
      simp
    | succ d =>
      refine ⟨∅, by simp, ?_⟩
      intro y e p hb
      cases p with
      | step ha _ _ => omega
  | succ n ih =>
    cases d with
    | zero =>
      refine ⟨{t}, by simp, ?_⟩
      intro y e p _
      cases p
      simp
    | succ d =>
      obtain ⟨s,hs,fs⟩ := ih d ((if t%3 = 2 then 2*t else 4*t)/3)
      obtain ⟨u,hu,fu⟩ := ih (d+1) (4*t)
      refine ⟨s ∪ u, ?_, ?_⟩
      · rw [Nat.choose_succ_succ]
        exact (card_union_le _ _).trans (Nat.add_le_add hs hu)
      intro y e p hb
      cases p with
      | @step _ x _ _ a b ha hx h =>
        by_cases h2 : a ≤ 2
        · rw [small ha h2 hx] at h
          exact mem_union_left _ (fs y b h (by omega))
        · have hr : 3*x+1 = 2^(a-2)*(4*t) := by
            rw [← mul_assoc, show (4 : ℕ) = 2^2 by decide, ← pow_add,
              Nat.sub_add_cancel (by omega)]
            exact hx
          exact mem_union_right _ (fu y _ (.step (by omega) hr h) (by omega))

end ParityBound

theorem parity_obstruction {t m d B : ℕ}
    (h : ∀ r : ℕ, ∃ y e : ℕ, y ≡ r [MOD 3^m] ∧ e ≤ B ∧ walk t y d e) :
    3^m ≤ Nat.choose ((B+d)/2) d := by
  obtain ⟨s,hs,fs⟩ := ParityBound.count ((B+d)/2) d t
  have sub : range (3^m) ⊆ s.image (fun y => y % 3^m) := by
    intro r hr
    obtain ⟨y,e,hy,he,p⟩ := h r
    exact mem_image.mpr ⟨y,fs y e (ParityBound.trace p) (by omega),
      Eq.trans hy (Nat.mod_eq_of_lt (mem_range.mp hr))⟩
  rw [← card_range (3^m)]
  exact (card_le_card sub).trans (card_image_le.trans hs)
