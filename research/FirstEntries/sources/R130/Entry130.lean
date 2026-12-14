module
public import Bridge130
public import Landing118
/- Relative trace cost adapted from Rahil Banthia, Level/Count/Tree/Height,
   collatz-density-local 11411b5 (Apache-2.0). -/
@[expose] public section
namespace R130
open R119
open FourRoute R118 R118.Safe R118.First CollatzLocal.Five CollatzLocal.Narrow
open Finset CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1600000
variable {u B v x t r E j e d a N : ℕ} {F : Finset ℕ}

theorem conditional (tree : ∀ w : ℕ, w%3=2 → 6*(2^1571*B)<w →
    w ≤ 2^1578*B → ¬TPeriodic w → R130.Rich w)
    (ho : Odd u) (h3 : ¬3 ∣ u) (hb : u ≤ B) (hN : 2^764137*B ≤ N) :
    N ≤ 2^425280*B*(starts B u N).card := by
  classical
  have l := Nat.le_mul_of_pos_left B (Nat.two_pow_pos 1571)
  obtain ⟨z,d,a,p,hd,up,hs,nd,low,g⟩ := First.anchor ho.pos h3 (hb.trans l)
  have aux : ∃ v b, Trace u v d b ∧ Guard B v d ∧ ¬ TPeriodic v ∧ v%3=2 ∧
      6*(2^1571*B)<v ∧ v ≤ 2^1578*B := by
    have gp : Guard B z d := fun i hi => l.trans_lt (g i hi)
    have u2 : 2*z ≤ 2^1578*B := by
      rw [show 1578=7+1571 by decide,pow_add,mul_assoc]
      exact (Nat.mul_le_mul_left 2 up).trans (by rw [←mul_assoc]; exact le_rfl)
    have lo : 6*(2^1571*B)<z := (Nat.mul_le_mul_left 6 (Nat.le_succ _)).trans_lt low
    by_cases hz : z%3=2
    · exact ⟨z,a,p,gp,hs,hz,lo,(by omega : z ≤ 2*z).trans u2⟩
    have dbl : Trace z (2*z) 0 1 := (Trace.refl p.pos).doubles 1
    refine ⟨2*z,a+1,p.doubles 1,Safe.join dbl gp (fun _ h => by omega),?_,
      by clear * - nd hz; omega,lo.trans_le (by omega),u2⟩
    rintro ⟨i,hi,h⟩
    apply hs
    refine ⟨i,hi,?_⟩
    conv_lhs => rw [← tmap_two_mul z]
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',h,tmap_two_mul]
  obtain ⟨v,b,p',gp,s,hv,lo,hu⟩ := aux
  obtain ⟨F,A,j,e,offers,hj,card,good⟩ := R130.select (ho.pos.trans_le hb) lo hu
    (tree v hv lo hu s)
  have fam := fun x hx => R130.batch ho hb p' hd gp s hN offers hj (good x hx).1
    (good x hx).2.1 (good x hx).2.2.1 (good x hx).2.2.2.1 (good x hx).2.2.2.2
  choose! C c using fam
  have sn : ∀ i : ℕ, 0 < i → tmap^[i] v ≠ v := fun i hi eq => s ⟨i,hi,eq⟩
  have sum := SynchronizedPaths.sum_bound tmap sn A (starts B u N) C e N
    (2^266*(2^442064*B)) (fun x hx => trace_leads (good x hx).1)
    (fun x hx => (c x hx).2.1) (fun x hx => (c x hx).2.2) (fun x hx => (c x hx).1)
  exact R118.cancel (b:=442064) (k:=266) (l:=17050) (by decide)
    ((Nat.mul_le_mul_right N card).trans sum)

open R118.First CollatzPosDens
open scoped Classical
variable {b : ℕ}
theorem count (hb : Odd b) (hu : ¬3 ∣ b) (hbB : b ≤ B)
    (hN : 2^764137 * B ≤ N) :
    N ≤ 2^425280 * B * (starts B b N).card := by
  apply R130.conditional _ hb hu hbB hN
  intro v hv hl _ _
  exact R130.rich hv ((Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left _
    (show 1 ≤ B from hb.pos.trans_le hbB))).trans_lt hl)

theorem first_entry (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B)
    (hN : 2 ^ (764137 : ℕ) * B ≤ N) :
    ∃ A : Finset ℕ,
      (∀ n ∈ A, N < 3 * n ∧ n < N ∧ Odd n ∧ Enters B b n) ∧
      (N : ℝ) ≤ 2 ^ (425280 : ℕ) * B * (A.card : ℝ) := by
  refine ⟨starts B b N,?_,?_⟩
  · intro n hn
    obtain ⟨hi,lo,h⟩ := mem_filter.mp hn
    exact ⟨lo,mem_range.mp hi,h⟩
  exact_mod_cast R130.count hb hu hbB hN

theorem fast_landing (_hb : b ≤ B) (hB : B < 2 * b) (hu : ¬ 3 ∣ b)
    (hn : 2 ^ (764137 : ℕ) * (22 * b) ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3 * n ∧ n < N ∧ Odd n ∧ FastAt B b n) ∧
      N ≤ 2 ^ (425280 : ℕ) * (22 * b) * A.card := by
  obtain ⟨z,k,ho,hz,hl,hh,hk,he⟩ := last_predecessor hu
  have final : FirstAt B b z (k+1) := by
    apply FirstAt.prepend _ (hB.trans_le hl)
    rw [collatz_of_odd ho, he]
    have e : FirstAt B b b 0 := ⟨rfl, fun j h => (Nat.not_lt_zero _ h).elim⟩
    simpa only [zero_add] using e.halves hB k
  obtain ⟨A,ha,hc⟩ := R130.first_entry ho hz le_rfl
    ((Nat.mul_le_mul_left (2 ^ (764137 : ℕ)) hh).trans hn)
  refine ⟨A, fun n h => ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4⟩ := ha n h
    exact ⟨h1,h2,h3, fast_join h3.pos (by clear * - hB; omega) hl
      (Nat.succ_le_succ hk) final hB
      (fast_of_entry ho h3 h4)⟩
  · have ha' : N ≤ 2 ^ (425280 : ℕ) * z * A.card := by exact_mod_cast hc
    exact ha'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 ^ (425280 : ℕ)) hh))

#print axioms R130.count
#print axioms R130.first_entry
#print axioms R130.fast_landing
end R130
end
