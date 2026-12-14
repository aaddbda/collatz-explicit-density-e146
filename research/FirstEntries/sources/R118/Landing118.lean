module
public import Entry118
import Mathlib.Analysis.Complex.ExponentialBounds
/- Adapted from Banthia, collatz-density-local 11411b5, Apache-2.0,
   Descent/Landings/{FirstAt,Landing}. Only the namespace, dependencies
   and two exponents have changed. -/
@[expose] public section
namespace R118.First
open CollatzPosDens CollatzPosDens.Level.FixedTime Finset
section
variable {B b n t i y z : ℕ}

def FirstAt (B b n t : ℕ) : Prop :=
  collatz^[t] n = b ∧ ∀ j < t, B < collatz^[j] n

def FastAt (B b n : ℕ) : Prop :=
  ∃ t : ℕ, FirstAt B b n t ∧ t ≤ ⌊(10.42818 : ℝ) * Real.log ((n : ℝ) / b)⌋₊

theorem FirstAt.start (h : FirstAt B b n t) (hb : b ≤ B) : b ≤ n := by
  cases t with
  | zero => exact le_of_eq h.1.symm
  | succ t => exact hb.trans (h.2 0 (Nat.succ_pos _)).le

theorem FirstAt.prepend (h : FirstAt B b (collatz n) t) (hn : B < n) :
    FirstAt B b n (t+1) := by
  refine ⟨by rw [Function.iterate_succ_apply]; exact h.1, ?_⟩
  rintro (_|j) hj
  · exact hn
  rw [Function.iterate_succ_apply]
  exact h.2 j (Nat.lt_of_succ_lt_succ hj)

theorem FirstAt.halves (h : FirstAt B b n t) (hB : B < 2 * n) (k : ℕ) :
    FirstAt B b (2 ^ k * n) (t+k) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    apply FirstAt.prepend
    · rwa [CollatzPosDens.collatz_two_mul]
    · exact hB.trans_le (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)))

theorem first_of_accel (hb : Odd b) (hn : Odd n)
    (hh : collatzAccel^[i] n = b) (hg : ∀ j < i, b < collatzAccel^[j] n) :
    ∃ t, FirstAt b b n t := by
  induction i generalizing n with
  | zero => exact ⟨0, hh, fun j h => (Nat.not_lt_zero j h).elim⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply] at hh
    obtain ⟨t, ht⟩ := ih (odd_collatzAccel n) hh fun j hj => by
      rw [← Function.iterate_succ_apply]
      exact hg (j+1) (Nat.succ_lt_succ hj)
    have h := ht.start le_rfl
    have hb' := hb.pos
    refine ⟨t + padicValNat 2 (3*n+1) + 1, FirstAt.prepend ?_ (hg 0 (Nat.succ_pos _))⟩
    have hz := ht.halves (by omega) (padicValNat 2 (3*n+1))
    rw [two_pow_mul_collatzAccel] at hz
    rw [collatz_of_odd hn]
    exact hz

theorem fast_of_entry (hb : Odd b) (hn : Odd n) (h : Enters b b n) : FastAt b b n := by
  obtain ⟨i, hi, hg, _⟩ := h.1
  obtain ⟨t, ht⟩ := first_of_accel hb hn hi hg
  obtain ⟨k, hk, he⟩ := h.2
  refine ⟨t, ht, le_trans ?_ hk⟩
  apply le_of_not_gt
  intro hlt
  exact (ht.2 k hlt).ne he.symm

theorem FirstAt.join (ha : FirstAt z z n i) (hb : FirstAt B b z t) (hz : B < z) :
    FirstAt B b n (t+i) := by
  refine ⟨by rw [Function.iterate_add_apply, ha.1, hb.1], fun j hj => ?_⟩
  rcases lt_or_ge j i with h | h
  · exact hz.trans (ha.2 j h)
  rw [← Nat.sub_add_cancel h, Function.iterate_add_apply, ha.1]
  exact hb.2 _ (by omega)

theorem FirstAt.le_step (h : FirstAt B b n t) (hb : b ≤ B)
    (h' : collatz^[i] n = b) : t ≤ i := by
  apply le_of_not_gt
  intro hi
  exact (h.2 i hi).not_ge (h'.le.trans hb)

end
section
variable {B b n z k t N : ℕ}

private theorem choose_k (hu : ¬ 3 ∣ b) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 6 ∧ (2 ^ k * b) % 3 = 1 ∧ (2 ^ k * b) % 9 ≠ 1 := by
  rcases (by omega : b % 9 = 1 ∨ b % 9 = 2 ∨ b % 9 = 4 ∨ b % 9 = 5 ∨
    b % 9 = 7 ∨ b % 9 = 8) with h | h | h | h | h | h
  · exact ⟨4, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨3, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨6, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨3, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨6, by decide, by decide, by norm_num; omega, by norm_num; omega⟩
  · exact ⟨5, by decide, by decide, by norm_num; omega, by norm_num; omega⟩

theorem last_predecessor (hu : ¬ 3 ∣ b) :
    ∃ z k : ℕ, Odd z ∧ ¬ 3 ∣ z ∧ 2 * b ≤ z ∧ z ≤ 22 * b ∧
      k ≤ 6 ∧ 3*z + 1 = 2 ^ k * b := by
  obtain ⟨k, hk, hk', he, hr⟩ := choose_k hu
  have hl : 8 * b ≤ 2 ^ k * b := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk)
  have hh : 2 ^ k * b ≤ 64 * b := Nat.mul_le_mul_right b
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk')
  have hv : (2 ^ k * b) % 2 = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hj, pow_succ', mul_assoc]
    omega
  refine ⟨2 ^ k * b / 3, k, Nat.odd_iff.mpr ?_, ?_, ?_, ?_, hk', ?_⟩ <;> omega

theorem fast_join (hn : 0 < n) (hb : 0 < b) (hz : 2 * b ≤ z)
    (hi : t ≤ 7) (hu : FirstAt B b z t) (hB : B < 2 * b) (hf : FastAt z z n) :
    FastAt B b n := by
  obtain ⟨i, h, ht⟩ := hf
  refine ⟨t + i, h.join hu (hB.trans_le hz), Nat.le_floor ?_⟩
  have hz' : 0 < z := by omega
  have hlog : 0 ≤ Real.log ((n : ℝ) / z) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast h.start le_rfl))
  have hi' := (Nat.le_floor_iff (mul_nonneg (by norm_num) hlog)).mp ht
  have hm : Real.log 2 ≤ Real.log ((z : ℝ) / b) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hz
  have he : Real.log ((n : ℝ) / b) = Real.log ((n : ℝ) / z) + Real.log ((z : ℝ) / b) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have ht' : (t : ℝ) ≤ 7 := by exact_mod_cast hi
  rw [he, Nat.cast_add]
  linarith only [ht', hi', hm, Real.log_two_gt_d9]

/-- A uniform lower count for the first ordinary visit to [1,B]. -/
theorem fast_landing (_hb : b ≤ B) (hB : B < 2 * b) (hu : ¬ 3 ∣ b)
    (hn : 2 ^ (3743553810 : ℕ) * (22 * b) ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3 * n ∧ n < N ∧ Odd n ∧ FastAt B b n) ∧
      N ≤ 2 ^ (3742996211 : ℕ) * (22 * b) * A.card := by
  obtain ⟨z,k,ho,hz,hl,hh,hk,he⟩ := last_predecessor hu
  have final : FirstAt B b z (k+1) := by
    apply FirstAt.prepend _ (hB.trans_le hl)
    rw [collatz_of_odd ho, he]
    have e : FirstAt B b b 0 := ⟨rfl, fun j h => (Nat.not_lt_zero _ h).elim⟩
    simpa only [zero_add] using e.halves hB k
  obtain ⟨A,ha,hc⟩ := first_entry ho hz le_rfl
    ((Nat.mul_le_mul_left (2 ^ (3743553810 : ℕ)) hh).trans hn)
  refine ⟨A, fun n h => ?_, ?_⟩
  · obtain ⟨h1,h2,h3,h4⟩ := ha n h
    exact ⟨h1,h2,h3, fast_join h3.pos (by clear * - hB; omega) hl
      (Nat.succ_le_succ hk) final hB
      (fast_of_entry ho h3 h4)⟩
  · have ha' : N ≤ 2 ^ (3742996211 : ℕ) * z * A.card := by exact_mod_cast hc
    exact ha'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 ^ (3742996211 : ℕ)) hh))

end
#print axioms fast_landing
end R118.First
end
