module
public import Level.Count.Comparison.MidInput
/- Adapted from Rahil Banthia, Level/Count/Comparison/MidInput,
   collatz-density-local 11411b5, Apache-2.0. Only the date-selection bound. -/
@[expose] public section
namespace CollatzLocal.Narrow.Mid
open Finset CollatzPosDens.Level.FixedTime Five Active
variable {N t : ℕ}
theorem date122 (hL : 322071 ≤ clockLevel N t) (hU : clockLevel N t < 149999998) :
    ∃ j K : ℕ, 144 ≤ j ∧ j < 253 ∧ d (j+3) ≤ K ∧ K ≤ d (j+4) ∧
      clockLevel N t + 70381 ≤ clockGamma * K ∧ clockGamma * K ≤ clockLevel N t + 70382 := by
  let L := clockLevel N t
  let K := ⌈(L+70381)/clockGamma⌉₊
  have h1 : L + 70381 ≤ clockGamma * K := by
    rw [mul_comm, ← div_le_iff₀ clockGamma_pos]
    exact Nat.le_ceil _
  have h2 : clockGamma * K ≤ L + 70382 := by
    have hp : 0 ≤ (L+70381)/clockGamma :=
      div_nonneg (by unfold L; linarith only [hL]) clockGamma_pos.le
    have hb : (K : ℝ) < (L+70381)/clockGamma + 1 := Nat.ceil_lt_add_one hp
    have hh := mul_lt_mul_of_pos_left hb clockGamma_pos
    rw [mul_add, mul_div_cancel₀ _ clockGamma_pos.ne', mul_one] at hh
    linarith only [hh, clockGamma_bounds.2]
  have hlo : d 147 ≤ K := by
    rw [end_dates.2.1]
    have hp := mul_le_mul_of_nonneg_right clockGamma_bounds.2.le (Nat.cast_nonneg K)
    unfold L at h1
    exact_mod_cast (by linarith only [h1,hL,hp] : (943393 : ℝ) ≤ K)
  have hhi : K ≤ d 256 := by
    rw [final_date]
    have hp := mul_le_mul_of_nonneg_right clockGamma_bounds.1.le (Nat.cast_nonneg K)
    unfold L at h2
    exact_mod_cast (by linarith only [h2,hU,hp] : (K : ℝ) ≤ 376402873)
  have hex : ∃ j, 144 ≤ j ∧ K ≤ d (j+4) := ⟨252, by decide, hhi⟩
  let j := Nat.find hex
  obtain ⟨hl,hu⟩ : 144 ≤ j ∧ K ≤ d (j+4) := Nat.find_spec hex
  have hj : j ≤ 252 := Nat.find_min' hex ⟨by decide, hhi⟩
  refine ⟨j,K,hl,by omega,?_,hu,h1,h2⟩
  rcases hl.eq_or_lt with he|he
  · rw [← he]
    exact hlo
  have hm := Nat.find_min hex (show j - 1 < j by omega)
  rw [show j-1+4 = j+3 by omega] at hm
  exact le_of_not_gt (fun ht => hm ⟨by omega,ht.le⟩)


#print axioms date122
end CollatzLocal.Narrow.Mid
end
