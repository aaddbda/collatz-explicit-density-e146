import CollatzPosDens.Seed.GoodSeedExists

namespace CollatzPosDens.TwoStep

/-- A simple root modulo three lifts using the first-order shift identity. -/
theorem lift_regular (f : ℤ → ℤ) (a b r : ℤ) (hr : 0 ≤ r ∧ r < 3)
    (hf : f r % 3 = 0) (hd : (2 * a * r + b) % 3 ≠ 0)
    (shift : ∀ j h : ℤ, 3 ∣ h →
      3*h ∣ f (j+h)-f j-h*(2*a*j+b)) (n : ℕ) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 3^(n+1) ∧ j%3 = r ∧ (3:ℤ)^(n+1) ∣ f j := by
  induction n with
  | zero => exact ⟨r,hr.1,hr.2,Int.emod_eq_of_lt hr.1 hr.2,Int.dvd_of_emod_eq_zero hf⟩
  | succ n ih =>
    obtain ⟨j,hj,hj',hjr,k,hk⟩ := ih
    let p : ℤ := 3^(n+1)
    have hp : 0 < p := by unfold p; positivity
    have h3 : 3 ∣ p := by unfold p; rw [pow_succ]; exact dvd_mul_left _ _
    let d := 2*a*j+b
    have hd' : d%3 ≠ 0 := by
      unfold d
      rw [Int.add_emod, Int.mul_emod, hjr]
      rw [Int.add_emod, Int.mul_emod, Int.emod_eq_of_lt hr.1 hr.2] at hd
      exact hd
    have digit : ∃ u : ℤ, 0 ≤ u ∧ u < 3 ∧ 3 ∣ k+u*d := by
      have cases : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
      have dc : d%3 = 1 ∨ d%3 = 2 := by omega
      rcases cases with h|h|h <;> rcases dc with e|e
      all_goals first | exact ⟨0,by omega,by omega,by omega⟩
                      | exact ⟨1,by omega,by omega,by omega⟩
                      | exact ⟨2,by omega,by omega,by omega⟩
    obtain ⟨u,hu,hu',l,hl⟩ := digit
    have hpu := dvd_mul_of_dvd_left h3 u
    obtain ⟨w,hw⟩ := shift j (p*u) hpu
    rw [pow_succ 3 (n+1)]
    change j < p at hj'
    change f j = p*k at hk
    change k+u*(2*a*j+b) = 3*l at hl
    refine ⟨j+p*u,add_nonneg hj (mul_nonneg hp.le hu),?_,?_,u*w+l,?_⟩
    · change j+p*u < p*3
      nlinarith [mul_le_mul_of_nonneg_left (show u ≤ 2 by omega) hp.le]
    · rw [Int.add_emod,Int.emod_eq_zero_of_dvd hpu,add_zero,Int.emod_emod,hjr]
    · change f (j+p*u) = p*3*(u*w+l)
      linear_combination hw + hk + p*hl


end CollatzPosDens.TwoStep
