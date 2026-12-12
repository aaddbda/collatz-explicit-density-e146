import Records

namespace CollatzPosDens.TwoStep.Cascade

theorem reduceLevel {m n t j B : ℕ} (h : Covers t j m B) (hn : n ≤ m) :
    Covers t j n B := by
  intro r
  obtain ⟨y,e,hy,he,p⟩ := h r
  exact ⟨y,e,hy.of_dvd (pow_dvd_pow _ hn),he,p⟩

/-- Double the missing precision in the recursive call, so the number of
pairs grows only logarithmically in the number of ternary digits. -/
private theorem uniform_aux (D : ℕ) (hD : 10 ≤ D)
    (b : ℕ) (hb : 1 ≤ b) (hb' : b + 10 ≤ D) :
    ∃ j : ℕ, b*2^j ≤ 2*(D-10) ∧ ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → Covers t j (2*D-6-b) (24*3^D) := by
  induction D, hD using Nat.le_induction generalizing b with
  | base => omega
  | succ D hD ih =>
    by_cases h : 2*(D+1)-6-b ≤ 3*((D+1)/2)+1
    · refine ⟨1,by rw [pow_one,mul_comm]; omega,fun t ht hu => ?_⟩
      have hs := start ht hu ((D+1)/2) (by omega)
      have bound : sectionBound ((D+1)/2) ≤ 24*3^(D+1) := by
        unfold sectionBound
        have h₁ := Nat.pow_le_pow_right (by decide : 0 < 3) (show (D+1)/2 ≤ D+1 by omega)
        have h₂ := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2*((D+1)/2) ≤ D+1 by omega)
        have h₃ := Nat.pow_le_pow_right (by decide : 0 < 3) (show 11 ≤ D+1 by omega)
        omega
      exact relax (reduceLevel hs h) bound
    obtain ⟨j,hj,hc⟩ := ih (2*b) (by omega) (by omega)
    refine ⟨j+1,?_,fun t ht hu => ?_⟩
    · rw [pow_succ',← mul_assoc,mul_comm b 2]
      omega
    have h' := advance (hc t ht hu) (D-4-b) (4+b) (by omega) (by omega) (by omega)
    rw [show 2*(D-4-b)+(4+b) = 2*(D+1)-6-b by omega] at h'
    apply relax h'
    unfold cost
    have lo : 3^10 ≤ (3:ℕ)^D := Nat.pow_le_pow_right (by decide) hD
    have hi : (3:ℕ)^(D-4-b) ≤ 3^D := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 4+b+1+(D-4-b) = D+1 by omega,pow_succ]
    omega

theorem uniformFast (m : ℕ) (hm : 15 ≤ m) :
    ∃ j : ℕ, 2^j ≤ m ∧ ∀ t : ℕ, 0 < t → ¬ 3 ∣ t → Covers t j m (24*3^((m+8)/2)) := by
  obtain ⟨j,hj,h⟩ := uniform_aux ((m+8)/2) (by omega) 1 le_rfl (by omega)
  rw [one_mul] at hj
  exact ⟨j,by omega,fun t ht hu => reduceLevel (h t ht hu) (by omega)⟩

end CollatzPosDens.TwoStep.Cascade
