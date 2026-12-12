import LiftTransfer

/-! With one inverse edge even the distinguished cylinder has a missing class at level 221. -/
namespace CollatzPosDens.TwoStep
set_option exponentiation.threshold 400

theorem one_gap {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) :
    ∃ r : ℕ, r ≡ 6275 [MOD 3^8] ∧
      ∀ a ≤ 2^350, ∀ y : ℕ, 3*y+1 = 2^a*t → ¬ y ≡ r [MOD 3^221] := by
  obtain ⟨v,hv,hv',hr⟩ := exists_seedCandidate_cast_eq ht hu (2^349) 8
    ((6275:ℕ) : ResidueGroup 8)
  refine ⟨seedCandidate t v,(ZMod.natCast_eq_natCast_iff _ _ _).mp hr,?_⟩
  intro a ha y hy he
  let b := seedExponent t+2*v
  obtain ⟨h₁,h₂⟩ := seedExponent_bounds t
  rw [seedShift_eq] at h₁ h₂
  have hab : a < b := by unfold b; omega
  have hlt : b-a < 3^221 := by unfold b; omega
  have h := (he.mul_left' 3).add_right 1
  rw [hy,three_mul_seedCandidate_add_one ht hu,← pow_succ'] at h
  change 2^a*t ≡ 2^b*t [MOD 3^222] at h
  have h' : 1 ≡ 2^(b-a) [MOD 3^222] := by
    have cop : Nat.Coprime (3^222) (2^a*t) :=
      (((by decide : Nat.Coprime 3 2).pow_right _).mul_right
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hu)).pow_left _
    apply Nat.ModEq.cancel_left_of_coprime cop
    rw [mul_one,mul_right_comm,← pow_add,Nat.add_sub_of_le hab.le]
    exact h
  have h4 : 1 ≡ 4^(b-a) [MOD 3^222] := by
    have h2 := h'.pow 2
    rw [one_pow,← pow_mul,Nat.mul_comm,pow_mul] at h2
    exact h2
  have hn := Nat.sub_pos_of_lt hab
  have hp : 1 < 4^(b-a) := one_lt_pow₀ (by decide) hn.ne'
  have hd : 3^222 ∣ 4^(b-a)-1 := by
    rw [← Int.natCast_dvd_natCast,Int.ofNat_sub hp.le]
    exact Nat.ModEq.dvd h4
  have hv3 : padicValNat 3 (4^(b-a)-1) = 1+padicValNat 3 (b-a) := by
    simpa using (padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1)
      (by decide) (by decide) (by decide) (by decide) hn.ne')
  rw [padicValNat_dvd_iff_le (Nat.sub_pos_of_lt hp).ne',hv3] at hd
  have hd' : 3^221 ∣ b-a := (padicValNat_dvd_iff_le hn.ne').mpr (by omega)
  exact hlt.not_ge (Nat.le_of_dvd hn hd')

end CollatzPosDens.TwoStep
