import OneClock
import LiftTransfer

/-! A single inverse edge under exactly the same exponent budget. -/
namespace CollatzPosDens.TwoStep
open Finset
noncomputable section
set_option exponentiation.threshold 600

private theorem odd_cap {y : ℕ} (ho : Odd y) : pullbackDensity y ≤ (2:ℝ)^113 := by
  have h := finsum_weight_mul_abs_le_Hhist (t := (y:ℤ)) (by exact_mod_cast ho)
    (by exact_mod_cast ho.pos) (le_refl generationThreshold)
    (q := level generationThreshold) (by rw [level_def]; omega)
    (Set.Subset.refl _) (refDensity _)
  simp only [abs_of_nonneg (refDensity_nonneg _ _),residueAvg_refDensity,mul_one] at h
  have he := weightedCentralSum_eq_pullbackDensity (y:ℤ)
  rw [Int.cast_natCast,Int.cast_natCast] at he
  rw [← he]
  simp only [Int.cast_natCast] at h
  refine h.trans ?_
  rw [Hhist_cast,growthRatio_cast,generationThreshold_def]
  have h₁ : (9853:ℝ)^(5/2:ℝ) ≤ 9853^2*100 := by
    rw [show (5/2:ℝ) = (2:ℕ) + 1/2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr (by norm_num)) (by positivity)
  have h₂ : (101/100:ℝ)^((9853:ℝ)/2) ≤ (1645/1000)^98*(131/100) := by
    calc
      _ ≤ (101/100:ℝ)^((4927:ℕ):ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((101/100:ℝ)^50)^98*(101/100:ℝ)^27 := by
        rw [Real.rpow_natCast,← pow_mul,← pow_add]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _)
        (by norm_num) (by positivity) (by positivity)
  push_cast
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂
    (by positivity) (by positivity)).trans (by norm_num)

def Short (u y : ℕ) : Prop := 0 < u ∧ ¬ 3 ∣ u ∧ ∃ v < 3^220, seedCandidate u v = y

theorem short_cap {u y : ℕ} (hy : Short u y) : pullbackDensity y ≤ (2:ℝ)^113 := by
  obtain ⟨hu,h3,v,_,rfl⟩ := hy
  apply odd_cap
  have h := three_mul_seedCandidate_add_one hu h3 v
  have hk := (seedExponent_bounds u).1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (by omega : seedExponent u + 2*v ≠ 0)
  rw [hk,pow_succ',mul_assoc] at h
  rw [Nat.odd_iff]
  omega

private theorem idx {i : ℕ} (hi : i < 3 ^ 220) : i < 2 * 3 ^ conductor := by
    have step {q : ℕ} (h : 220 ≤ q) : i < 2 * 3^q :=
      hi.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 3) h).trans
        (Nat.le_mul_of_pos_left _ (by decide)))
    exact step (le_trans (by decide) three_hundred_fifty_two_le_conductor)

private theorem bnd (k B Y T : ℕ) (hk : k ≤ B) (h : 3 * Y + 1 = 2 ^ k * T) : Y < 2 ^ B * T := by
  have hle := Nat.mul_le_mul_right T (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [← h] at hle
  omega

private theorem in_budget (u i : ℕ) (hi : i < 3 ^ 220) : seedExponent u + 2 * i ≤ 2 ^ 350 := by
  have he := (seedExponent_bounds u).2
  rw [seedShift_eq] at he
  omega

private theorem sel {u : ℕ} (hu : 0 < u) (h3 : ¬ 3 ∣ u) (B : ℕ)
    (hbgt : 2 ^ 350 ≤ B) (i : ℕ) (hi : i < 3 ^ 220)
    (ha : cutoff < pullbackDensity (seedCandidate u i))
      (hn : ¬ SyrPeriodic (seedCandidate u i)) : ∃ M, GoodSeed u M ∧ M < 2^B*u := by
    exact ⟨seedCandidate u i, goodSeed_seedCandidate hu h3 (idx hi) ha rfl hn,
      bnd _ B _ _ ((in_budget u i hi).trans hbgt) (three_mul_seedCandidate_add_one hu h3 i)⟩

theorem short_hit {u y z : ℕ} (hy : Short u y) (hz : Short u z) (ne : y ≠ z)
    (ay : cutoff < pullbackDensity y) (az : cutoff < pullbackDensity z) :
    densityFor u := by
  obtain ⟨hu,h3,v,hv,rfl⟩ := hy
  obtain ⟨_,_,w,hw,rfl⟩ := hz
  have sel' (i : ℕ) (hi : i < 3^220) (ha : cutoff < pullbackDensity (seedCandidate u i))
      (hn : ¬ SyrPeriodic (seedCandidate u i)) : densityFor u := by
    intro N
    have h := endpoint_one hu (sel hu h3 _ le_rfl i hi ha hn) N
    rwa [targetExp_cast] at h
  by_cases hp : SyrPeriodic (seedCandidate u v)
  · exact sel' w hw az (fun h => ne (hp.eq_of_collatzAccel_eq h (by
      rw [collatzAccel_seedCandidate hu h3,collatzAccel_seedCandidate hu h3])))
  exact sel' v hv ay hp

theorem one_221 {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) : liftResult 220 1 t (2^119) := by
  choose v hv using fun r : ResidueGroup 220 => exists_seedCandidate_cast_eq ht hu 0 220 r
  let f := fun r => seedCandidate t (v r)
  have hf (r : ResidueGroup 220) : (f r : ResidueGroup 220) = r := (hv r).2.2
  let e := fun y : ℕ => seedExponent t+2*v (y : ResidueGroup 220)
  apply section_transfer (by decide) (le_trans (by decide) three_hundred_fifty_two_le_conductor)
    f hf e Short _ (fun _ _ h => short_cap h) (fun _ _ _ => short_hit)
  · rw [cutoff,tailMargin_cast,centralSumMargin_cast]
    norm_num
  intro r l
  let u := t+3^(220+1)*l
  have he : u ≡ t [MOD 3] := by
    unfold u
    rw [pow_succ',mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  have h3 : ¬ 3 ∣ u := fun h => hu (Nat.modEq_zero_iff_dvd.mp
    (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have hu' : 0 < u := by unfold u; positivity
  refine ⟨hu',h3,v r,by have := (hv r).2.1; omega,?_⟩
  have hx : seedExponent u = seedExponent t := by
    unfold seedExponent
    rw [show u % 3 = t % 3 from he]
  change seedCandidate u (v r) = _
  unfold e
  rw [hf]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  apply Nat.add_right_cancel (m:=1)
  rw [three_mul_seedCandidate_add_one hu' h3,hx]
  unfold endpoint f u
  rw [mul_add 3,add_right_comm,three_mul_seedCandidate_add_one ht hu,pow_succ']
  ring

end
end CollatzPosDens.TwoStep
