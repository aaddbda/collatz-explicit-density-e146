import TwoStepSeed


namespace CollatzPosDens.TwoStep

theorem factor {m n : ℕ} (hn : 0 < n) (h : 3 ^ m ∣ n) (hu : ¬ 3 ^ (m + 1) ∣ n) :
    ∃ c : ℕ, 4^n = 1 + 3^(m+1)*c ∧ ¬ 3 ∣ c := by
  have hp : 0 < 4^n-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hn.ne')
  have he : padicValNat 3 (4^n-1) = 1 + padicValNat 3 n := by
    simpa using (padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
      (by decide) (by decide) (by decide) (by decide) hn.ne')
  rw [padicValNat_dvd_iff_le hn.ne'] at h hu
  obtain ⟨c,hc⟩ := (padicValNat_dvd_iff_le (p := 3) (n := m+1) hp.ne').mpr (by omega)
  refine ⟨c, by omega, ?_⟩
  rintro ⟨k,hk⟩
  have hd : 3^(m+1+1) ∣ 4^n-1 := ⟨k, by rw [hc,hk,pow_succ _ (m+1), mul_assoc]⟩
  rw [padicValNat_dvd_iff_le hp.ne'] at hd
  omega

theorem reach {x z D j w M : ℕ}
    (hx : ¬ 3 ∣ x) (hz : 0 < z) (hr : z ≡ (4 ^ D) ^ j * x [MOD 3 * M]) :
    seedCandidate z w ≡ seedCandidate x (j*D+w) [MOD M] := by
  have hmod : z ≡ x [MOD 3] := by
    have h4 : 4 ≡ 1 [MOD 3] := by decide
    simpa using (hr.of_dvd (dvd_mul_right 3 M)).trans (((h4.pow D).pow j).mul_right x)
  have hz3 : ¬ 3 ∣ z := fun h => hx (Nat.modEq_zero_iff_dvd.mp
    (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have hx0 := Nat.pos_of_ne_zero (fun he : x = 0 => hx (he ▸ dvd_zero 3))
  have he : seedExponent z = seedExponent x := by unfold seedExponent; rw [show z%3 = x%3 from hmod]
  apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
  apply Nat.ModEq.add_right_cancel' 1
  rw [three_mul_seedCandidate_add_one hz hz3, three_mul_seedCandidate_add_one hx0 hx,
    he, show seedExponent x+2*(j*D+w) = seedExponent x+2*w+2*(D*j) by ring,
    pow_add 2 (seedExponent x+2*w), pow_mul 2 2 (D*j), pow_mul (2^2) D j, mul_assoc]
  exact hr.mul_left _

open Finset

/-- Sum the actual full-density fibre means over a section restricted to a cylinder. -/
theorem section_projection {q m : ℕ} [NeZero (3 ^ q)] (h : m ≤ q)
    (f : ResidueGroup m → ℕ) (hf : ∀ r, (f r : ResidueGroup m) = r)
    (S : Finset (ResidueGroup m)) (F : ResidueGroup q → ℝ) :
    (∑ y ∈ S.image f, (∑ u with residueReduction h u = (y : ResidueGroup m), F u) /
      (3:ℝ)^(q-m)) =
    (∑ u with residueReduction h u ∈ S, F u) / (3:ℝ)^(q-m) := by
  have inj : Function.Injective f := fun a b he => (hf a).symm.trans
    ((congrArg (fun y : ℕ => (y : ResidueGroup m)) he).trans (hf b))
  rw [sum_image (g := f) (fun _ _ _ _ he => inj he), ← sum_div]
  simp_rw [hf]
  rw [sum_fiberwise_eq_sum_filter]

/-- Exact affine shift of the actual seed sequence, before reduction. -/
theorem seed_stride {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) (v h : ℕ) :
    seedCandidate t (v+h) = 4^h * seedCandidate t v + (4^h-1)/3 := by
  have h₀ := three_mul_seedCandidate_add_one ht hu v
  have h₁ := three_mul_seedCandidate_add_one ht hu (v+h)
  have hp : 2^(seedExponent t + 2*(v+h))*t =
      4^h * (2^(seedExponent t + 2*v)*t) := by
    rw [show seedExponent t+2*(v+h) = 2*h+(seedExponent t+2*v) by omega,
      pow_add, pow_mul]
    ring
  rw [hp, ← h₀, mul_add, mul_one, ← mul_assoc, mul_comm (4^h) 3, mul_assoc] at h₁
  have hpos : 0 < (4:ℕ)^h := pow_pos (by decide) _
  omega


end CollatzPosDens.TwoStep
