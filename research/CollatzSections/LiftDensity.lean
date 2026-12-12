/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
-- Modified for explicit path budgets and counting on the public c2e1f71 baseline.
import LiftClock

namespace CollatzPosDens.TwoStep
open Real Finset
noncomputable section
set_option exponentiation.threshold 400

@[irreducible] def doubleDen : ℕ := tower 2 353
theorem double_tower : doubleDen = tower 2 353 := by unfold doubleDen; rfl
theorem tower_two_eq (n : ℕ) : tower 2 n = 2^(2^n) := rfl
theorem double_eq : doubleDen = 2^(2^353) := double_tower.trans (tower_two_eq 353)
theorem double_pos : 0 < doubleDen := by rw [double_tower]; exact tower_succ_pos 1 353

theorem factors : ∃ P : ℕ, 1 ≤ P ∧ (32 : ℝ) * 2 ^ covExp * P ≤ (doubleDen : ℝ) ∧
    (2 : ℝ) ^ 212 * (P : ℝ) ^ 3 ≤ (doubleDen : ℝ) ∧ P = 2^(2^350) := by
  have aux (a b c : ℕ) (h : 5+b+a ≤ c) (h' : 212+a*3 ≤ c) :
      ∃ P : ℕ, 1 ≤ P ∧ (32 : ℝ) * 2 ^ b * P ≤ ((2^c : ℕ) : ℝ) ∧
        (2 : ℝ) ^ 212 * (P : ℝ) ^ 3 ≤ ((2^c : ℕ) : ℝ) ∧ P = 2^a := by
    refine ⟨2^a,Nat.two_pow_pos _,?_,?_,rfl⟩
    · push_cast
      rw [show (32:ℝ) = 2^5 by norm_num,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) h
    · push_cast
      rw [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) h'
  rw [double_eq,covExp_def]
  exact aux (2^350) (2^352) (2^353) (by decide) (by decide)

theorem div_rpow_mul_doubleDen_le_ncard_reach {t : ℕ} (ht : 0 < t) (seed : HasSeed t)
    {X : ℝ} (hX : (doubleDen : ℝ) * t ≤ X) :
    X / ((t : ℝ) ^ (targetExp : ℝ) * doubleDen) ≤
      ({n : ℕ | 1 ≤ n ∧ (n : ℝ) < X ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)}.ncard : ℝ) := by
  obtain ⟨P, hP1, hD1R, hD2R, hseed⟩ := factors
  obtain ⟨M,hp,ho,hn,hl,hu,hw⟩ := seed
  have hM : SeedData t M := ⟨hp,ho,hn,hl,hu,hw⟩
  clear hp ho hn hl hu hw
  have h16 : targetFloor ≤ M := by
    have hlow := hM.lower
    rw [seedShift_def] at hlow
    rw [targetFloor_def]
    generalize scale 0 = b at hlow ⊢
    have h2 : 16 ^ b = 2 ^ (4 * b) := by rw [pow_mul]; norm_num
    rw [h2]
    exact (Nat.le_mul_of_pos_right _ ht).trans hlow.le
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM.pos
  have hupper : M < P * t := by rw [hseed]; exact hM.upper
  clear hseed
  have hupperR : (M : ℝ) < P * t := by exact_mod_cast hupper
  have hP1R : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hC : (0 : ℝ) ≤ 2 ^ covExp := by positivity
  generalize (doubleDen : ℝ) = D at hX hD1R hD2R ⊢
  set Z : ℝ := X / 32 with hZdef
  have hZge : (2 : ℝ) ^ covExp * (M : ℝ) ≤ Z := by
    rw [hZdef, le_div_iff₀ (by norm_num)]
    generalize (2 : ℝ) ^ covExp = C at hD1R hC ⊢
    calc C * M * 32 ≤ C * (P * t) * 32 := by gcongr
      _ = (32 * C * P) * t := by ring
      _ ≤ D * t := by gcongr
      _ ≤ X := hX
  have hX0 : 0 < X := by
    have h32 : (32 : ℝ) ≤ 32 * 2 ^ covExp * P := by
      have hC1 : (1 : ℝ) ≤ 2 ^ covExp := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ covExp = C at hC1 ⊢
      nlinarith
    nlinarith
  obtain ⟨j, hj, hZ⟩ := exists_isAdmissibleScale_of_goodSeed hM.odd h16 hZge
  have hZpos : 0 < Z := hZ.pos
  set S := sources j Z (M : ℚ) with hSdef
  have hU := lt_unweightedMass_of_goodSeed hM.odd h16 hM.not_syrPeriodic
    hM.lt_weightedCentralSum hj hZ
  have hch := mul_unweightedMass_le_of_odd hM.odd h16 hM.not_syrPeriodic hZ
  have hcount : X / ((t : ℝ) ^ (targetExp : ℝ) * D) ≤ (S.ncard : ℝ) := by
    have hκ : (targetExp : ℝ) = 25 / 11 := targetExp_cast
    set κ : ℝ := (targetExp : ℝ) with hκdef
    set e : ℝ := (M : ℝ) ^ (-κ) with he
    have hsplit : (M : ℝ) ^ (1 - κ) = M * e := by
      rw [he, sub_eq_add_neg, rpow_add hMpos, rpow_one]
    rw [hsplit] at hU
    have h1 : M * ((2 : ℝ) ^ (-(countExp : ℤ)) * e * Z) ≤ M * (S.ncard : ℝ) := by
      calc M * ((2 : ℝ) ^ (-(countExp : ℤ)) * e * Z)
          = Z * ((2 : ℝ) ^ (-(countExp : ℤ)) * (M * e)) := by ring
        _ ≤ Z * unweightedMass j Z M := mul_le_mul_of_nonneg_left hU.le hZpos.le
        _ ≤ M * S.ncard := hch
    have h2 : (2 : ℝ) ^ (-(countExp : ℤ)) * e * Z ≤ S.ncard := le_of_mul_le_mul_left h1 hMpos
    rw [countExp_def] at h2
    have hPt : (0 : ℝ) < P * t := by positivity
    set A : ℝ := ((P : ℝ) * t) ^ κ with hAdef
    have hA : 0 < A := rpow_pos_of_pos hPt _
    have hAe : A⁻¹ ≤ e := by
      rw [hAdef, ← rpow_neg hPt.le]
      exact rpow_le_rpow_of_nonpos hMpos hupperR.le (by rw [hκ]; norm_num)
    have hPκ : (P : ℝ) ^ κ ≤ (P : ℝ) ^ (3 : ℕ) := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hP1R (by rw [hκ]; norm_num)
    have htκ : 0 ≤ (t : ℝ) ^ κ := by positivity
    have hden : (2 : ℝ) ^ 212 * A ≤ (t : ℝ) ^ κ * D := by
      rw [hAdef, mul_rpow (by positivity) (by positivity)]
      calc (2 : ℝ) ^ 212 * ((P : ℝ) ^ κ * (t : ℝ) ^ κ)
          ≤ (2 : ℝ) ^ 212 * ((P : ℝ) ^ 3 * (t : ℝ) ^ κ) := by gcongr
        _ = (t : ℝ) ^ κ * ((2 : ℝ) ^ 212 * (P : ℝ) ^ 3) := by ring
        _ ≤ (t : ℝ) ^ κ * D := by gcongr
    calc X / ((t : ℝ) ^ κ * D) ≤ X / ((2 : ℝ) ^ 212 * A) :=
          div_le_div_of_nonneg_left hX0.le (by positivity) hden
      _ = (2 : ℝ) ^ (-((207 : ℕ) : ℤ)) * A⁻¹ * Z := by
          rw [hZdef, zpow_neg, zpow_natCast]
          field_simp
          ring
      _ ≤ (2 : ℝ) ^ (-((207 : ℕ) : ℤ)) * e * Z := by gcongr
      _ ≤ S.ncard := h2
  have hwin : ∀ x ∈ S, Z ≤ (x : ℝ) ∧ (x : ℝ) < 32 * Z := fun x hx => by
    have := sources_subset_Ico_of_odd (t := (M : ℤ)) (by exact_mod_cast hM.odd)
      (by exact_mod_cast h16) (by simpa only [Int.cast_natCast] using hZ)
      ⟨x, by simpa only [Int.cast_natCast] using hx, rfl⟩
    exact this
  have hsub : Int.toNat '' S ⊆ {n : ℕ | 1 ≤ n ∧ (n : ℝ) < X ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)} := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hlo, hhi⟩ := hwin x hx
    obtain ⟨hxpos, hxodd⟩ := hM.srcOdd hx
    have hx' : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hxpos.le
    have hcast : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
      rw [← Int.cast_natCast, hx']
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hcast, hZdef] at *; linarith
    · rw [← hx'] at hxodd; exact_mod_cast hxodd
    · rw [hcast]; exact ordinary_two hM ht hj hx
    · rw [hcast]; exact accel_two ht hM hj hx
  have hinj : Set.InjOn Int.toNat S := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := (hM.srcOdd ha).1.le
    have hb0 : 0 ≤ b := (hM.srcOdd hb).1.le
    simpa [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0] using
      congrArg (fun k : ℕ => (k : ℤ)) hab
  have hfin : {n : ℕ | 1 ≤ n ∧ (n : ℝ) < X ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)}.Finite := by
    refine (Set.finite_Iio ⌈X⌉₊).subset fun k hk => ?_
    exact Set.mem_Iio.2 (Nat.lt_ceil.2 hk.2.1)
  rw [← hinj.ncard_image] at hcount
  exact hcount.trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin)

theorem endpoint_of_seed {t : ℕ} (ht0 : 0 < t) (seed : HasSeed t) (N : ℕ) :
    ⌊(N : ℝ) / ((t : ℝ) ^ (targetExp : ℝ) * doubleDen)⌋₊ ≤
      #{n ∈ range N | Odd n ∧
        ReachWithin collatz t n ⌊(1046 / 100 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊} := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hD : (0 : ℝ) < doubleDen := by exact_mod_cast double_pos
  have htκ : (t : ℝ) ≤ (t : ℝ) ^ (targetExp : ℝ) := by
    calc (t : ℝ) = (t : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (t : ℝ) ^ (targetExp : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le htR (by rw [targetExp_cast]; norm_num)
  have hd : (0 : ℝ) < (t : ℝ) ^ (targetExp : ℝ) * doubleDen := by
    have : (0 : ℝ) < (t : ℝ) ^ (targetExp : ℝ) := by linarith
    positivity
  rcases lt_or_ge N (doubleDen * t) with hN | hN
  · refine (Nat.floor_eq_zero.2 ?_).trans_le (Nat.zero_le _)
    rw [div_lt_one hd]
    have hN' : (N : ℝ) < doubleDen * t := by exact_mod_cast hN
    calc (N : ℝ) < doubleDen * t := hN'
      _ ≤ doubleDen * (t : ℝ) ^ (targetExp : ℝ) := mul_le_mul_of_nonneg_left htκ hD.le
      _ = _ := mul_comm _ _
  have hM := div_rpow_mul_doubleDen_le_ncard_reach ht0 seed (X := N) (by exact_mod_cast hN)
  have hle : ({n : ℕ | 1 ≤ n ∧ (n : ℝ) < N ∧
        (Odd n ∧ ReachWithin collatz t n ⌊(523 / 50 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊)}.ncard : ℝ) ≤
      (#{n ∈ range N | Odd n ∧
        ReachWithin collatz t n ⌊(1046 / 100 : ℝ) * Real.log ((n : ℝ) / t)⌋₊ ∧
          ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n
            ⌊(34881 / 10000 : ℝ) * Real.log ((n : ℝ) / t)⌋₊} : ℝ) := by
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun n hn => count_superset t N ?_)
      (Finset.finite_toSet _))
    obtain ⟨h1, hn, h2⟩ := hn
    exact ⟨h1, by exact_mod_cast hn, h2⟩
  exact Nat.floor_le_of_le (hM.trans hle)

end

end CollatzPosDens.TwoStep
