import CollatzPosDens.Seed.GoodSeedExists
import CollatzPosDens.Recipe.CovExp
import CollatzPosDens.Maps.CollatzOfInverse
import CollatzPosDens.Maps.SyracuseOfInverse

namespace CollatzPosDens.TwoStep

/-- Two exact inverse edges in target-to-seed order, with exponents charged jointly. -/
structure Path (t y B : ℕ) where
  x : ℕ
  a : ℕ
  b : ℕ
  first : 3*x+1 = 2^a*t
  second : 3*y+1 = 2^b*x
  first_pos : 0 < a
  second_pos : 0 < b
  floor : seedShift + 4 ≤ a+b
  budget : a+b ≤ B

private theorem odd_of_edge {x t k : ℕ} (hk : 0 < k) (h : 3 * x + 1 = 2 ^ k * t) : Odd x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ', mul_assoc] at h
  rw [Nat.odd_iff]
  omega

theorem Path.size {t y B : ℕ} (p : Path t y B) (ht : 0 < t) :
    2^seedShift*t < y ∧ y < 2^B*t := by
  have hx := (odd_of_edge p.first_pos p.first).pos
  have hP : 2^(p.a+p.b)*t = 2^p.b*(3*p.x+1) := by rw [p.first, pow_add]; ring
  have htotal : 2^(p.a+p.b)*t = 9*y + 2^p.b + 3 := by
    rw [hP]; nlinarith [p.second]
  have hfour : 4*2^p.b ≤ 2^(p.a+p.b)*t := by
    rw [hP, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hlo := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < 2) p.floor)
  rw [pow_add] at hlo
  have h16 : (2:ℕ)^4 = 16 := by decide
  rw [h16, mul_right_comm] at hlo
  have hshift : 1 ≤ seedShift := by rw [seedShift_eq]; decide
  have hpos : 2 ≤ 2^seedShift*t := calc
    2 = (2:ℕ)^1 := by decide
    _ ≤ 2^seedShift := Nat.pow_le_pow_right (by decide) hshift
    _ ≤ 2^seedShift*t := Nat.le_mul_of_pos_right _ ht
  have hhi := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0 < 2) p.budget)
  omega

theorem Path.accel {t y B : ℕ} (p : Path t y B) (ht : 0 < t) :
    collatzAccel (collatzAccel y) = t / 2 ^ padicValNat 2 t := by
  rw [collatzAccel_eq_of_three_mul_add_one_eq p.second (odd_of_edge p.first_pos p.first),
    collatzAccel_def, p.first, padicValNat.mul (by positivity) ht.ne', padicValNat.prime_pow,
    pow_add, Nat.mul_div_mul_left _ _ (by positivity)]

private theorem undo {x t k : ℕ} (hodd : Odd x) (h : 3 * x + 1 = 2 ^ k * t) :
    collatz^[1+k] x = t := by
  rw [add_comm, Function.iterate_add_apply, Function.iterate_one, collatz_of_odd hodd, h,
    collatz_iterate_two_pow_mul]

theorem Path.ordinary {t y B : ℕ} (p : Path t y B) : collatz^[p.a+p.b+2] y = t := by
  rw [show p.a+p.b+2 = (1+p.a)+(1+p.b) by omega, Function.iterate_add_apply,
    undo (odd_of_edge p.second_pos p.second) p.second,
        undo (odd_of_edge p.first_pos p.first) p.first]

private theorem periodic_image {y : ℕ} (h : SyrPeriodic y) : SyrPeriodic (collatzAccel y) := by
  obtain ⟨j,hj,hy⟩ := h
  refine ⟨j,hj,?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hy]

/-- The only quality hypothesis needed here concerns actual candidate points at full conductor. -/
theorem exists_seed_of_two_hits {t y z B : ℕ} (ht : 0 < t) (p : Path t y B) (q : Path t z B)
    (hne : y ≠ z)
    (hy : (tailMargin : ℝ) + (centralSumMargin : ℝ) < pullbackDensity y)
    (hz : (tailMargin : ℝ) + (centralSumMargin : ℝ) < pullbackDensity z) :
    ∃ w, Nonempty (Path t w B) ∧ Odd w ∧ ¬ SyrPeriodic w ∧
      2^seedShift*t < w ∧ w < 2^B*t ∧
      (tailMargin : ℝ) + (centralSumMargin : ℝ) < weightedCentralSum
          generationThreshold (w : ℚ) := by
  have select {w : ℕ} (r : Path t w B) (hn : ¬ SyrPeriodic w)
      (hw : (tailMargin : ℝ) + (centralSumMargin : ℝ) < pullbackDensity w) :
      Odd w ∧ ¬ SyrPeriodic w ∧ 2^seedShift*t < w ∧ w < 2^B*t ∧
      (tailMargin : ℝ) + (centralSumMargin : ℝ) < weightedCentralSum
          generationThreshold (w : ℚ) := by
    refine ⟨odd_of_edge r.second_pos r.second, hn, (r.size ht).1, (r.size ht).2, ?_⟩
    have he := weightedCentralSum_eq_pullbackDensity (w : ℤ)
    simp only [Int.cast_natCast] at he
    rwa [he]
  by_cases h : SyrPeriodic y
  · have hn : ¬ SyrPeriodic z := fun h' => hne (h.eq_of_collatzAccel_eq h'
      ((periodic_image h).eq_of_collatzAccel_eq (periodic_image h')
          ((p.accel ht).trans (q.accel ht).symm)))
    exact ⟨z, ⟨q⟩, select q hn hz⟩
  · exact ⟨y, ⟨p⟩, select p h hy⟩


end CollatzPosDens.TwoStep
