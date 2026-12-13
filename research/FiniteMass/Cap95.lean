import Grid95
open CollatzPosDens R93 Finset
open scoped ENNReal
noncomputable section
namespace R95

theorem cap (n : ℕ) (hn : n = grid 0) (x : G n) :
    dens n accept x ≤ 2^60 := by
  let a : ℤ := 2*(n:ℤ) - 25*E
  let L : ℕ := 50*E+1
  have hx := three_pow_mul_geomMass_degreeOffsetPacking_le n a L
    (show (0:ℝ) ≤ 2 by norm_num) x
  have h : (3:ℝ≥0∞)^n * cell n accept x ≤ ENNReal.ofReal
      ((L:ℝ)*2 + 3^n * ∑ A ∈ Ico a (a+L) with (n:ℤ) ≤ A, (2:ℝ)^(-A)) := by
    apply le_trans _ hx
    apply mul_le_mul_right
    rw [cell,toGeom]
    apply geomMass_mono
    rintro w ⟨hl,p,e⟩
    refine ⟨hl,e,mem_Ico.mpr ?_, (qualified p (hl.trans hn)).trans ?_⟩
    · have z := totalClock p (Nat.zero_le 24)
      rw [List.take_of_length_le (hl.trans hn).le,abs_le] at z
      unfold a L
      omega
    · unfold R94.R
      exact (add_le_add le_rfl (show (2:ℝ)⁻¹^900 ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by apply add_nonneg (by positivity); exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))] at r
  apply r.trans
  rw [mul_sum]
  have b (j : ℤ) (hj : j ∈ Ico a (a+L)) : (3:ℝ)^n * 2^(-j) ≤ 1 := by
    have lo := (mem_Ico.mp hj).1
    unfold a E at lo
    have c : 3518810501581751276887196938 = n := hn.symm
    have z : 0 ≤ j := by omega
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv]
    exact (tiny n k (by omega)).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have s := sum_le_card_nsmul (Ico a (a+L) |>.filter (fun A => (n:ℤ) ≤ A))
    (fun j => (3:ℝ)^n * 2^(-j)) 1 (fun j hj => b j (mem_filter.mp hj).1)
  rw [nsmul_eq_mul,mul_one] at s
  have card := card_filter_le (Ico a (a+L)) (fun A => (n:ℤ) ≤ A)
  rw [Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast] at card
  exact (add_le_add le_rfl (s.trans (Nat.cast_le.mpr card))).trans (by norm_num [L,E])
#print axioms cap
