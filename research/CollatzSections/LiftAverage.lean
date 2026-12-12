import CollatzPosDens.Seed.PairingSharp
import Projection

namespace CollatzPosDens.TwoStep
open Finset
noncomputable section

def endpoint (m y e l : ℕ) := y + 3^m*(2^e*l)

def Path.lift {t y B : ℕ} (p : Path t y B) (m l : ℕ) :
    Path (t+3^(m+2)*l) (endpoint m y (p.a+p.b) l) B where
  x := p.x+3^(m+1)*(2^p.a*l)
  a := p.a
  b := p.b
  first := by
    rw [mul_add,add_right_comm,p.first,mul_add,pow_succ 3 (m+1)]
    ring
  second := by
    unfold endpoint
    rw [mul_add,add_right_comm,p.second,mul_add,pow_succ 3 m,pow_add]
    ring
  first_pos := p.first_pos
  second_pos := p.second_pos
  floor := p.floor
  budget := p.budget

theorem endpoint_reduce (m y e l : ℕ) :
    (endpoint m y e l : ResidueGroup m) = (y : ResidueGroup m) := by
  simp only [endpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    three_pow_self_residueGroup,zero_mul,add_zero]

theorem fibre_sum {m q : ℕ} [NeZero (3 ^ q)] (h : m ≤ q) (y e : ℕ)
    (F : ResidueGroup q → ℝ) :
    ∑ l ∈ range (3^(q-m)), F (endpoint m y e l) =
      ∑ u with residueReduction h u = (y : ResidueGroup m), F u := by
  let g (l : ℕ) := (endpoint m y e l : ResidueGroup q)
  have hi : Set.InjOn g ↑(range (3^(q-m))) := by
    intro a ha b hb he
    have hh := (ZMod.natCast_eq_natCast_iff _ _ (3^q)).mp he
    unfold endpoint at hh
    have hd := Nat.ModEq.add_left_cancel' y hh
    rw [show 3^q = 3^m*3^(q-m) by rw [← pow_add,Nat.add_sub_of_le h]] at hd
    have hc : Nat.Coprime (3^(q-m)) (2^e) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    have hf := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.mul_left_cancel' (by positivity : 3^m ≠ 0) hd)
    unfold Nat.ModEq at hf
    rwa [Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] at hf
  have heq : (range (3^(q-m))).image g =
      univ.filter (fun u => residueReduction h u = (y : ResidueGroup m)) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨l,-,rfl⟩ := mem_image.mp hu
      exact mem_filter.mpr ⟨mem_univ _,(residueReduction_natCast h _).trans
        (endpoint_reduce m y e l)⟩
    · rw [card_image_iff.mpr hi,card_range,card_filter_residueReduction_eq]
  rw [← heq,sum_image hi]

theorem path_cap {t y B : ℕ} (p : Path t y B) : pullbackDensity y ≤ (2:ℝ)^113 := by
  have ho : Odd y := by
    have h := p.second
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero p.second_pos.ne'
    rw [hj,pow_succ',mul_assoc] at h
    rw [Nat.odd_iff]
    omega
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

set_option exponentiation.threshold 352
def cutoff : ℝ := (tailMargin : ℝ) + centralSumMargin

def HasSeed (t : ℕ) : Prop :=
  ∃ w, Nonempty (Path t w (2^350)) ∧ Odd w ∧ ¬ SyrPeriodic w ∧
    2^seedShift*t < w ∧ w < 2^(2^350)*t ∧
    cutoff < weightedCentralSum generationThreshold (w : ℚ)

end

end CollatzPosDens.TwoStep
