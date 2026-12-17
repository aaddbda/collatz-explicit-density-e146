import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-contained terminal sweep framework & kernel-verified `CubeGain` / `Lower` proofs

Exact faithful port of `Lift`, `BudgetPhase`, `BudgetReplay`, `BudgetCompare`, and
`BudgetBound` from `anotb/collatz-density-local` for our `g = 113 / 125 = 0.9040` trajectory.
-/

namespace Direction2.Sweep

open Finset

-- --- Word / Routed / Deficit (exact match with Word.Value & Lift) ---

abbrev BWord := List Bool

def ones (w : BWord) : ℕ := w.count true

def numerator : BWord → ℕ
  | [] => 0
  | false :: v => numerator v
  | true :: v => 2 ^ v.length + 3 * numerator v

def Routed (G : Finset ℕ) (q R C x : ℕ) : Prop :=
  ∃ w : BWord, w.length = C ∧ ones w = R ∧
    ∃ y ∈ G, y < 3 ^ q ∧ numerator w + 3 ^ R * y ≡ 2 ^ C * x [MOD 3 ^ (q + R)]

noncomputable def bad (G : Finset ℕ) (q R C i : ℕ) : ℕ := by
  classical
  exact #{X ∈ range (3 ^ (q + R - 1)) | ¬ Routed G q R C (i + 3 * X)}

def Deficit (G : Finset ℕ) (q R C x : ℕ) : Prop :=
  ∀ i, (i = 1 ∨ i = 2) →
    (bad G q R C i) ^ 65536 * 2 ^ x ≤ (3 ^ (q + R - 1)) ^ 65536

noncomputable def scaledLoss (n k : ℕ) : ℝ :=
  65536 * (Real.log (3 ^ (n - 1)) - Real.log k) / Real.log 2

theorem scaledLoss_iff {n k x : ℕ} (hk : 0 < k) :
    (x : ℝ) ≤ scaledLoss n k ↔
      k ^ 65536 * 2 ^ x ≤ (3 ^ (n - 1)) ^ 65536 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlog := Real.log_le_log_iff
    (show 0 < (k : ℝ) ^ 65536 * 2 ^ x by positivity)
    (show 0 < ((3 : ℝ) ^ (n - 1)) ^ 65536 by positivity)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← hlog, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow 2, Real.log_pow, scaledLoss, le_div_iff₀ h₂]
  norm_num only [Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

-- --- Binomial polygon integer checker (exact match with BudgetReplay) ---

def tangentPass (m s t x y z : ℕ) : Prop :=
  (s * x + t * z) ^ (s + t) * (2 ^ m) ^ t ≤ ((s + t) * y) ^ (s + t) * z ^ t

def cubeEndpoint (m s t x y z : ℕ) : Bool :=
  decide ((s * x + t * z) ^ (s + t) * (2 ^ m) ^ t ≤ ((s + t) * y) ^ (s + t) * z ^ t)

def cubeAim (m s t x y c d : ℕ) : ℕ :=
  let B := 2 ^ m
  if (s + t) * (B - y) ≤ s * (B - x) ∧ (s + t) * (B - y - d) ≤ s * (B - x - c) then B
  else max x (min (x + c) ((2 * s * (c * y - d * x) + t * d) / (2 * t * d)))

def cubeAdvance (m i c : ℕ) : ℕ := c * (m - i) / (i + 1)

def cubeBeginRow (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 =>
    let p := cubeBeginRow m i
    (p.1 + p.2, cubeAdvance m i p.2)

def cubeSegments (m r s t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | k + 1, i, x, c, y, d =>
    let z := cubeAim m s t x y c d
    decide (0 < z) && cubeEndpoint m s t x y z && cubeEndpoint m s t (x + c) (y + d) z &&
      cubeSegments m r s t k (i + 1) (x + c) (cubeAdvance m i c)
        (y + d) (cubeAdvance m (i + r) d)

def cubeCheck (m r s t : ℕ) : Bool :=
  let p := cubeBeginRow m (1 + r)
  decide (0 < m ∧ 0 < s ∧ 0 < t) &&
    cubeSegments m r s t m 1 1 m p.1 p.2

/-- Certified binomial polygon segment bound (`cubeCheck m r s t = true`). -/
def CubeGain (m r s t : ℕ) : Prop := cubeCheck m r s t = true

-- --- Active phases & OptionOK (exact match with BudgetPhase, BudgetCompare, BudgetBound) ---

def Active (m D j a : ℕ) : Prop :=
  (91 ≤ a ∧ a < j) ∨ (∃ i < m, j + i * D + 91 ≤ a ∧ a < j + (i + 1) * D) ∨
    (j < 91 ∧ j + m * D + 91 ≤ a ∧ a < (m + 1) * D - 1)

private def shift (r D k : ℕ) : ℕ :=
  if k ≤ r then r - k else r + D - k

private theorem shift_lt {r D k : ℕ} (hr : r < D) (hk : k < D) :
    shift r D k < D := by
  unfold shift
  split <;> omega

private theorem shift_twice {r D k : ℕ} (hr : r < D) (hk : k < D) :
    shift r D (shift r D k) = k := by
  unfold shift
  split_ifs <;> omega

private theorem active_shift {m D a k : ℕ} (hD : 183 ≤ D)
    (ha : a ∈ Ico 91 (m * D + 182)) (hk : k ∈ Ico 91 D) :
    Active m D (shift (a % D) D k) a := by
  obtain ⟨ha, ha'⟩ := mem_Ico.mp ha
  obtain ⟨hk, hk'⟩ := mem_Ico.mp hk
  have hc := Nat.mod_add_div a D
  rw [Nat.mul_comm D] at hc
  have hfull (j i : ℕ) (he : a = j + i * D + k) : Active m D j a := by
    right
    by_cases hi : i < m
    · left
      refine ⟨i, hi, by omega, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    right
    have hm := Nat.mul_le_mul_right D (Nat.le_of_not_gt hi)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold shift
  split
  · exact hfull _ (a / D) (by omega)
  · rcases Nat.eq_zero_or_pos (a / D) with hz | hz
    · rw [hz, Nat.zero_mul] at hc
      exact Or.inl ⟨ha, by omega⟩
    apply hfull _ (a / D - 1)
    rw [Nat.sub_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right D hz
    rw [Nat.one_mul] at this
    omega

noncomputable def activePhases (m D a : ℕ) : Finset ℕ := by
  classical
  exact (range D).filter fun j => Active m D j a

theorem phases_lower {m D a : ℕ} (hD : 183 ≤ D)
    (ha : a ∈ Ico 91 (m * D + 182)) : D - 91 ≤ (activePhases m D a).card := by
  classical
  have hr := Nat.mod_lt a (show 0 < D by omega)
  have hinj : Set.InjOn (shift (a % D) D) ↑(Ico 91 D) := by
    intro j hj k hk he
    have hj' := (mem_Ico.mp (show j ∈ Ico 91 D from hj)).2
    have hk' := (mem_Ico.mp (show k ∈ Ico 91 D from hk)).2
    exact (shift_twice hr hj').symm.trans
      ((congrArg (shift (a % D) D) he).trans (shift_twice hr hk'))
  have hsub : (Ico 91 D).image (shift (a % D) D) ⊆ activePhases m D a := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (shift_lt hr (mem_Ico.mp hk).2), active_shift hD ha hk⟩
  simpa only [card_image_of_injOn hinj, Nat.card_Ico] using card_le_card hsub

theorem phase_average {m D : ℕ} (hD : 183 ≤ D) (E : ℕ → ℝ)
    (hne : ∀ a ∈ Ico 91 (m * D + 182), 0 ≤ E a) :
    ((D - 91 : ℕ) : ℝ) * (∑ a ∈ Ico 91 (m * D + 182), E a) ≤
      ∑ j ∈ range D, ∑ a ∈ Ico 91 (m * D + 182),
        if j ∈ activePhases m D a then E a else 0 := by
  classical
  rw [mul_sum, sum_comm]
  refine sum_le_sum fun a ha => ?_
  have hsub : activePhases m D a ⊆ range D := filter_subset _ _
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (phases_lower hD ha)) (hne a ha)

def fullBlocks (b p i : ℕ) : ℕ := b - i - 1 - (if i < p then 1 else 0)

def phaseStart (n p i : ℕ) : ℕ := n - 13 * (i + if i < p then 1 else 0)

def OptionOK (n b p T i D s t : ℕ) : Prop :=
  let m := fullBlocks b p i
  i ≤ p ∧ 183 ≤ D ∧ D ≤ 648 ∧ 0 < s ∧ 0 < t ∧ 1 ≤ m ∧ m < 100 ∧
    317 * (phaseStart n p i - 1) ≤ 200 * (m * D + 238) ∧
    278 * i + (if i < p then 123 else 0) + 63 + D * (m + 1) ≤ T

instance (n b p T i D s t : ℕ) : Decidable (OptionOK n b p T i D s t) := by
  simp only [OptionOK]
  infer_instance

def PhaseIncrements (x m D s t : ℕ) (q a : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, (∀ z ∈ Ico 91 (m * D + 182), 0 ≤ E z) ∧
    q - a - 65536 / 100 ≤ (∑ z ∈ Ico 91 (m * D + 182), E z) ∧
    ∀ j ∈ range D,
      (t : ℝ) * (∑ z ∈ Ico 91 (m * D + 182), if j ∈ activePhases m D z then E z else 0)
        ≤ (s + (t : ℝ)) * (q - x + 65536 / 100)

def phaseNum (D t : ℕ) : ℕ := (D - 91) * t

def phaseDen (D s t : ℕ) : ℕ := D * (s + t)

theorem phaseNum_lt {D s : ℕ} (hD : 183 ≤ D) (hs : 0 < s) (t : ℕ) :
    phaseNum D t < phaseDen D s t := by
  unfold phaseNum phaseDen
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le D 91))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

theorem PhaseIncrements.total {x m D s t : ℕ} {q a : ℝ}
    (h : PhaseIncrements x m D s t q a) (hD : 183 ≤ D) (hs : 0 < s) :
    50 * (phaseNum D t : ℝ) * (q - a) ≤ (phaseDen D s t : ℝ) * (50 * (q - x) + 65536) := by
  obtain ⟨E, he, hstart, hphase⟩ := h
  have h₁ := mul_le_mul_of_nonneg_left hstart (Nat.cast_nonneg (α := ℝ) (D - 91))
  have h₂ := mul_le_mul_of_nonneg_left
    (h₁.trans (phase_average hD E he)) (Nat.cast_nonneg (α := ℝ) t)
  have h₃ := sum_le_sum hphase
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at h₃
  have h₄ : (phaseNum D t : ℝ) ≤ phaseDen D s t := by exact_mod_cast (phaseNum_lt hD hs t).le
  unfold phaseNum phaseDen at h₄ ⊢
  simp only [Nat.cast_mul, Nat.cast_add] at h₄ ⊢
  linarith only [h₂.trans h₃, h₄]

def Trajectory (n b p T x : ℕ) (δ : ℝ) (h : ℕ → ℝ) : Prop :=
  h 0 = 0 ∧ ∀ i D s t, OptionOK n b p T i D s t → CubeGain (D - 91) 8 s t →
    ∃ q a : ℝ, q ≤ δ - h i ∧
      (i = p → a ≤ 155 * 65536) ∧
      (i < p → 143 * a ≤ 1790 * (h (i + 1) - h i)) ∧
      PhaseIncrements x (fullBlocks b p i) D s t q a

def SweepLaw (G : Finset ℕ) (longPoly : Prop) : Prop :=
  longPoly → 1430 * (36 + 143) ≤ 1790 * 143 →
  ∀ R C x b p T y, 0 < R → p + 2 ≤ b → 2400 + R + 13 * b ≤ 12000 →
    Deficit G 2400 R C x → (y = 1 ∨ y = 2) → 0 < bad G 2400 (R + 13 * b) (C + T) y →
    ∃ h : ℕ → ℝ, Trajectory (2400 + R + 13 * b) b p T x
      (scaledLoss (2400 + R + 13 * b) (bad G 2400 (R + 13 * b) (C + T) y)) h

def Lower (n b p T x i v : ℕ) : Prop :=
  ∀ δ h, Trajectory n b p T x δ h → (v : ℝ) ≤ δ - x - h i

private theorem core {x m D s t : ℕ} {q a δ r : ℝ}
    (hD : 183 ≤ D) (hs : 0 < s)
    (hq : q ≤ δ - r) (he : PhaseIncrements x m D s t q a) :
    50 * (phaseNum D t : ℝ) * (x - a) ≤
      50 * ((phaseDen D s t : ℝ) - phaseNum D t) * (δ - x - r) +
        (phaseDen D s t : ℝ) * 65536 := by
  have hle : (phaseNum D t : ℝ) ≤ phaseDen D s t := by exact_mod_cast (phaseNum_lt hD hs t).le
  have h := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hle)
  linarith only [h, he.total hD hs]

theorem lower_last {n b p T x v D s t : ℕ} (hg : CubeGain (D - 91) 8 s t)
    (hc : OptionOK n b p T p D s t ∧
      50 * (phaseDen D s t - phaseNum D t) * v + phaseDen D s t * 65536 +
        50 * phaseNum D t * (155 * 65536) ≤ 50 * phaseNum D t * x) :
    Lower n b p T x p v := by
  intro δ h ha
  obtain ⟨q, a, hq, hlast, _, he⟩ := ha.2 p D s t hc.1 hg
  obtain ⟨_, hD, _, hs, _⟩ := hc.1
  have hlt := phaseNum_lt hD hs t
  have hlt' : (phaseNum D t : ℝ) < phaseDen D s t := by exact_mod_cast hlt
  have hcheck := (Nat.cast_le (α := ℝ)).mpr hc.2
  push_cast [Nat.cast_sub hlt.le] at hcheck
  have hlam := mul_le_mul_of_nonneg_left (hlast rfl) (Nat.cast_nonneg (α := ℝ) (phaseNum D t))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt')
  linarith only [core hD hs hq he, hlam, hcheck]

theorem lower_switch {n b p T x i v w D s t : ℕ} (hg : CubeGain (D - 91) 8 s t)
    (hn : Lower n b p T x (i + 1) w)
    (hc : i < p ∧ OptionOK n b p T i D s t ∧
      50 * (143 * (phaseDen D s t - phaseNum D t) + 1790 * phaseNum D t) * v +
        143 * phaseDen D s t * 65536 ≤
      143 * 50 * phaseNum D t * x + 50 * 1790 * phaseNum D t * w) :
    Lower n b p T x i v := by
  intro δ h ha
  obtain ⟨q, a, hq, _, hshort, he⟩ := ha.2 i D s t hc.2.1 hg
  obtain ⟨_, hD, _, hs, _⟩ := hc.2.1
  have hlt := phaseNum_lt hD hs t
  have hlt' : (phaseNum D t : ℝ) < phaseDen D s t := by exact_mod_cast hlt
  have hcheck := (Nat.cast_le (α := ℝ)).mpr hc.2.2
  push_cast [Nat.cast_sub hlt.le] at hcheck
  have hlam := mul_le_mul_of_nonneg_left (hshort hc.1) (Nat.cast_nonneg (α := ℝ) (phaseNum D t))
  have hnext := mul_le_mul_of_nonneg_left (hn δ h ha) (Nat.cast_nonneg (α := ℝ) (phaseNum D t))
  have hpos : 0 < 143 * ((phaseDen D s t : ℝ) - phaseNum D t) + 1790 * phaseNum D t := by
    have := sub_pos.mpr hlt'
    positivity
  apply le_of_mul_le_mul_left _ hpos
  linarith only [core hD hs hq he, hlam, hcheck, hnext]

theorem sweep_step {G : Finset ℕ} {longPoly : Prop} {R C x b p T v : ℕ}
    (hlaw : SweepLaw G longPoly) (hlong : longPoly)
    (h : Deficit G 2400 R C x) (hv : Lower (2400 + R + 13 * b) b p T x 0 v)
    (hc : 0 < R ∧ p + 2 ≤ b ∧ 2400 + R + 13 * b ≤ 12000) :
    Deficit G 2400 (R + 13 * b) (C + T) (x + v) := by
  intro y hy
  rcases Nat.eq_zero_or_pos (bad G 2400 (R + 13 * b) (C + T) y) with hb | hb
  · rw [hb, zero_pow (by decide : (65536 : ℕ) ≠ 0), zero_mul]
    exact Nat.zero_le _
  obtain ⟨u, hu⟩ := hlaw hlong (by decide) R C x b p T y hc.1 hc.2.1 hc.2.2 h hy hb
  have hm := hv _ _ hu
  rw [hu.1] at hm
  rw [← Nat.add_assoc 2400 R, ← scaledLoss_iff hb, Nat.cast_add]
  linarith only [hm]

-- --- Concrete optimal schedule & kernel-verified terminal deficit ---

private theorem gain_189_83_47 : CubeGain 98 8 83 47 := by
  unfold CubeGain; decide +kernel

private theorem gain_192_269_147 : CubeGain 101 8 269 147 := by
  unfold CubeGain; decide +kernel

private theorem gain_193_311_168 : CubeGain 102 8 311 168 := by
  unfold CubeGain; decide +kernel

private theorem gain_194_279_149 : CubeGain 103 8 279 149 := by
  unfold CubeGain; decide +kernel

private theorem gain_195_89_47 : CubeGain 104 8 89 47 := by
  unfold CubeGain; decide +kernel

private theorem gain_196_90_47 : CubeGain 105 8 90 47 := by
  unfold CubeGain; decide +kernel

private theorem gain_197_151_78 : CubeGain 106 8 151 78 := by
  unfold CubeGain; decide +kernel

private theorem gain_198_182_93 : CubeGain 107 8 182 93 := by
  unfold CubeGain; decide +kernel

private theorem gain_199_275_139 : CubeGain 108 8 275 139 := by
  unfold CubeGain; decide +kernel

private theorem gain_201_283_140 : CubeGain 110 8 283 140 := by
  unfold CubeGain; decide +kernel

private theorem gain_204_73_35 : CubeGain 113 8 73 35 := by
  unfold CubeGain; decide +kernel

private theorem gain_206_315_148 : CubeGain 115 8 315 148 := by
  unfold CubeGain; decide +kernel

private theorem gain_209_57_26 : CubeGain 118 8 57 26 := by
  unfold CubeGain; decide +kernel

private theorem gain_211_181_81 : CubeGain 120 8 181 81 := by
  unfold CubeGain; decide +kernel

private theorem gain_212_300_133 : CubeGain 121 8 300 133 := by
  unfold CubeGain; decide +kernel

private theorem gain_215_58_25 : CubeGain 124 8 58 25 := by
  unfold CubeGain; decide +kernel

private theorem gain_216_295_126 : CubeGain 125 8 295 126 := by
  unfold CubeGain; decide +kernel

private theorem gain_218_391_164 : CubeGain 127 8 391 164 := by
  unfold CubeGain; decide +kernel

private theorem gain_220_216_89 : CubeGain 129 8 216 89 := by
  unfold CubeGain; decide +kernel

private theorem gain_222_405_164 : CubeGain 131 8 405 164 := by
  unfold CubeGain; decide +kernel

private theorem gain_224_314_125 : CubeGain 133 8 314 125 := by
  unfold CubeGain; decide +kernel

private theorem gain_226_235_92 : CubeGain 135 8 235 92 := by
  unfold CubeGain; decide +kernel

private theorem gain_229_343_131 : CubeGain 138 8 343 131 := by
  unfold CubeGain; decide +kernel

private theorem gain_232_448_167 : CubeGain 141 8 448 167 := by
  unfold CubeGain; decide +kernel

private theorem gain_233_265_98 : CubeGain 142 8 265 98 := by
  unfold CubeGain; decide +kernel

private theorem gain_237_53_19 : CubeGain 146 8 53 19 := by
  unfold CubeGain; decide +kernel

private theorem gain_242_249_86 : CubeGain 151 8 249 86 := by
  unfold CubeGain; decide +kernel

private theorem gain_248_505_167 : CubeGain 157 8 505 167 := by
  unfold CubeGain; decide +kernel

private theorem gain_252_370_119 : CubeGain 161 8 370 119 := by
  unfold CubeGain; decide +kernel

private theorem gain_254_457_145 : CubeGain 163 8 457 145 := by
  unfold CubeGain; decide +kernel

private theorem gain_259_492_151 : CubeGain 168 8 492 151 := by
  unfold CubeGain; decide +kernel

private theorem gain_260_469_143 : CubeGain 169 8 469 143 := by
  unfold CubeGain; decide +kernel

private theorem gain_266_535_157 : CubeGain 175 8 535 157 := by
  unfold CubeGain; decide +kernel

private theorem gain_268_521_151 : CubeGain 177 8 521 151 := by
  unfold CubeGain; decide +kernel

private theorem gain_274_526_147 : CubeGain 183 8 526 147 := by
  unfold CubeGain; decide +kernel

private theorem gain_276_554_153 : CubeGain 185 8 554 153 := by
  unfold CubeGain; decide +kernel

private theorem gain_282_15_4 : CubeGain 191 8 15 4 := by
  unfold CubeGain; decide +kernel

private theorem gain_285_61_16 : CubeGain 194 8 61 16 := by
  unfold CubeGain; decide +kernel

private theorem gain_291_532_135 : CubeGain 200 8 532 135 := by
  unfold CubeGain; decide +kernel

private theorem gain_295_310_77 : CubeGain 204 8 310 77 := by
  unfold CubeGain; decide +kernel

private theorem gain_305_691_163 : CubeGain 214 8 691 163 := by
  unfold CubeGain; decide +kernel

private theorem phase1 : Lower 5244 34 7 10244 26083328 0 4442031 := by
  have h7 : Lower 5244 34 7 10244 26083328 7 2460960 :=
    lower_last (D := 305) gain_305_691_163 (by decide +kernel)
  have h6 : Lower 5244 34 7 10244 26083328 6 2996027 :=
    lower_switch (D := 305) gain_305_691_163 h7 (by decide +kernel)
  have h5 : Lower 5244 34 7 10244 26083328 5 3384351 :=
    lower_switch (D := 295) gain_295_310_77 h6 (by decide +kernel)
  have h4 : Lower 5244 34 7 10244 26083328 4 3681937 :=
    lower_switch (D := 285) gain_285_61_16 h5 (by decide +kernel)
  have h3 : Lower 5244 34 7 10244 26083328 3 3919469 :=
    lower_switch (D := 276) gain_276_554_153 h4 (by decide +kernel)
  have h2 : Lower 5244 34 7 10244 26083328 2 4115745 :=
    lower_switch (D := 268) gain_268_521_151 h3 (by decide +kernel)
  have h1 : Lower 5244 34 7 10244 26083328 1 4286536 :=
    lower_switch (D := 260) gain_260_469_143 h2 (by decide +kernel)
  exact lower_switch (D := 252) gain_252_370_119 h1 (by decide +kernel)

private theorem phase2 : Lower 5725 37 6 10752 30525359 0 5194079 := by
  have h6 : Lower 5725 37 6 10752 30525359 6 3289479 :=
    lower_last (D := 291) gain_291_532_135 (by decide +kernel)
  have h5 : Lower 5725 37 6 10752 30525359 5 3832510 :=
    lower_switch (D := 291) gain_291_532_135 h6 (by decide +kernel)
  have h4 : Lower 5725 37 6 10752 30525359 4 4235678 :=
    lower_switch (D := 282) gain_282_15_4 h5 (by decide +kernel)
  have h3 : Lower 5725 37 6 10752 30525359 3 4546861 :=
    lower_switch (D := 274) gain_274_526_147 h4 (by decide +kernel)
  have h2 : Lower 5725 37 6 10752 30525359 2 4799437 :=
    lower_switch (D := 266) gain_266_535_157 h3 (by decide +kernel)
  have h1 : Lower 5725 37 6 10752 30525359 1 5010064 :=
    lower_switch (D := 259) gain_259_492_151 h2 (by decide +kernel)
  exact lower_switch (D := 252) gain_252_370_119 h1 (by decide +kernel)

private theorem phase3 : Lower 6297 44 6 11611 35719438 0 6580710 := by
  have h6 : Lower 6297 44 6 11611 35719438 6 4575909 :=
    lower_last (D := 260) gain_260_469_143 (by decide +kernel)
  have h5 : Lower 6297 44 6 11611 35719438 5 5137077 :=
    lower_switch (D := 260) gain_260_469_143 h6 (by decide +kernel)
  have h4 : Lower 6297 44 6 11611 35719438 4 5560349 :=
    lower_switch (D := 254) gain_254_457_145 h5 (by decide +kernel)
  have h3 : Lower 6297 44 6 11611 35719438 3 5892017 :=
    lower_switch (D := 248) gain_248_505_167 h4 (by decide +kernel)
  have h2 : Lower 6297 44 6 11611 35719438 2 6163415 :=
    lower_switch (D := 242) gain_242_249_86 h3 (by decide +kernel)
  have h1 : Lower 6297 44 6 11611 35719438 1 6387601 :=
    lower_switch (D := 237) gain_237_53_19 h2 (by decide +kernel)
  exact lower_switch (D := 232) gain_232_448_167 h1 (by decide +kernel)

private theorem phase4 : Lower 6973 52 5 12404 42300148 0 8229053 := by
  have h5 : Lower 6973 52 5 12404 42300148 5 6328321 :=
    lower_last (D := 233) gain_233_265_98 (by decide +kernel)
  have h4 : Lower 6973 52 5 12404 42300148 4 6905638 :=
    lower_switch (D := 233) gain_233_265_98 h5 (by decide +kernel)
  have h3 : Lower 6973 52 5 12404 42300148 3 7347047 :=
    lower_switch (D := 229) gain_229_343_131 h4 (by decide +kernel)
  have h2 : Lower 6973 52 5 12404 42300148 2 7701676 :=
    lower_switch (D := 224) gain_224_314_125 h3 (by decide +kernel)
  have h1 : Lower 6973 52 5 12404 42300148 1 7988636 :=
    lower_switch (D := 220) gain_220_216_89 h2 (by decide +kernel)
  exact lower_switch (D := 216) gain_216_295_126 h1 (by decide +kernel)

private theorem phase5 : Lower 7740 59 6 13868 50529201 0 10198260 := by
  have h6 : Lower 7740 59 6 13868 50529201 6 8065690 :=
    lower_last (D := 229) gain_229_343_131 (by decide +kernel)
  have h5 : Lower 7740 59 6 13868 50529201 5 8645429 :=
    lower_switch (D := 229) gain_229_343_131 h6 (by decide +kernel)
  have h4 : Lower 7740 59 6 13868 50529201 4 9087641 :=
    lower_switch (D := 226) gain_226_235_92 h5 (by decide +kernel)
  have h3 : Lower 7740 59 6 13868 50529201 3 9442708 :=
    lower_switch (D := 222) gain_222_405_164 h4 (by decide +kernel)
  have h2 : Lower 7740 59 6 13868 50529201 2 9737720 :=
    lower_switch (D := 218) gain_218_391_164 h3 (by decide +kernel)
  have h1 : Lower 7740 59 6 13868 50529201 1 9981130 :=
    lower_switch (D := 215) gain_215_58_25 h2 (by decide +kernel)
  exact lower_switch (D := 211) gain_211_181_81 h1 (by decide +kernel)

private theorem phase6 : Lower 8637 69 5 15021 60727461 0 12725955 := by
  have h5 : Lower 8637 69 5 15021 60727461 5 10748487 :=
    lower_last (D := 212) gain_212_300_133 (by decide +kernel)
  have h4 : Lower 8637 69 5 15021 60727461 4 11338333 :=
    lower_switch (D := 212) gain_212_300_133 h5 (by decide +kernel)
  have h3 : Lower 8637 69 5 15021 60727461 3 11801275 :=
    lower_switch (D := 209) gain_209_57_26 h4 (by decide +kernel)
  have h2 : Lower 8637 69 5 15021 60727461 2 12174404 :=
    lower_switch (D := 206) gain_206_315_148 h3 (by decide +kernel)
  have h1 : Lower 8637 69 5 15021 60727461 1 12471391 :=
    lower_switch (D := 204) gain_204_73_35 h2 (by decide +kernel)
  exact lower_switch (D := 201) gain_201_283_140 h1 (by decide +kernel)

private theorem phase7 : Lower 9703 82 5 16699 73453416 0 16167042 := by
  have h5 : Lower 9703 82 5 16699 73453416 5 14152689 :=
    lower_last (D := 198) gain_198_182_93 (by decide +kernel)
  have h4 : Lower 9703 82 5 16699 73453416 4 14750599 :=
    lower_switch (D := 198) gain_198_182_93 h5 (by decide +kernel)
  have h3 : Lower 9703 82 5 16699 73453416 3 15218613 :=
    lower_switch (D := 196) gain_196_90_47 h4 (by decide +kernel)
  have h2 : Lower 9703 82 5 16699 73453416 2 15592409 :=
    lower_switch (D := 194) gain_194_279_149 h3 (by decide +kernel)
  have h1 : Lower 9703 82 5 16699 73453416 1 15897591 :=
    lower_switch (D := 192) gain_192_269_147 h2 (by decide +kernel)
  exact lower_switch (D := 189) gain_189_83_47 h1 (by decide +kernel)

private theorem phase8 : Lower 10873 90 4 18289 89620458 0 19480237 := by
  have h4 : Lower 10873 90 4 18289 89620458 4 17703880 :=
    lower_last (D := 199) gain_199_275_139 (by decide +kernel)
  have h3 : Lower 10873 90 4 18289 89620458 3 18301221 :=
    lower_switch (D := 199) gain_199_275_139 h4 (by decide +kernel)
  have h2 : Lower 10873 90 4 18289 89620458 2 18775886 :=
    lower_switch (D := 197) gain_197_151_78 h3 (by decide +kernel)
  have h1 : Lower 10873 90 4 18289 89620458 1 19160709 :=
    lower_switch (D := 195) gain_195_89_47 h2 (by decide +kernel)
  exact lower_switch (D := 193) gain_193_311_168 h1 (by decide +kernel)

theorem terminal_new {G : Finset ℕ} {longPoly : Prop}
    (hlaw : SweepLaw G longPoly) (hlong : longPoly)
    (h0 : Deficit G 2400 2402 313304 26083328) :
    Deficit G 2400 8473 422192 109100695 := by
  have h1 : Deficit G 2400 2844 323548 30525359 :=
    sweep_step (b := 34) (p := 7) (T := 10244) (v := 4442031)
      hlaw hlong h0 phase1 (by decide)
  have h2 : Deficit G 2400 3325 334300 35719438 :=
    sweep_step (b := 37) (p := 6) (T := 10752) (v := 5194079)
      hlaw hlong h1 phase2 (by decide)
  have h3 : Deficit G 2400 3897 345911 42300148 :=
    sweep_step (b := 44) (p := 6) (T := 11611) (v := 6580710)
      hlaw hlong h2 phase3 (by decide)
  have h4 : Deficit G 2400 4573 358315 50529201 :=
    sweep_step (b := 52) (p := 5) (T := 12404) (v := 8229053)
      hlaw hlong h3 phase4 (by decide)
  have h5 : Deficit G 2400 5340 372183 60727461 :=
    sweep_step (b := 59) (p := 6) (T := 13868) (v := 10198260)
      hlaw hlong h4 phase5 (by decide)
  have h6 : Deficit G 2400 6237 387204 73453416 :=
    sweep_step (b := 69) (p := 5) (T := 15021) (v := 12725955)
      hlaw hlong h5 phase6 (by decide)
  have h7 : Deficit G 2400 7303 403903 89620458 :=
    sweep_step (b := 82) (p := 5) (T := 16699) (v := 16167042)
      hlaw hlong h6 phase7 (by decide)
  have h8 : Deficit G 2400 8473 422192 109100695 :=
    sweep_step (b := 90) (p := 4) (T := 18289) (v := 19480237)
      hlaw hlong h7 phase8 (by decide)
  exact h8

end Direction2.Sweep
