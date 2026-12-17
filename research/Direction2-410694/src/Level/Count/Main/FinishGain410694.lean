import Level.Count.Transform.RelaxProfile410694
import Level.Count.Forecast.BudgetBound
import Level.Count.Forecast.BudgetCubes
import Level.Count.Tree.Direction2Bridge
import Level.Count.Transform.BridgeEight
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unconditional upstream finish chain at exponent `2 ^ 410694`

Connects `Direction2.Full.principal` (`Direction2Bridge.principal_capacity_410694`),
the 8-sweep schedule (`n = 10873, R = 8473, C = 422192, D = 109100695`),
and upstream `Optimized.mixed398`, `sweepLaw`, `long_polygon`, and `sprout_interpolate`.
-/

namespace CollatzLocal.Narrow.FinishGain410694

open Real FourRoute Finset CollatzPosDens.Level.FixedTime Five
open PowerLocal CollatzPosDens LiftReplay

set_option maxRecDepth 6144

-- --- Fractional-moment tree truncation (`D_cut = 602024`, `log X ≤ 11946`) ---

noncomputable def credit (X j : ℕ) (m : ℝ) : ℝ :=
  m - (799 / 800 : ℝ) ^ j * (256 * (X : ℝ)) ^ (1 / 16 : ℝ) * m ^ (17 / 16 : ℝ)

private theorem left_end : (1 / 220 : ℝ) ^ (17 / 16 : ℝ) ≤ 18 / (25 * 220) := by
  apply le_of_pow_le_pow_left₀ (n := 16) (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 220),
    show (17 / 16 : ℝ) * ((16 : ℕ) : ℝ) = (17 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private theorem contraction {q : ℝ} (hq : 1 / 220 ≤ q) (hu : q < 1) :
    799 / 800 * q ^ (17 / 16 : ℝ) + (1 - q) ^ (17 / 16 : ℝ) ≤ 799 / 800 := by
  let a := (1 - q) * 220 / 219
  have ha : 0 ≤ a := by unfold a; linarith only [hu]
  have hb : 0 ≤ 1 - a := by unfold a; linarith only [hq]
  have h := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 17 / 16)).2
    (show (1 / 220 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) ha hb (by ring)
  dsimp only at h
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show a * (1 / 220) + (1 - a) * 1 = q by unfold a; ring, Real.one_rpow] at h
  have h₁ := mul_le_mul_of_nonneg_left left_end ha
  have h₂ : (1 - q) ^ (17 / 16 : ℝ) ≤ 1 - q :=
    Real.rpow_le_self_of_le_one (by linarith only [hu]) (by linarith only [hq]) (by norm_num)
  unfold a at h h₁
  linarith only [h, h₁, h₂, hu]

private theorem split_credit {X j : ℕ} {m q : ℝ}
    (hm : 0 < m) (hq : 1 / 220 ≤ q) (hu : q < 1) :
    credit X (j + 1) m ≤ credit X (j + 1) (m * q) + credit X j (m * (1 - q)) := by
  have hq₀ : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have h := mul_le_mul_of_nonneg_left (contraction hq hu)
    (show 0 ≤ (799 / 800 : ℝ) ^ j * (256 * (X : ℝ)) ^ (1 / 16 : ℝ) *
      m ^ (17 / 16 : ℝ) by positivity)
  rw [credit, credit, credit, pow_succ, Real.mul_rpow hm.le hq₀.le,
    Real.mul_rpow hm.le (sub_nonneg.mpr hu.le)]
  linarith only [h]

private theorem exhausted {X : ℕ} {m : ℝ} (hx : 0 < X) (hm : 0 < m) :
    credit X 0 m ≤ 1 / (256 * (X : ℝ)) := by
  rw [credit, pow_zero, one_mul]
  rcases le_or_gt m (1 / (256 * (X : ℝ))) with h | h
  · exact (sub_le_self _ (by positivity)).trans h
  rw [div_lt_iff₀ (by positivity), mul_comm] at h
  have hs := Real.one_le_rpow h.le (by norm_num : (0 : ℝ) ≤ 1 / 16)
  rw [Real.mul_rpow (by positivity) hm.le] at hs
  rw [show (17 / 16 : ℝ) = 1 / 16 + 1 by norm_num, Real.rpow_add hm, Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_right hs hm.le,
    show 0 ≤ 1 / (256 * (X : ℝ)) by positivity]

private theorem initial_410694 {X : ℕ} (hx : 0 < X) (hl : log X ≤ 11946) :
    255 / 256 ≤ credit X 602024 1 := by
  have hr : (799 / 800 : ℝ) ^ (602024 : ℕ) * (256 * (X : ℝ)) ^ (1 / 16 : ℝ)
      ≤ 1 / 256 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
      log_mul (by positivity) (by positivity), one_div (256 : ℝ), log_inv,
      show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, log_pow]
    push_cast
    linarith only [hl, log_two_lt_d9,
      log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 799 / 800)]
  rw [credit, Real.one_rpow, mul_one]
  exact (by norm_num : (255 / 256 : ℝ) ≤ 1 - 1 / 256).trans (sub_le_sub_left hr 1)

noncomputable def paid (X : ℕ) (B : ℝ) (U : Finset ℕ) : ℝ :=
  (U.card : ℝ) / (256 * X) + B * (crossed X U).card

private theorem paid_union {X : ℕ} {B : ℝ} {U V : Finset ℕ} (hd : Disjoint U V) :
    paid X B (U ∪ V) = paid X B U + paid X B V := by
  have h : Disjoint (crossed X U) (crossed X V) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  have he : crossed X (U ∪ V) = crossed X U ∪ crossed X V := by simp [crossed, filter_union]
  rw [paid, paid, paid, he, card_union_of_disjoint hd, card_union_of_disjoint h,
    Nat.cast_add, Nat.cast_add, add_div]
  ring

private theorem stop {X j x : ℕ} {m B : ℝ} (hx : 0 < X) (hm : 0 < m)
    (hb : X ≤ 4 * x → m ≤ B) (ht : j = 0 ∨ X ≤ 4 * x) :
    credit X j m ≤ paid X B {x} := by
  by_cases h : X ≤ 4 * x
  · simp only [paid, crossed, filter_singleton, ite_eq_left h, card_singleton,
      Nat.cast_one, mul_one]
    unfold credit
    exact (sub_le_self _ (by positivity)).trans ((hb h).trans
      (le_add_of_nonneg_left (by positivity)))
  simpa [paid, crossed, filter_singleton, h, ht.resolve_right h] using exhausted hx hm

private theorem build {X D : ℕ} {w : ℕ → ℝ} {B : ℝ}
    (c : Capacity X w B) (l : ℕ) :
    ∀ x j E : ℕ, ∀ m : ℝ, x < X → x % 3 = 2 → j ≤ D → Trace 5 x (D - j) E →
      0 < m → m ≤ w x → j * X + (X - x) ≤ l →
      ∃ U, Cut X D x U ∧ (∀ u ∈ U, u % 3 = 2) ∧ credit X j m ≤ paid X B U := by
  induction l with
  | zero =>
    intro x j E m hx _ _ _ _ _ hlen
    omega
  | succ l ih =>
    intro x j E m hx hu hj tr hm hc hlen
    by_cases ht : j = 0 ∨ X ≤ 4 * x
    · exact ⟨{x}, Cut.single hx hu (Nat.sub_le _ _) tr, by simpa using hu,
        stop (by omega) hm (fun h => hc.trans (c.crossing x hu h)) ht⟩
    have hs : 4 * x < X := by omega
    have hp : Trace 5 (4 * x) (D - j) (E + 2) := tr.doubles 2
    have pr (p : ℝ) (h : 0 < p) (hu' : p ≤ w (4 * x)) :=
      ih (4 * x) j (E + 2) p hs (by omega) hj hp h hu' (by omega)
    rcases c.step x hu hs with h | ⟨y, q, s, hq, hq', hp', hy'⟩
    · obtain ⟨A, hA, ha, hb⟩ := pr m hm (hc.trans h)
      exact ⟨A, hA.up (principal_leads x), ha, hb⟩
    have hq₀ : 0 < q := by linarith only [hq]
    have hr₀ : 0 < 1 - q := sub_pos.mpr hq'
    obtain ⟨A, hA, huA, ha⟩ := pr _ (mul_pos hm hq₀)
      ((mul_le_mul_of_nonneg_right hc hq₀.le).trans hp')
    obtain ⟨e, hy⟩ := s.trace
    have hytr : Trace 5 y (D - (j - 1)) (E + e) := by
      rw [show D - (j - 1) = D - j + 1 by omega]
      exact tr.trans hy
    have shorter : (j - 1) * X + (X - y) ≤ l := by
      have hj' : j = j - 1 + 1 := by omega
      have hmul : j * X = (j - 1) * X + X := by
        conv_lhs => rw [hj']
        rw [Nat.succ_mul]
      omega
    obtain ⟨V, hV, huV, hv⟩ := ih y (j - 1) (E + e) (m * (1 - q)) (s.lt hs) s.1 (by omega)
      hytr (mul_pos hm hr₀) ((mul_le_mul_of_nonneg_right hc hr₀.le).trans hy') shorter
    obtain ⟨hd, hcut⟩ := hA.join hV s ⟨E, trace_leads tr⟩
    have hsplit := split_credit (X := X) (j := j - 1) hm hq hq'
    rw [show j - 1 + 1 = j by omega] at hsplit
    exact ⟨A ∪ V, hcut, fun u hu => (mem_union.mp hu).elim (huA u) (huV u),
      (hsplit.trans (add_le_add ha hv)).trans_eq (paid_union hd).symm⟩

private theorem cut_410694 {X : ℕ} {w : ℕ → ℝ} {B : ℝ}
    (c : Capacity X w B) (hx : 5 < X) (hl : log X ≤ 11946) :
    ∃ A : Finset ℕ, (∀ x ∈ A, x < X ∧ X ≤ 4 * x ∧ x % 3 = 2 ∧
      ∃ j ≤ 602024, ∃ e, Trace 5 x j e) ∧
      Separated A ∧ 254 / 256 ≤ B * (A.card : ℝ) := by
  have h : Trace 5 5 (602024 - 602024) 0 := by
    rw [Nat.sub_self]
    exact Trace.refl (by decide)
  obtain ⟨U, hu, hu', hb⟩ := build (D := 602024) c (602024 * X + (X - 5)) 5 602024 0 1 hx
    (by decide) le_rfl h (by norm_num) c.root le_rfl
  have sub : crossed X U ⊆ U := filter_subset _ _
  refine ⟨crossed X U, ?_, ?_, ?_⟩
  · intro x hh
    exact ⟨hu.below x (sub hh), (mem_filter.mp hh).2, hu' x (sub hh), (hu.paths x (sub hh)).2⟩
  · intro x h₁ y h₂ z i j hi hj
    exact hu.apart x (sub h₁) y (sub h₂) z ⟨i, hi⟩ ⟨j, hj⟩
  · have hX : 0 < X := by omega
    have hcard : (U.card : ℝ) ≤ X := by
      exact_mod_cast (card_le_card (show U ⊆ range X from
        fun u h => mem_range.mpr (hu.below u h))).trans_eq (card_range X)
    have herr : (U.card : ℝ) / (256 * X) ≤ 1 / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hcard]
    rw [paid] at hb
    linarith only [initial_410694 hX hl, hb, herr]

-- --- Terminal sweep schedule (`8` sweeps -> `n = 10873, C = 422192, D = 109100695`) ---

private theorem gain_189_83_47 : CubeGain 98 8 83 47 :=
  checked_cube (by decide +kernel)

private theorem gain_192_269_147 : CubeGain 101 8 269 147 :=
  checked_cube (by decide +kernel)

private theorem gain_193_311_168 : CubeGain 102 8 311 168 :=
  checked_cube (by decide +kernel)

private theorem gain_194_279_149 : CubeGain 103 8 279 149 :=
  checked_cube (by decide +kernel)

private theorem gain_195_89_47 : CubeGain 104 8 89 47 :=
  checked_cube (by decide +kernel)

private theorem gain_196_90_47 : CubeGain 105 8 90 47 :=
  checked_cube (by decide +kernel)

private theorem gain_197_151_78 : CubeGain 106 8 151 78 :=
  checked_cube (by decide +kernel)

private theorem gain_198_182_93 : CubeGain 107 8 182 93 :=
  checked_cube (by decide +kernel)

private theorem gain_199_275_139 : CubeGain 108 8 275 139 :=
  checked_cube (by decide +kernel)

private theorem gain_201_283_140 : CubeGain 110 8 283 140 :=
  checked_cube (by decide +kernel)

private theorem gain_204_73_35 : CubeGain 113 8 73 35 :=
  checked_cube (by decide +kernel)

private theorem gain_206_315_148 : CubeGain 115 8 315 148 :=
  checked_cube (by decide +kernel)

private theorem gain_209_57_26 : CubeGain 118 8 57 26 :=
  checked_cube (by decide +kernel)

private theorem gain_211_181_81 : CubeGain 120 8 181 81 :=
  checked_cube (by decide +kernel)

private theorem gain_212_300_133 : CubeGain 121 8 300 133 :=
  checked_cube (by decide +kernel)

private theorem gain_215_58_25 : CubeGain 124 8 58 25 :=
  checked_cube (by decide +kernel)

private theorem gain_216_295_126 : CubeGain 125 8 295 126 :=
  checked_cube (by decide +kernel)

private theorem gain_218_391_164 : CubeGain 127 8 391 164 :=
  checked_cube (by decide +kernel)

private theorem gain_220_216_89 : CubeGain 129 8 216 89 :=
  checked_cube (by decide +kernel)

private theorem gain_222_405_164 : CubeGain 131 8 405 164 :=
  checked_cube (by decide +kernel)

private theorem gain_224_314_125 : CubeGain 133 8 314 125 :=
  checked_cube (by decide +kernel)

private theorem gain_226_235_92 : CubeGain 135 8 235 92 :=
  checked_cube (by decide +kernel)

private theorem gain_229_343_131 : CubeGain 138 8 343 131 :=
  checked_cube (by decide +kernel)

private theorem gain_232_448_167 : CubeGain 141 8 448 167 :=
  checked_cube (by decide +kernel)

private theorem gain_233_265_98 : CubeGain 142 8 265 98 :=
  checked_cube (by decide +kernel)

private theorem gain_237_53_19 : CubeGain 146 8 53 19 :=
  checked_cube (by decide +kernel)

private theorem gain_242_249_86 : CubeGain 151 8 249 86 :=
  checked_cube (by decide +kernel)

private theorem gain_248_505_167 : CubeGain 157 8 505 167 :=
  checked_cube (by decide +kernel)

private theorem gain_252_370_119 : CubeGain 161 8 370 119 :=
  checked_cube (by decide +kernel)

private theorem gain_254_457_145 : CubeGain 163 8 457 145 :=
  checked_cube (by decide +kernel)

private theorem gain_259_492_151 : CubeGain 168 8 492 151 :=
  checked_cube (by decide +kernel)

private theorem gain_260_469_143 : CubeGain 169 8 469 143 :=
  checked_cube (by decide +kernel)

private theorem gain_266_535_157 : CubeGain 175 8 535 157 :=
  checked_cube (by decide +kernel)

private theorem gain_268_521_151 : CubeGain 177 8 521 151 :=
  checked_cube (by decide +kernel)

private theorem gain_274_526_147 : CubeGain 183 8 526 147 :=
  checked_cube (by decide +kernel)

private theorem gain_276_554_153 : CubeGain 185 8 554 153 :=
  checked_cube (by decide +kernel)

private theorem gain_282_15_4 : CubeGain 191 8 15 4 :=
  checked_cube (by decide +kernel)

private theorem gain_285_61_16 : CubeGain 194 8 61 16 :=
  checked_cube (by decide +kernel)

private theorem gain_291_532_135 : CubeGain 200 8 532 135 :=
  checked_cube (by decide +kernel)

private theorem gain_295_310_77 : CubeGain 204 8 310 77 :=
  checked_cube (by decide +kernel)

private theorem gain_305_691_163 : CubeGain 214 8 691 163 :=
  checked_cube (by decide +kernel)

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

private theorem terminal_410694 {G : Finset ℕ} (hs : SweepLaw G)
    (h0 : Deficit G 2400 2402 313304 26083328) :
    Deficit G 2400 8473 422192 109100695 := by
  have h1 : Deficit G 2400 2844 323548 30525359 :=
    sweep_step (b := 34) (p := 7) (T := 10244) (v := 4442031)
      hs long_polygon h0 phase1 (by decide)
  have h2 : Deficit G 2400 3325 334300 35719438 :=
    sweep_step (b := 37) (p := 6) (T := 10752) (v := 5194079)
      hs long_polygon h1 phase2 (by decide)
  have h3 : Deficit G 2400 3897 345911 42300148 :=
    sweep_step (b := 44) (p := 6) (T := 11611) (v := 6580710)
      hs long_polygon h2 phase3 (by decide)
  have h4 : Deficit G 2400 4573 358315 50529201 :=
    sweep_step (b := 52) (p := 5) (T := 12404) (v := 8229053)
      hs long_polygon h3 phase4 (by decide)
  have h5 : Deficit G 2400 5340 372183 60727461 :=
    sweep_step (b := 59) (p := 6) (T := 13868) (v := 10198260)
      hs long_polygon h4 phase5 (by decide)
  have h6 : Deficit G 2400 6237 387204 73453416 :=
    sweep_step (b := 69) (p := 5) (T := 15021) (v := 12725955)
      hs long_polygon h5 phase6 (by decide)
  have h7 : Deficit G 2400 7303 403903 89620458 :=
    sweep_step (b := 82) (p := 5) (T := 16699) (v := 16167042)
      hs long_polygon h6 phase7 (by decide)
  have h8 : Deficit G 2400 8473 422192 109100695 :=
    sweep_step (b := 90) (p := 4) (T := 18289) (v := 19480237)
      hs long_polygon h7 phase8 (by decide)
  exact h8
-- --- Leaf count, bad-class exclusion, height/range/sprout bridge -> `P = 410694` ---

def Leaf410694 (x : ℕ) : Prop :=
  x < 3 ^ 10873 ∧ 3 ^ 10873 ≤ 4 * x ∧ ¬ 3 ∣ x ∧
    ∃ j ≤ 602024, ∃ E, Trace 5 x j E

private theorem spend_410694 {X : ℕ} (hx : X = 3 ^ 10873) : log X ≤ 11946 := by
  rw [hx, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [log_three_lt_d9]

private theorem total_shift_pow :
    (29050112 : ℕ) ^ 20 ≤ (15240 : ℕ) ^ 20 * 2 ^ 218 := by decide +kernel

private theorem total_410694 {X : ℕ} (hx : X = 3 ^ 10873) :
    ((29050112 : ℝ) / 15240) * (2 : ℝ) ^ 15568
      ≤ exp ((113 / 125 : ℝ) * log X) := by
  have hc : (29050112 : ℝ) ^ (20 : ℕ) ≤
      (15240 : ℝ) ^ (20 : ℕ) * (2 : ℝ) ^ (218 : ℕ) := by
    exact_mod_cast total_shift_pow
  have h := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  push_cast at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_exp, hx, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [h, log_two_lt_d9, log_three_gt_d9]

private theorem ratio_410694 {a b c : ℝ}
    (ht : ((29050112 : ℝ) / 15240) * a ≤ b)
    (hr : 254 / 256 * b ≤ (8729 / 10 : ℝ) * c) :
    (13 : ℝ) * a ≤ (6 : ℝ) * c := by
  have hB : (29050112 : ℝ) / 15240 =
      (256 / 254 : ℝ) * (8729 / 10 : ℝ) * (13 / 6 : ℝ) := by norm_num
  rw [hB] at ht
  linarith only [ht, hr]

private theorem headcount_410694 {X c : ℕ} (hx : X = 3 ^ 10873)
    (h : 254 / 256 ≤ (8729 / 10 : ℝ) / exp ((113 / 125 : ℝ) * log X) * (c : ℝ)) :
    13 * 2 ^ 15568 ≤ 6 * c := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)] at h
  exact_mod_cast ratio_410694 (total_410694 hx) h

private theorem leaves_410694 :
    ∃ A : Finset ℕ, 13 * 2 ^ 15568 ≤ 6 * A.card ∧
      (∀ x ∈ A, Leaf410694 x ∧ x % 3 = 2) ∧ Separated A := by
  have hx : 5 < 3 ^ 10873 := by decide +kernel
  obtain ⟨w, hcap⟩ := Direction2Bridge.principal_capacity_410694 (Nat.zero_lt_of_lt hx)
  obtain ⟨A, ha, hb, hc⟩ := cut_410694 hcap hx (spend_410694 rfl)
  refine ⟨A, headcount_410694 (c := A.card) rfl hc, ?_, hb⟩
  intro x hxA
  obtain ⟨hx1, hx2, hx3, htrace⟩ := ha x hxA
  exact ⟨⟨hx1, hx2, by omega, htrace⟩, hx3⟩

open Classical in
private theorem discard_410694 {F A : Finset ℕ} {q R C : ℕ} (hq : 0 < q)
    (h : ∀ x ∈ A, x < 3 ^ (q + R) ∧ x % 3 = 2) :
    A.card ≤ #{x ∈ A | Routed F q R C x} + bad F q R C 2 := by
  let G := {x ∈ A | Routed F q R C x}
  let D := {u ∈ range (3 ^ (q + R - 1)) | ¬ Routed F q R C (2 + 3 * u)}
  have hsub : A ⊆ G ∪ D.image (fun u => 2 + 3 * u) := by
    intro x hx
    by_cases hr : Routed F q R C x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hr⟩)
    obtain ⟨hb, hd⟩ := h x hx
    have he : x = 2 + 3 * (x / 3) := by omega
    have hp : 3 ^ (q + R) = 3 * 3 ^ (q + R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q + R), pow_succ']
    rw [hp] at hb
    refine mem_union_right _ (mem_image.mpr
      ⟨x / 3, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he.symm⟩)
    rwa [← he]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private theorem one_class_410694 {a b d e m l D : ℕ} (hd : 0 < d) (he : 0 < e)
    (heq : 65536 = d * e) (h : a ^ 65536 * 2 ^ D ≤ b ^ 65536)
    (ht : (6 * b) ^ d ≤ 7 ^ d * 2 ^ m) (hl : m * e ≤ l * 65536 + D) :
    6 * a ≤ 7 * 2 ^ l := by
  rw [heq] at h hl
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos hd he).ne').mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  calc
    _ = 6 ^ (d * e) * (a ^ (d * e) * 2 ^ D) := by rw [mul_pow, mul_assoc]
    _ ≤ 6 ^ (d * e) * b ^ (d * e) := Nat.mul_le_mul_left _ h
    _ = ((6 * b) ^ d) ^ e := by rw [← mul_pow, pow_mul]
    _ ≤ (7 ^ d * 2 ^ m) ^ e := Nat.pow_le_pow_left ht _
    _ = 7 ^ (d * e) * 2 ^ (m * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 7 ^ (d * e) * 2 ^ (l * (d * e) + D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)
    _ = _ := by rw [mul_pow (7 : ℕ), ← pow_mul (2 : ℕ), mul_assoc, pow_add]

private theorem price_410694 :
    (6 * (3 : ℕ) ^ (10873 - 1)) ^ 16 ≤ 7 ^ 16 * 2 ^ 275704 := by
  decide +kernel

private theorem class_limit_410694 {F : Finset ℕ} {q R C D L : ℕ}
    (h : Deficit F q R C D)
    (ht : q + R = 10873) (hl : 275704 * 4096 ≤ L * 65536 + D) :
    6 * bad F q R C 2 ≤ 7 * 2 ^ L := by
  have hh := h 2 (.inr rfl)
  rw [show q + R - 1 = 10873 - 1 by omega] at hh
  exact one_class_410694 (d := 16) (e := 4096) (m := 275704) (b := 3 ^ (10873 - 1))
    (by decide) (by decide) (by decide) hh price_410694 hl

private theorem survive_410694 {a b t u : ℕ}
    (ha : 13 * t ≤ 6 * a) (hu : 6 * u ≤ 7 * t)
    (hb : a ≤ b + u) : t ≤ b := by omega

open Classical in
private theorem survivors_410694 {F A : Finset ℕ} {C : ℕ}
    (h : Deficit F 2400 8473 C 109100695)
    (ha : 13 * 2 ^ 15568 ≤ 6 * A.card)
    (hm : ∀ x ∈ A, Leaf410694 x ∧ x % 3 = 2) :
    2 ^ 15568 ≤ #{x ∈ A | Routed F 2400 8473 C x} := by
  exact survive_410694 ha (class_limit_410694 h (by decide) (by decide))
    (discard_410694 (F := F) (R := 8473) (C := C) (by decide : 0 < 2400) fun x hx =>
      ⟨by rw [show 2400 + 8473 = 10873 by decide]; exact (hm x hx).1.1, (hm x hx).2⟩)

private theorem two_le_pow {a b : ℕ} (ha : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) ha

private theorem height_above_410694 {x t : ℕ} (hx : 3 ^ 10873 ≤ 4 * x)
    (p : Trace x t 8473 422192) : 2 ^ 422477 ≤ t := by
  have hx0 : 2 ^ 17231 ≤ x := by
    have h : (2 : ℕ) ^ (17231 + 2) ≤ 3 ^ 10873 := by decide +kernel
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      4 * 2 ^ 17231 = 2 ^ (17231 + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_comm]
      _ ≤ _ := h.trans hx
  have h : 2 ^ (2 * 8473 + 422477) ≤ 2 ^ (422192 + 17231) :=
    two_le_pow (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4 ^ 8473)
  calc
    4 ^ 8473 * 2 ^ 422477 = 2 ^ (2 * 8473 + 422477) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ (422192 + 17231) := h
    _ = 2 ^ 422192 * 2 ^ 17231 := pow_add _ _ _
    _ ≤ 2 ^ 422192 * x := Nat.mul_le_mul_left _ hx0
    _ ≤ _ := p.bounds.1

private theorem height_below_410694 {x t : ℕ} (hx : x < 3 ^ 10873)
    (h : 3 ^ 8473 * t ≤ 2 ^ 422192 * x) : t ≤ 2 ^ (422192 + 3804) := by
  have h3 : 3 ^ 2400 ≤ 2 ^ 3804 := by
    have hh := Nat.pow_le_pow_left (by decide +kernel : 3 ^ 200 ≤ 2 ^ 317) 12
    rw [← pow_mul, ← pow_mul,
      show 200 * 12 = 2400 by decide, show 317 * 12 = 3804 by decide] at hh
    exact hh
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3 ^ 8473)
  calc
    _ ≤ 2 ^ 422192 * x := h
    _ ≤ 2 ^ 422192 * 3 ^ 10873 := Nat.mul_le_mul_left _ hx.le
    _ = 3 ^ 8473 * (2 ^ 422192 * 3 ^ 2400) := by
      rw [mul_left_comm, ← pow_add, show 8473 + 2400 = 10873 by decide]
    _ ≤ 3 ^ 8473 * (2 ^ 422192 * 2 ^ 3804) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = _ := by rw [← pow_add]

private theorem from_five_timed_410694 {t r E : ℕ} (p : Trace 5 t r E)
    (ht : 2 ^ 422477 ≤ t) (hr : r ≤ 610497) : Timed t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast p.pos
  have hτ : (422477 : ℝ) ≤ Real.logb 2 t := by
    have ha := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 2 ^ (422477 : ℕ))
      (show (2 : ℝ) ^ (422477 : ℕ) ≤ t by exact_mod_cast ht)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at ha
    push_cast at ha
    exact (mul_one _).symm.le.trans ha
  have htall : 1024 ≤ t :=
    ((by decide : 1024 ≤ 2 ^ 10).trans (two_le_pow (by decide : 10 ≤ 422477))).trans ht
  have start : Trace 1 5 1 4 :=
    (Trace.refl (by decide : 0 < 1)).letter (d := 4) (by decide) (by decide) (by decide)
  have hs : ¬ TPeriodic t := by
    rintro ⟨a, ha, hp⟩
    have hf : tmap^[E] t = 5 := trace_leads p
    have hn : ¬ TPeriodic 5 := not_tPeriodic_of_collatzAccel (r := 1)
      (by decide) (by decide) (start.accel (by decide) (by decide))
    apply hn
    refine ⟨a, ha, ?_⟩
    conv_lhs => rw [← hf]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp, hf]
  have ht1 := start.trans p
  refine ⟨htall, hs, 1 + r, 1 + r + (4 + E), ?_, ht1.ordinary, trace_cost (by decide) ht1, ?_⟩
  · rw [ht1.oddPart_accel, oddPart_of_odd (by decide : Odd 1)]
  · have hcap : (r : ℝ) ≤ 610497 := by exact_mod_cast hr
    push_cast
    linarith only [hτ, hcap]

private theorem receiver_of_route_410694 {F : Finset ℕ} {x : ℕ} (hx : Leaf410694 x)
    (hr : Routed F 2400 8473 422192 x) :
    ∃ t, t % 3 ^ 2400 ∈ F ∧ tmap^[422192] t = x ∧ Timed t ∧ t ≤ 2 ^ (422192 + 3804) := by
  obtain ⟨hxl, hxu, _, j, hj, E, p⟩ := hx
  obtain ⟨t, ht, hf, htx, tr, high⟩ := hr.receiver p.pos
  refine ⟨t, hf, htx, ?_, height_below_410694 hxl high⟩
  exact from_five_timed_410694 (p.trans tr) (height_above_410694 hxu tr) (by omega)

private theorem count_large_410694 {N : ℕ} {F A : Finset ℕ}
    (ha : Separated A) (hm : 2 ^ 15568 ≤ A.card)
    (hs : ∀ x ∈ A, Leaf410694 x ∧ Routed F 2400 8473 422192 x)
    (hf : ∀ y ∈ F, Offers y)
    (hn : 2 ^ (399922 + (422192 + 3804)) ≤ N) :
    N ≤ 2 ^ 410694 * (Five.clockBand N).card := by
  refine union_count ha hm ?_
  intro x hx
  obtain ⟨l, r⟩ := hs x hx
  obtain ⟨t, hf', htx, ht, hu⟩ := receiver_of_route_410694 l r
  have hgap := scale_gap (u := 399922) hu hn rfl
  have hV := hf _ hf' N t ht.large rfl (at_level (lt_of_lt_of_le (by decide) ht.large) hgap)
  have ht' : 3 * t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3 ≤ 2 ^ 2).trans
      (two_le_pow (by decide : 2 ≤ 399922)))).trans hgap
  obtain ⟨U, hc', hsub, hits⟩ := hV.count ht ht'
  refine ⟨U, hc'.trans (Nat.mul_le_mul_right _ ?_), hsub, fun n h => ?_⟩
  · refine (scale_price hu (u := 266) rfl).trans ?_
    exact two_le_pow ((Nat.add_comm 266 (422192 + 3804)).le.trans (by decide))
  · obtain ⟨j, hj⟩ := hits n h
    exact ⟨422192 + j, by rw [Function.iterate_add_apply, hj, htx]⟩

open Classical in
private theorem short_count_410694 {F : Finset ℕ}
    (h : Deficit F 2400 2402 313304 26083328) (hf : ∀ y ∈ F, Offers y) (N : ℕ) :
    ⌊(1 / 2 ^ (410694 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card := by
  have hr := terminal_410694 (sweepLaw F) h
  obtain ⟨A, ha, hm, hs⟩ := leaves_410694
  let B := {x ∈ A | Routed F 2400 8473 422192 x}
  have sub : B ⊆ A := filter_subset _ _
  have many : 2 ^ 15568 ≤ B.card := survivors_410694 hr ha hm
  have sep : Separated B := fun x hx y hy => hs x (sub hx) y (sub hy)
  apply Gate.floor_general (by decide)
  intro hN
  rcases le_total (2 ^ (399922 + (422192 + 3804))) N with hn | hn
  · exact count_large_410694 sep many
      (fun x hx => ⟨(hm x (sub hx)).1, (mem_filter.mp hx).2⟩) hf hn
  exact sprout_interpolate hN hn (by decide)

theorem assemble_410694 (h₀ : Span 0 60) (h₁ : Bridge.Eight)
    (h₂ : PowerPath.Family 128 270 300 190 44) (h₃ : Bridge.OuterCase)
    (ha : ArcCover) (hd : DelayRows 525) (N : ℕ) :
    ⌊(1 / 2 ^ (410694 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card := by
  have hp := (h₀.short.join (Bridge.strideEight h₁ h₂ h₃)).early
  have h := Relax.profile hp
  obtain ⟨G, F, hg, hG, loss, good⟩ :=
    select600_of_profiles h.primitive ha hd h.offers
  exact short_count_410694 (Optimized.mixed398 hg hG loss) (fun y hy => (good y hy).2) N

theorem denominator_410694 :
    10 ^ (123632 - 1) < (2 : ℕ) ^ 410694 ∧ (2 : ℕ) ^ 410694 < 10 ^ 123632 := by
  decide +kernel

end CollatzLocal.Narrow.FinishGain410694
