/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
-- Modified for explicit path budgets and counting on the public c2e1f71 baseline.
import Chain
import CollatzPosDens.Main.EndpointTower

namespace CollatzPosDens.TwoStep.Cascade
open Real
set_option exponentiation.threshold 400
variable {J E : ℕ}
structure SeedData (t m J E : ℕ) : Prop where
  path : Chain t m J E
  odd : Odd m
  not_syrPeriodic : ¬ SyrPeriodic m
  lower : 2^seedShift*t < m
  upper : m < 2^(2^350)*t
  lt_weightedCentralSum : cutoff < weightedCentralSum generationThreshold (m : ℚ)

theorem SeedData.pos {t m : ℕ} (h : SeedData t m J E) : 0 < m :=
  Nat.zero_le _ |>.trans_lt h.lower

theorem SeedData.srcOdd {t m n : ℕ} {X : ℝ} {x : ℤ} (h : SeedData t m J E)
    (hx : x ∈ sources n X (m : ℚ)) : 0 < x ∧ Odd x :=
  pos_odd_of_mem_sources_of_pos_odd (t₁ := (m : ℤ)) (by exact_mod_cast h.pos)
    (by exact_mod_cast h.odd) (by exact_mod_cast hx)

private theorem logSourceLower_block {b : ℕ} {u : ℤ} {K : ℕ} {w : Word}
    (hw : w ∈ firstCrossing b u K) {R : ℚ} (hR : 2 * 2 ^ b ≤ R) :
    0 < src w R ∧
      Real.log (R : ℝ) + b * Real.log (4 / 3) - (rb b - u + 2) * Real.log 2 ≤
        Real.log (src w R : ℝ) := by
  have hA := eq_weight_mul_src_add_off w R
  have hoff := off_lt_two_pow_of_mem_firstCrossing hw
  have hω := Word.weight_pos w
  have hωle := weight_le_of_mem_firstCrossing hw
  have h2b : (0 : ℚ) < 2 ^ b := by positivity
  have h1 : R / 2 < w.weight * src w R := by linarith
  have hs : 0 < src w R := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨hs, ?_⟩
  have h2 : R / 2 < (2 : ℚ) ^ (1 + rb b - u) * (3 / 4) ^ b * src w R :=
    lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hωle.le hs.le)
  have h3 : (R : ℝ) / 2 < (2 : ℝ) ^ (1 + rb b - u) * (3 / 4) ^ b * (src w R : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).2 h2
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (by linarith : (0 : ℚ) < R)
  have hspos : (0 : ℝ) < src w R := by exact_mod_cast hs
  have h4 := Real.log_lt_log (by positivity) h3
  rw [Real.log_div hRpos.ne' two_ne_zero, Real.log_mul (by positivity) hspos.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_pow,
    show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv] at h4
  push_cast at h4
  linarith


private theorem logSourceLower_endpoint {t₁ : ℕ} (hodd : Odd t₁) (ht₁ : targetFloor ≤ t₁)
    {n : ℕ} {h : Fin n → Word} (hh : h ∈ centralHistories (t₁ : ℚ) n) {j : ℕ}
    (hj : j ≤ n) : 2 * 2 ^ scale j ≤ historyEndpointAt (t₁ : ℚ) h j := by
  have hh' : h ∈ centralHistories ((t₁ : ℤ) : ℚ) n := by rwa [Int.cast_natCast]
  obtain ⟨m, hm, -, hmge⟩ :=
    historyEndpointAt_large (by exact_mod_cast hodd) (by exact_mod_cast ht₁) hh' hj
  rw [Int.cast_natCast] at hm
  rw [hm]
  exact (two_mul_two_pow_le_sixteen_pow (le_trans (by norm_num) (sixteen544_le_scale j))).trans
    (by exact_mod_cast hmge)


private theorem logSourceLower_history {t₁ : ℕ} (hodd : Odd t₁) (ht₁ : targetFloor ≤ t₁)
    {n : ℕ} {h : Fin n → Word} (hh : h ∈ centralHistories (t₁ : ℚ) n) {j : ℕ}
    (hj : j ≤ n) :
    Real.log t₁ + (∑ i ∈ Finset.range j, (scale i : ℝ)) * Real.log (4 / 3) -
        2 * (j : ℝ) * Real.log 2 ≤
      Real.log (historyEndpointAt (t₁ : ℚ) h j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjn : j < n := hj
    have hR := logSourceLower_endpoint hodd ht₁ hh hjn.le
    have hw : h ⟨j, hjn⟩ ∈ firstCrossing (scale j) (rb (scale j)) (cap j) :=
      centralFamily_subset_firstCrossing _ _ (selectedTuples_mem_centralFamily hh.1 ⟨j, hjn⟩)
    have hblk := (logSourceLower_block hw hR).2
    rw [← historyEndpointAt_succ (t₁ : ℚ) h hjn] at hblk
    have := ih hjn.le
    rw [Finset.sum_range_succ]
    push_cast
    simp only [sub_self, zero_add] at hblk
    linarith


private theorem logSourceLower_absorb {n B bₙ r u S lM lR lx : ℝ}
    (hhist : lM + S * Real.log (4 / 3) - 2 * n * Real.log 2 ≤ lR)
    (hblk : lR + bₙ * Real.log (4 / 3) - (r - u + 2) * Real.log 2 ≤ lx)
    (hS : S + bₙ = B) (hu : 0 ≤ u) (hr : r ≤ 3 / 10 * bₙ) (hbn : bₙ ≤ 16544 + B / 100 + n)
    (hn : 0 ≤ n) (hN : 2 ^ 22 * (n + 1) ≤ B) (hlM : 24816 / 5 * Real.log 2 ≤ lM) :
    28559 / 100000 * B ≤ lx := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL7 : Real.log 2 < 0.694 := log_two_bounds.2
  have hF : (287682 / 10 ^ 6 : ℝ) < Real.log (4 / 3) := log_four_thirds_gt
  have hB : 0 ≤ B := le_trans (by positivity) hN
  have hSF : S * Real.log (4 / 3) + bₙ * Real.log (4 / 3) = B * Real.log (4 / 3) := by
    rw [← add_mul, hS]
  nlinarith [mul_le_mul_of_nonneg_right hr hL.le, mul_le_mul_of_nonneg_right hbn hL.le,
    mul_le_mul_of_nonneg_right hN hL.le, mul_le_mul_of_nonneg_left hF.le hB,
    mul_le_mul_of_nonneg_left hL7.le hB, mul_nonneg hu hL.le, mul_nonneg hn hL.le]


theorem log_source_two {t t₁ : ℕ} (ht : 0 < t) (ht₁ : SeedData t t₁ J E) {n : ℕ}
    (hn : covGen ≤ n) (X : ℝ) {x : ℤ} (hx : x ∈ sources n X (t₁ : ℚ)) :
    (28559 / 100000 : ℝ) * scaleSum n ≤ Real.log ((x : ℝ) / t) := by
  obtain ⟨⟨h, w⟩, hp, hsrc⟩ := mem_sources.1 hx
  have hp' : IsSelectedPair n X (t₁ : ℚ) h w := hp
  -- `t₁ > 2^{σ_sd} t ≥ 2^{σ_sd} = t_min`
  have hσ : (2 : ℕ) ^ seedShift = targetFloor := by
    rw [seedShift_def, targetFloor_def, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
  have ht₁floor : targetFloor ≤ t₁ := by
    rw [← hσ]
    exact (Nat.le_mul_of_pos_right _ ht).trans ht₁.lower.le
  have hR := logSourceLower_endpoint ht₁.odd ht₁floor hp'.mem_centralHistories le_rfl
  rw [historyEndpointAt_of_le _ _ le_rfl] at hR
  obtain ⟨hxpos, hblk⟩ := logSourceLower_block hp'.mem_firstCrossing hR
  simp only at hsrc
  rw [hsrc] at hxpos
  rw [hsrc, Rat.cast_intCast, historyEndpoint] at hblk
  have hxpos' : (0 : ℝ) < x := by exact_mod_cast hxpos
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [Real.log_div hxpos'.ne' htpos.ne']
  have hlM : 24816 / 5 * Real.log 2 ≤ Real.log t₁ - Real.log t := by
    have h2 : (2 : ℝ) ^ seedShift * t ≤ t₁ := by exact_mod_cast ht₁.lower.le
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) htpos.ne', Real.log_pow, seedShift_eq] at this
    have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
    push_cast at this
    linarith
  have hhist := logSourceLower_history ht₁.odd ht₁floor hp'.mem_centralHistories le_rfl
  set lR := Real.log (historyEndpointAt (t₁ : ℚ) h n : ℝ)
  set S := ∑ i ∈ Finset.range n, (scale i : ℝ)
  set u : ℝ := (historyShift n X (t₁ : ℚ) h : ℝ)
  have hhist' : (Real.log t₁ - Real.log t) + S * Real.log (4 / 3) -
      2 * (n : ℝ) * Real.log 2 ≤ lR - Real.log t := by linarith
  have hblk' : (lR - Real.log t) + scale n * Real.log (4 / 3) -
      (rb (scale n) - u + 2) * Real.log 2 ≤ Real.log x - Real.log t := by
    push_cast at hblk
    linarith
  refine logSourceLower_absorb hhist' hblk' ?_ (by positivity)
    (by linarith [(rb_bounds ((by norm_num : 256 ≤ 16544).trans (sixteen544_le_scale n))).2,
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ scale n)])
    (scale_le_scaleSum_div_hundred n) (Nat.cast_nonneg n)
    (by exact_mod_cast two_pow_twentyTwo_mul_succ_le_scaleSum n hn) hlM
  rw [scaleSum, Finset.sum_range_succ]
  push_cast
  rfl

private theorem kappa_gamma_bounds :
    log (4 / 3) - 1 / 12288 ≤ 2 * log 2 - log (3 + 1 / 4096) ∧
      2 * log 2 - log (3 + 1 / 4096) ≤ log (4 / 3) := by
  have h43 : log (4 / 3 : ℝ) = 2 * log 2 - log 3 := by
    rw [log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast; ring
  have hθ : log (3 + 1 / 4096 : ℝ) = log 3 + log (1 + 1 / 12288) := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 12288 by norm_num)
  have h2 : 0 ≤ log (1 + 1 / 12288 : ℝ) := log_nonneg (by norm_num)
  constructor <;> linarith


private theorem kappa_absorb {γ ℓ F B d R : ℝ} (hγlo : F - 1 / 12288 ≤ γ)
    (hγpos : 0 < γ) (hF0 : 287682 / 10 ^ 6 < F) (hB0 : 0 ≤ B)
    (hℓ : 28559 / 100000 * B ≤ ℓ)
    (hstep : γ * (d + R) ≤ ℓ + (F / 9000 + 219 / 250000) * B) :
    d + R ≤ 34881 / 10000 * ℓ := by
  have hres := ckAccelResidual_eq (K := ℝ)
  have q1 : (F / 9000 + 219 / 250000) * B ≤
      (F / 9000 + 219 / 250000) * (100000 / 28559 * ℓ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have q2 : (1 + (F / 9000 + 219 / 250000) * (100000 / 28559)) * ℓ ≤
      34881 / 10000 * γ * ℓ :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact le_of_mul_le_mul_right (by linarith : (d + R) * γ ≤ 34881 / 10000 * ℓ * γ) hγpos


theorem length_with_reserve {t t₁ : ℕ} (ht₁ : SeedData t t₁ J E) (ht : 0 < t)
    {n : ℕ} (hn : covGen ≤ n) {X : ℝ} {h : Fin n → Word} {w : Word}
    (hp : IsSelectedPair n X t₁ h w) :
    ((fullWord h w).length + 4*J : ℝ) ≤
      (34881 / 10000 : ℝ) * log ((selectedPairSource t₁ h w : ℝ) / t) := by
  have hσ : (2 : ℕ) ^ seedShift = targetFloor := by
    rw [seedShift_def, targetFloor_def, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
  have ht₁floor : targetFloor ≤ t₁ := by
    rw [← hσ]
    exact (Nat.le_mul_of_pos_right _ ht).trans ht₁.lower.le
  have hp' : IsSelectedPair n X ((t₁ : ℤ) : ℚ) h w := by rwa [Int.cast_natCast]
  have htel := valSum_fullWord_mul_log_two_le (by exact_mod_cast ht₁.odd)
    (by exact_mod_cast ht₁floor) hp'
  simp only [Int.cast_natCast] at htel
  have hval := valSum_fullWord_mul_log_two_ge hp
  obtain ⟨z, hz⟩ := hp.exists_intCast_eq_selectedPairSource
  have hlogx := log_source_two ht ht₁ hn X (src_mem_sources (p := (h, w)) hp hz)
  rw [hz, Rat.cast_intCast] at htel ⊢
  have hWB : 9000 * (widthSum n : ℝ) ≤ scaleSum n := by
    exact_mod_cast nine_thousand_mul_widthSum_le_scaleSum n hn
  have hN : (2 ^ 22 * (n + 1) : ℝ) ≤ scaleSum n := by
    exact_mod_cast two_pow_twentyTwo_mul_succ_le_scaleSum n hn
  have hbn := scale_le_scaleSum_div_hundred n
  have hguard := ckLengthGuard
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hlogt₁ : 66176 * J * log 2 ≤ log t₁ - log t := by
    have h2 : (2 : ℝ) ^ (seedShift*J) * t ≤ t₁ :=
      by exact_mod_cast (ht₁.path.size ht).1.le
    have := log_le_log (by positivity) h2
    rw [log_mul (by positivity) ht0.ne', log_pow, seedShift_eq] at this
    push_cast at this
    linarith
  have hBpos : (0 : ℝ) < scaleSum n :=
    lt_of_lt_of_le (by positivity) hN
  have hz0 : (z : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div, log_zero] at hlogx
    linarith
  rw [log_div hz0 ht0.ne'] at hlogx ⊢
  obtain ⟨hγlo, hγhi⟩ := kappa_gamma_bounds
  set ℓ := log (z : ℝ) - log t with hℓ
  set d : ℝ := ((fullWord h w).length : ℝ)
  set L := log 2
  set F := log (4 / 3)
  set B : ℝ := (scaleSum n : ℝ)
  set W : ℝ := (widthSum n : ℝ)
  set γ := 2 * L - log (3 + 1 / 4096) with hγ
  have hLpos : 0 < L := log_pos one_lt_two
  have hL7 : L < 347 / 500 := by have := log_two_bounds.2; norm_num at this ⊢; linarith
  have hF0 : (287682 / 10 ^ 6 : ℝ) < F := log_four_thirds_gt
  have hFL : F ≤ L := log_le_log (by norm_num) (by norm_num)
  have hγpos : 0 < γ := by linarith
  have hB0 : 0 ≤ B := hBpos.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p1 : F * W ≤ F * (B / 9000) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have p2 : (2 * n + 1 + n / 8 : ℝ) * L ≤ 9 / 4 * (n + 1) * (347 / 500) := by
    have : (2 * n + 1 + n / 8 : ℝ) ≤ 9 / 4 * (n + 1) := by linarith
    calc (2 * n + 1 + n / 8 : ℝ) * L ≤ 9 / 4 * (n + 1) * L :=
          mul_le_mul_of_nonneg_right this hLpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hL7.le (by positivity)
  have p2' : 9 / 4 * (n + 1) * (347 / 500 : ℝ) ≤ B / 10 ^ 6 := by
    have h1 : (n + 1 : ℝ) ≤ B / 2 ^ 22 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 9 / 4 * (347 / 500) by norm_num)
    have h3 := mul_le_mul_of_nonneg_right hguard.le hB0
    linarith
  have p3 : (scale n : ℝ) * L ≤ (16544 + B / 100 + n) * L :=
    mul_le_mul_of_nonneg_right hbn hLpos.le
  have p4 : B * L ≤ B * (7 / 10) := mul_le_mul_of_nonneg_left (by linarith) hB0
  have hstep : γ * (d + 4*J) ≤ ℓ + (F / 9000 + 219 / 250000) * B := by
    have s1 : (2 * L - log (3 + 1 / 4096)) * d ≤
        log (z : ℝ) - log t₁ + F * W + (2 * n + 1) * L + scale n / 8 * L := by
      linarith only [htel, hval]
    have jl := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ J by exact_mod_cast ht₁.path.depth) hLpos.le
    have gj := mul_le_mul_of_nonneg_right (show γ ≤ L by linarith) (Nat.cast_nonneg J : (0:ℝ) ≤ J)
    rw [hγ] at gj ⊢
    linarith only [jl, gj, s1, p1, p2, p2', p3, p4, hγhi, hγ, hFL, hlogt₁, hLpos, hℓ]
  exact kappa_absorb hγlo hγpos hF0 hB0 hlogx hstep

private theorem time_exists_src_eq_collatz_iterate :
    ∀ (w : Word) {R : ℕ}, 0 < R → Odd R → Admissible (R : ℚ) w →
      ∃ m : ℕ, src w R = m ∧ collatz^[w.length + Word.valSum w] m = R
  | [], R, _, _, _ => ⟨R, by simp⟩
  | a :: v, R, hpos, hodd, hw => by
    rw [show a :: v = [a] ++ v from rfl, admissible_append] at hw
    obtain ⟨ha, hv⟩ := hw
    have ha' : Admissible ((R : ℤ) : ℚ) [a] := by rwa [Int.cast_natCast]
    have hposZ : (0 : ℤ) < R := by exact_mod_cast hpos
    have hoddZ : Odd (R : ℤ) := by exact_mod_cast hodd
    obtain ⟨m, k, hm, hk, hmk⟩ :=
      ha'.exists_collatz_iterate_inverseOrbit hposZ hoddZ (i := 0) (by simp)
    obtain ⟨z, hz, hzpos, hzodd⟩ := ha'.exists_src_eq_pos_odd hposZ hoddZ
    rw [Int.cast_natCast] at hm hk hz
    have hsm : src [a] (R : ℚ) = m := by
      rw [← hm]; rfl
    have hkR : k = R := by
      rw [inverseOrbit_zero] at hk; exact_mod_cast hk.symm
    have hzm : (z : ℤ) = m := by
      have := hz.symm.trans hsm; exact_mod_cast this
    have hmpos : 0 < m := by omega
    have hmodd : Odd m := by
      have : Odd (m : ℤ) := hzm ▸ hzodd
      exact_mod_cast this
    rw [hsm] at hv
    obtain ⟨p, hp, hpm⟩ := time_exists_src_eq_collatz_iterate v hmpos hmodd hv
    refine ⟨p, ?_, ?_⟩
    · rw [show a :: v = [a] ++ v from rfl, src_append, hsm, hp]
    · simp only [List.getElem_cons_zero] at hmk
      rw [List.length_cons, Word.valSum_cons,
        show v.length + 1 + ((a : ℕ) + Word.valSum v) =
          (1 + (a : ℕ)) + (v.length + Word.valSum v) by ring,
        Function.iterate_add_apply, hpm, hmk, hkR]
theorem ordinary_two {t t₁ : ℕ} (ht₁ : SeedData t t₁ J E) (ht : 0 < t) {n : ℕ}
    (hn : covGen ≤ n) {X : ℝ} {x : ℤ} (hx : x ∈ sources n X (t₁ : ℚ)) :
    ReachWithin collatz t x.toNat ⌊(523 / 50 : ℝ) * Real.log ((x : ℝ) / t)⌋₊ := by
  obtain ⟨⟨h, w⟩, hp, hsrc⟩ := mem_sources.1 hx
  have hp : IsSelectedPair n X t₁ h w := hp
  set W := fullWord h w with hW
  have hadm : Admissible (t₁ : ℚ) W := by
    rw [hW, fullWord, admissible_append]
    refine ⟨admissible_concatWord_of_mem_centralHistories hp.mem_centralHistories, ?_⟩
    have := hp.admissible
    rwa [historyEndpoint_eq_src] at this
  have hsrcW : src W (t₁ : ℚ) = x := by
    rw [← hsrc, historyEndpoint_eq_src, hW, fullWord, src_append]
  obtain ⟨m, hm, hmM⟩ := time_exists_src_eq_collatz_iterate W ht₁.pos ht₁.odd hadm
  have hxm : x = m := by
    have := hsrcW.symm.trans hm; exact_mod_cast this
  subst hxm
  have p := ht₁.path
  let k := E
  have hiter : collatz^[(k + 2*J) + (W.length + Word.valSum W)] m = t := by
    rw [Function.iterate_add_apply, hmM, p.ordinary]
  refine ⟨_, ?_, by simpa using hiter⟩
  have hp' : IsSelectedPair n X ((t₁ : ℤ) : ℚ) h w := by rwa [Int.cast_natCast]
  have ht₁floor : targetFloor ≤ t₁ := by
    have hσ : (2 : ℕ) ^ seedShift = targetFloor := by
      rw [seedShift_def, targetFloor_def, pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl]
    rw [← hσ]
    exact (Nat.le_mul_of_pos_right _ ht).trans ht₁.lower.le
  have htel := valSum_fullWord_mul_log_two_le (by exact_mod_cast ht₁.odd)
    (by exact_mod_cast ht₁floor) hp'
  simp only [Int.cast_natCast] at htel
  clear ht₁floor
  have hkap := length_with_reserve ht₁ ht hn hp
  rw [← hW] at htel hkap
  have hxR : ((selectedPairSource (t₁ : ℚ) h w : ℚ) : ℝ) = (m : ℝ) := by
    rw [selectedPairSource, hsrc]; push_cast; rfl
  rw [hxR] at htel hkap
  clear_value W
  clear hxR hx hp hp' hsrc hsrcW hadm hW hm
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have ht₁pos : (0 : ℝ) < t₁ := by exact_mod_cast ht₁.pos
  have hmpos : (0 : ℝ) < m := by
    have hfix : ∀ j : ℕ, collatz^[j] 0 = 0 := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; have := ht₁.pos; rw [hfix] at hmM; omega
    · exact_mod_cast h0
  set ℓ := log ((m : ℝ) / t) with hℓ
  have hℓeq : ℓ = log (m : ℝ) - log t := log_div hmpos.ne' htpos.ne'
  set d : ℝ := (W.length : ℝ) with hd
  set A : ℝ := (Word.valSum W : ℝ) with hA
  set L := log 2 with hL
  set θ := log (3 + 1 / 4096) with hθ
  have hLpos : 0 < L := log_pos one_lt_two
  have hseed : (k : ℝ) * L ≤ log t₁ + 4*J*θ - log t := by
    have hb : (2:ℝ)^k*t ≤ 16^J*t₁ := by exact_mod_cast (p.size ht).2.2
    have hb' : (2:ℝ)^k*t ≤ t₁*(3+1/4096:ℝ)^(4*J) := by
      rw [mul_comm (16^J:ℝ)] at hb
      rw [pow_mul]
      exact hb.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) ht₁pos.le)
    have hh := log_le_log (by positivity) hb'
    rw [log_mul (by positivity) htpos.ne',log_mul ht₁pos.ne' (by positivity),log_pow,log_pow] at hh
    push_cast at hh
    rw [hL,hθ]
    linarith
  have hlog3 : log 3 ≤ 317 / 200 * L := by
    have := logb_two_three_bounds.2
    rw [logb, div_lt_iff₀ hLpos] at this
    linarith
  have hθhi : θ ≤ log 3 + 1 / 12288 := by
    have hθeq : θ = log 3 + log (1 + 1 / 12288) := by
      rw [hθ, ← log_mul (by norm_num) (by norm_num)]; norm_num
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 12288 by norm_num)
    linarith
  have hL2 := log_two_gt_693147180
  have hres := ckOrdinaryResidual_eq (K := ℝ)
  have hθpos : 0 < θ := log_pos (by norm_num)
  have hℓ0 : 0 ≤ ℓ := by
    have : (0 : ℝ) ≤ d + 4*J := by positivity
    linarith only [this,hkap]
  have hconst : (34881 / 10000 : ℝ) * (L + θ) + 1 ≤ 523 / 50 * L := by
    rw [← hL] at hL2
    nlinarith
  have hrL : ((k + 2*J + (W.length + Word.valSum W) : ℕ) : ℝ) * L ≤
      (34881 / 10000 * (L + θ) + 1) * ℓ := by
    have e : ((k + 2*J + (W.length + Word.valSum W) : ℕ) : ℝ) * L =
        (d + 2*J) * L + A * L + (k : ℝ) * L := by
      rw [hd, hA]; push_cast; ring
    have k1 : (d + 4*J) * (L + θ) ≤ (34881 / 10000 * ℓ) * (L + θ) :=
      mul_le_mul_of_nonneg_right hkap (by positivity)
    rw [e]
    have hJL : (0:ℝ) ≤ J * L := by positivity
    linarith
  have hfin : ((k + 2*J + (W.length + Word.valSum W) : ℕ) : ℝ) ≤ 523 / 50 * ℓ := by
    have : ((k + 2*J + (W.length + Word.valSum W) : ℕ) : ℝ) * L ≤ (523 / 50 * ℓ) * L := by
      have := mul_le_mul_of_nonneg_right hconst hℓ0
      nlinarith
    exact le_of_mul_le_mul_right this hLpos
  have hcast : ((m : ℤ) : ℝ) = (m : ℝ) := rfl
  simp only [hcast]
  exact Nat.le_floor hfin

theorem accel_two {t t₁ : ℕ} (ht : 0 < t) (ht₁ : SeedData t t₁ J E)
    {n : ℕ} (hn : covGen ≤ n) {X : ℝ} {x : ℤ} (hx : x ∈ sources n X (t₁ : ℚ)) :
    ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) x.toNat
      ⌊(34881 / 10000 : ℝ) * log ((x : ℝ) / t)⌋₊ := by
  obtain ⟨⟨h, w⟩, hpair, hsrc⟩ := hx
  have hp : IsSelectedPair n X (t₁ : ℚ) h w := hpair
  dsimp only at hsrc
  set W := fullWord h w with hW
  have hadm : Admissible (t₁ : ℚ) W := by
    rw [hW, fullWord, admissible_append]
    refine ⟨hp.mem_centralHistories.2, ?_⟩
    have := hp.admissible
    rwa [historyEndpoint_eq_src] at this
  have hsrcW : src W (t₁ : ℚ) = x := by
    rw [← hsrc, historyEndpoint_eq_src, hW, fullWord, src_append]
  have hadmZ : Admissible ((t₁ : ℤ) : ℚ) W := by rwa [Int.cast_natCast]
  have hmpos : (0 : ℤ) < t₁ := by exact_mod_cast ht₁.pos
  obtain ⟨m, hm, hmt₁⟩ :=
    hadmZ.exists_collatzAccel_iterate_src hmpos (by exact_mod_cast ht₁.odd)
  rw [Int.cast_natCast] at hm
  replace hmt₁ : collatzAccel^[W.length] m = t₁ := by exact_mod_cast hmt₁
  have hxm : x = m := by
    have := hsrcW.symm.trans hm; exact_mod_cast this
  subst hxm
  have p := ht₁.path
  have hkap := length_with_reserve ht₁ ht hn hp
  rw [← hW, selectedPairSource, hsrc, Rat.cast_intCast] at hkap
  have hle : W.length + 2*J ≤ ⌊(34881 / 10000 : ℝ) * log (((m : ℤ) : ℝ) / t)⌋₊ :=
    Nat.le_floor (by push_cast at hkap ⊢; linarith [Nat.cast_nonneg (α:=ℝ) J])
  refine ⟨W.length + 2*J, hle, ?_⟩
  rw [Int.toNat_natCast, Nat.add_comm W.length, Function.iterate_add_apply, hmt₁]
  exact p.accel ht


end CollatzPosDens.TwoStep.Cascade
