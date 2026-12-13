/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

-- R80. Adapted from Axiom Math's ChEnvelope, ChFrontPascal, ChFrontEnd
-- and ChPrimitiveDecay. Add arbitrary bounded weights on the total cost.
import CollatzPosDens.FourierDecay.ChPrimitiveDecay
import CollatzPosDens.CharSum.ChEnvelope
import CollatzPosDens.CharSum.ChFrontEnd
import CollatzPosDens.Transfer.S02DstarEq
open CollatzPosDens Finset
namespace R80
noncomputable def weighted (γ : ℤ → ℂ) (n : ℕ) (ξ : ResidueGroup n) :=
  ∑' w : {w : Word | w.length = n},
      ((2 : ℂ) ^ (w : Word).valSum)⁻¹ *
        fxChar n (-(dyadicRed n ⟨off w, off_mem_dyadicRationals w⟩ * ξ)) * γ (w : Word).valSum

variable (γ : ℤ → ℂ) (hγ : ∀ a, ‖γ a‖ ≤ 1)
include hγ

private theorem wsumm (n : ℕ) (ξ : ResidueGroup n) (k j : ℕ) (s : ℤ) :
    Summable fun w : {w : Word | w.length = k} =>
      ‖(2⁻¹ : ℂ) ^ (w : Word).valSum * chPairProduct n ξ j s w * γ (s + (w : Word).valSum)‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_norm_chPairProduct_series n ξ k j s)
  intro w
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hγ _))

section
omit hγ
private theorem sum_Iio_succ_cons {m : ℕ} (x : ℤ) (p : Fin m → ℤ) (i : Fin m) :
    ∑ l ∈ Iio i.succ, (Fin.cons x p : Fin (m + 1) → ℤ) l = x + ∑ l ∈ Iio i, p l := by
  have h : Iio i.succ = insert 0 ((Iio i).image Fin.succ) := by
    rw [Fin.finsetImage_succ_Iio]
    ext l
    simp only [mem_Iio, mem_insert, mem_Ioo]
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
    · simp
    · simp [Fin.succ_pos]
  rw [h, sum_insert (by simp), sum_image (Fin.succ_injective _).injOn]
  simp

/-- The envelope series of length `m + 1` is the sum over `b` of `ϖ(b) Fp(j, s, b)` times the
envelope series of length `m` at `(j + 1, s + b)`. -/
private theorem hasSum_tsum_chEnvelopeRhs_succ (n : ℕ) (ξ : ResidueGroup n) (m j : ℕ) (s : ℤ) :
    HasSum (fun b : ℕ => varpi b * chPairFactor n ξ j s b *
      ∑' b' : Fin m → ℤ, (∏ i, varpi (b' i)) *
        ∏ i : Fin m, chPairFactor n ξ (j + 1 + i) (s + b + ∑ l ∈ Iio i, b' l) (b' i))
      (∑' b : Fin (m + 1) → ℤ, (∏ i, varpi (b i)) *
        ∏ i : Fin (m + 1), chPairFactor n ξ (j + i) (s + ∑ l ∈ Iio i, b l) (b i)) := by
  set R : ℤ → ℝ := fun t => ∑' b' : Fin m → ℤ, (∏ i, varpi (b' i)) *
    ∏ i : Fin m, chPairFactor n ξ (j + 1 + i) (t + ∑ l ∈ Iio i, b' l) (b' i)
  have hR01 (t : ℤ) : R t ∈ Set.Icc (0 : ℝ) 1 := tsum_chEnvelopeRhs_mem_Icc n ξ m (j + 1) t
  set u : ℤ → ℝ := fun b => varpi b * chPairFactor n ξ j s b * R (s + b) with hu
  have hu0 (b : ℤ) : 0 ≤ u b :=
    mul_nonneg (mul_nonneg (varpi_nonneg b) (chPairFactor_nonneg _ _ _ _ _)) (hR01 _).1
  have hu1 (b : ℤ) : u b ≤ varpi b := by
    refine (mul_le_of_le_one_right (mul_nonneg (varpi_nonneg b)
      (chPairFactor_nonneg _ _ _ _ _)) (hR01 _).2).trans ?_
    exact mul_le_of_le_one_right (varpi_nonneg b) (chPairFactor_le_one _ _ _ _ _)
  have hsum : Summable fun b : ℕ => u b :=
    (hasSum_varpi.summable.comp_injective Nat.cast_injective).of_nonneg_of_le
      (fun b => hu0 b) (fun b => hu1 b)
  refine hsum.hasSum_iff.mpr ?_
  have hsplit (b : ℤ) (b' : Fin m → ℤ) :
      (∏ i, varpi ((Fin.cons b b' : Fin (m + 1) → ℤ) i)) *
        ∏ i : Fin (m + 1), chPairFactor n ξ (j + i)
          (s + ∑ l ∈ Iio i, (Fin.cons b b' : Fin (m + 1) → ℤ) l)
          ((Fin.cons b b' : Fin (m + 1) → ℤ) i) =
      varpi b * chPairFactor n ξ j s b * ((∏ i, varpi (b' i)) *
        ∏ i : Fin m, chPairFactor n ξ (j + 1 + i) (s + b + ∑ l ∈ Iio i, b' l) (b' i)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, sum_Iio_succ_cons, Fin.val_succ,
      Fin.val_zero, add_zero]
    have h0 : (Iio (0 : Fin (m + 1))) = ∅ := by
      ext l
      simp
    rw [h0, sum_empty, add_zero]
    have h1 : ∀ i : Fin m, j + (i + 1 : ℕ) = j + 1 + i := fun i => by omega
    simp only [h1, add_assoc]
    ring
  have hsumm := (Fin.consEquiv fun _ : Fin (m + 1) => ℤ).summable_iff.mpr
    (summable_chEnvelopeRhs n ξ (m + 1) j s)
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ℤ).tsum_eq]
  refine Eq.trans ?_ hsumm.tsum_prod.symm
  simp only [Function.comp_apply, Fin.consEquiv_apply, hsplit, tsum_mul_left]
  change ∑' b : ℕ, u b = ∑' b : ℤ, u b
  refine Function.Injective.tsum_eq Nat.cast_injective (f := u) ?_
  intro b hb
  have : 2 ≤ b := by
    by_contra h
    exact hb (by simp [hu, varpi_of_le_one (show b ≤ 1 by omega)])
  exact ⟨b.toNat, Int.toNat_of_nonneg (by omega)⟩

end
private theorem norm_tsum_chPairProduct_le_one (n : ℕ) (ξ : ResidueGroup n) (k j : ℕ) (s : ℤ) :
    ‖∑' w : {w : Word | w.length = k}, (2⁻¹ : ℂ) ^ (w : Word).valSum *
      chPairProduct n ξ j s w * γ (s + (w : Word).valSum)‖ ≤ 1 := by
  refine (norm_tsum_le_tsum_norm (wsumm γ hγ n ξ k j s)).trans
    (le_of_eq_of_le rfl ?_)
  have h := congrArg ENNReal.toReal (geomMass_setOf_length_eq k)
  rw [geomMass_def, ENNReal.tsum_toReal_eq (fun w => by simp [Word.massWeight]),
    ENNReal.toReal_one] at h
  rw [← h]
  refine Summable.tsum_le_tsum (fun w => ?_) (wsumm γ hγ n ξ k j s)
    (ENNReal.summable_toReal (by rw [← geomMass_def, geomMass_setOf_length_eq]; simp))
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hγ _)).trans_eq ?_)
  simp [norm_chPairProduct, Word.massWeight, ENNReal.toReal_pow, ENNReal.toReal_inv]

private theorem tsum_chPairProduct_length_add_two (n : ℕ) (ξ : ResidueGroup n) (k j : ℕ) (s : ℤ) :
    ∑' w : {w : Word | w.length = k + 2}, (2⁻¹ : ℂ) ^ (w : Word).valSum *
      chPairProduct n ξ j s w * γ (s + (w : Word).valSum) =
    ∑' b : ℕ, (∑ p ∈ (antidiagonal b).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2),
        (2 : ℂ) ^ (-(b : ℤ)) *
          fxChar n (-((2 : ResidueGroup n) ^ p.2 + 3) * chPairPoint n j (s + b) * ξ)) *
      ∑' w : {w : Word | w.length = k}, (2⁻¹ : ℂ) ^ (w : Word).valSum *
        chPairProduct n ξ (j + 1) (s + b) w * γ ((s + b) + (w : Word).valSum) := by
  set L : ℤ → ℂ := fun t => ∑' w : {w : Word | w.length = k}, (2⁻¹ : ℂ) ^ (w : Word).valSum *
    chPairProduct n ξ (j + 1) t w * γ (t + (w : Word).valSum) with hL
  set c : ℕ → ℕ → ℂ := fun b a₂ =>
    (2 : ℂ) ^ (-(b : ℤ)) *
      fxChar n (-((2 : ResidueGroup n) ^ a₂ + 3) * chPairPoint n j (s + b) * ξ) with hc
  let e : (ℕ+ × ℕ+) × {w : Word | w.length = k} ≃ {w : Word | w.length = k + 2} :=
    (Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl ℕ+) (Word.consLengthEquiv k)).trans
        (Word.consLengthEquiv (k + 1)))
  have he (a₁ a₂ : ℕ+) (w : {w : Word | w.length = k}) :
      (e ((a₁, a₂), w) : Word) = a₁ :: a₂ :: (w : Word) := rfl
  have hterm (a₁ a₂ : ℕ+) (w : {w : Word | w.length = k}) :
      (2⁻¹ : ℂ) ^ (e ((a₁, a₂), w) : Word).valSum * chPairProduct n ξ j s (e ((a₁, a₂), w)) * γ (s + ((e ((a₁, a₂), w)) : Word).valSum) =
        c ((a₁ : ℕ) + a₂) a₂ * ((2⁻¹ : ℂ) ^ (w : Word).valSum *
          chPairProduct n ξ (j + 1) (s + (((a₁ : ℕ) + a₂ : ℕ) : ℤ)) w * γ ((s + (((a₁ : ℕ) + a₂ : ℕ) : ℤ)) + (w : Word).valSum)) := by
    rw [he, chPairProduct_cons_cons, Word.valSum_cons, Word.valSum_cons]
    have hs : s + ((a₁ : ℕ) : ℤ) + ((a₂ : ℕ) : ℤ) = s + (((a₁ : ℕ) + a₂ : ℕ) : ℤ) := by
      push_cast
      ring
    simp only [hc, hs, neg_mul, zpow_neg, zpow_natCast, inv_pow, pow_add]
    push_cast
    simp only [add_assoc]
    ring
  have hT := (wsumm γ hγ n ξ (k + 2) j s).of_norm
  rw [← e.summable_iff] at hT
  rw [← e.tsum_eq]
  refine (hT.tsum_prod).trans ?_
  have hF (p : ℕ+ × ℕ+) :
      ∑' w : {w : Word | w.length = k}, (2⁻¹ : ℂ) ^ (e (p, w) : Word).valSum *
        chPairProduct n ξ j s (e (p, w)) * γ (s + ((e (p, w)) : Word).valSum) =
      c ((p.1 : ℕ) + p.2) p.2 * L (s + (((p.1 : ℕ) + p.2 : ℕ) : ℤ)) := by
    simp only [hterm, tsum_mul_left]
    rfl
  have hFs := hT.prod
  simp only [Function.comp_apply, hF] at hFs ⊢
  set G : ℕ × ℕ → ℂ := fun q =>
    if 1 ≤ q.1 ∧ 1 ≤ q.2 then c (q.1 + q.2) q.2 * L (s + (q.1 + q.2 : ℕ)) else 0 with hG
  have hGφ (p : ℕ+ × ℕ+) : G (Prod.map PNat.val PNat.val p) =
      c ((p.1 : ℕ) + p.2) p.2 * L (s + (((p.1 : ℕ) + p.2 : ℕ) : ℤ)) := by
    simp [hG, Nat.one_le_iff_ne_zero, PNat.ne_zero]
  simp only [← hGφ] at hFs ⊢
  rw [tsum_pnat_prod_eq_tsum_antidiagonal G (fun _ h => ite_eq_right h) hFs]
  refine tsum_congr fun b => ?_
  rw [sum_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_filter, mem_antidiagonal] at hq
  simp only [hG, hq.1, ite_eq_left hq.2]
  simp [hc, hL]
theorem norm_tsum_chPairProduct_le (n : ℕ) (ξ : ResidueGroup n) :
    ∀ (k j : ℕ) (s : ℤ),
      ‖∑' w : {w : Word | w.length = k}, (2⁻¹ : ℂ) ^ (w : Word).valSum *
          chPairProduct n ξ j s w * γ (s + (w : Word).valSum)‖ ≤
        ∑' b : Fin (k / 2) → ℤ, (∏ i, varpi (b i)) *
          ∏ i : Fin (k / 2), chPairFactor n ξ (j + i) (s + ∑ l ∈ Iio i, b l) (b i)
  | 0, j, s => (norm_tsum_chPairProduct_le_one γ hγ n ξ 0 j s).trans_eq (by simp)
  | 1, j, s => (norm_tsum_chPairProduct_le_one γ hγ n ξ 1 j s).trans_eq (by simp)
  | k + 2, j, s => by
    rw [tsum_chPairProduct_length_add_two γ hγ, show (k + 2) / 2 = k / 2 + 1 by omega]
    refine tsum_of_norm_bounded (hasSum_tsum_chEnvelopeRhs_succ n ξ (k / 2) j s) fun b => ?_
    rw [norm_mul]
    exact mul_le_mul (norm_sum_chFiber_eq n ξ j s b).le
      (norm_tsum_chPairProduct_le n ξ k (j + 1) _)
      (norm_nonneg _) (mul_nonneg (varpi_nonneg _) (chPairFactor_nonneg _ _ _ _ _))


omit hγ in
private theorem chPairFactor_iio_eq_chRawFactor_iic (n : ℕ) (ξ : ResidueGroup n) {J : ℕ}
    (b : Fin J → ℤ) (i : Fin J) :
    chPairFactor n ξ (1 + i) (0 + ∑ l ∈ Iio i, b l) (b i) =
      chRawFactor n ξ (b i) ((i : ℤ) + 1, ∑ l ∈ Iic i, b l) := by
  rw [chPairFactor_eq_norm_sum_exp_bkTheta, zero_add, ← Iio_insert, sum_insert (by simp),
    add_comm (b i)]
  push_cast
  rw [add_comm (1 : ℤ)]

/-- **Front Pascal bound.** For every `ξ ∈ G_n`, writing `J = ⌊n / 2⌋`,
`|μ̂_n(ξ)| ≤ ∑_{b ∈ ℤ^J} ∏_i ϖ(b_i) ∏_i φ_{b_i}((i, b_1 + ⋯ + b_i))`, the series on the right
being convergent. -/
theorem norm_refLawDft_le_tsum_chPairFactor (n : ℕ) (ξ : ResidueGroup n) :
    ‖weighted γ n ξ‖ ≤
      ∑' b : Fin (n / 2) → ℤ, (∏ i, varpi (b i)) *
        ∏ i : Fin (n / 2), chRawFactor n ξ (b i) ((i : ℤ) + 1, ∑ l ∈ Iic i, b l) ∧
    Summable fun b : Fin (n / 2) → ℤ ↦ (∏ i, varpi (b i)) *
        ∏ i : Fin (n / 2), chRawFactor n ξ (b i) ((i : ℤ) + 1, ∑ l ∈ Iic i, b l) := by
  have hterm : (fun b : Fin (n / 2) → ℤ ↦ (∏ i, varpi (b i)) *
        ∏ i : Fin (n / 2), chRawFactor n ξ (b i) ((i : ℤ) + 1, ∑ l ∈ Iic i, b l)) =
      fun b ↦ (∏ i, varpi (b i)) *
        ∏ i : Fin (n / 2), chPairFactor n ξ (1 + i) (0 + ∑ l ∈ Iio i, b l) (b i) := by
    funext b
    simp only [chPairFactor_iio_eq_chRawFactor_iic]
  rw [hterm]
  refine ⟨?_, summable_chEnvelopeRhs n ξ (n / 2) 1 0⟩
  refine le_of_eq_of_le ?_ (norm_tsum_chPairProduct_le γ hγ n ξ n 1 0)
  unfold weighted
  congr 1
  refine tsum_congr fun w => ?_
  rw [inv_pow, ← fxChar_neg_dyadicRed_off_mul_eq_chPairProduct n ξ le_rfl 0 w]
  have hw : (⟨off w, off_mem_dyadicRationals w⟩ : dyadicRationals) =
      ⟨(3 : ℚ) ^ (2 * (1 - 1)) * 2 ^ (-(0 : ℤ)) * off w,
        three_pow_mul_two_zpow_mul_off_mem_dyadicRationals 1 0 w⟩ :=
    Subtype.ext (by simp)
  rw [hw, zero_add]


section
omit hγ
private theorem hasSum_chBlockWeight_mul_chQ_chBlockPoint (n : ℕ) (ξ : ResidueGroup n) (ε : ℝ) :
    HasSum (fun β : {b : List ℤ × ℤ // b.2 ∈ ({4, 5} : Set ℤ)} ↦
        chBlockWeight β * chQ n ξ ε (chBlockPoint β))
      (∑' h : bkPoints, holdLaw h.1.1.toNat h.1.2 * chQ n ξ ε h) := by
  set B := {b : List ℤ × ℤ // b.2 ∈ ({4, 5} : Set ℤ)}
  set g : B → ℝ := fun β ↦ chBlockWeight β * chQ n ξ ε (chBlockPoint β)
  have hg : Summable g := hasSum_prod_chBlockWeight_single.summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (chBlockWeight_nonneg _) (chQ_nonneg _ _ _ _))
    fun _ ↦ mul_le_of_le_one_right (chBlockWeight_nonneg _) (chQ_le_one _ _ _ _)
  let bpt : B → bkPoints := fun β ↦ ⟨chBlockPoint β, chBlockPoint_mem_bkPoints _⟩
  have hfib := hg.hasSum.tsum_fiberwise bpt
  suffices hfun : (fun c ↦ ∑' b : ↥(bpt ⁻¹' {c}), g b) =
      fun h : bkPoints ↦ holdLaw h.1.1.toNat h.1.2 * chQ n ξ ε h by
    rw [hfun] at hfib
    exact hfib.tsum_eq ▸ hg.hasSum
  funext h
  let e : ↥(bpt ⁻¹' {h}) ≃
      {β : List ℤ × ℤ // β.2 ∈ ({4, 5} : Set ℤ) ∧ chBlockPoint β = h} :=
    { toFun := fun β ↦ ⟨β.1.1, β.1.2, congrArg Subtype.val β.2⟩
      invFun := fun β ↦ ⟨⟨β.1, β.2.1⟩, Subtype.ext β.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hg' (β : ↥(bpt ⁻¹' {h})) : g β = chBlockWeight (e β).1 * chQ n ξ ε h := by
    have : chBlockPoint β.1.1 = h := congrArg Subtype.val β.2
    simp only [g, e, Equiv.coe_fn_mk, this]
  rw [tsum_congr hg', e.tsum_eq (fun β ↦ chBlockWeight β.1 * chQ n ξ ε h), tsum_mul_right,
    holdLaw_eq_tsum_chBlockWeight h.2]

/-- The prefix sums of a tuple, read as a list. -/
private theorem sum_take_ofFn_eq_sum_Iio {J : ℕ} (b : Fin J → ℤ) (i : Fin J) :
    ((List.ofFn b).take i).sum = ∑ l ∈ Iio i, b l := by
  induction J with
  | zero => exact i.elim0
  | succ J ih =>
    rw [List.ofFn_succ]
    induction i using Fin.cases with
    | zero =>
      have h0 : Iio (0 : Fin (J + 1)) = ∅ := by
        ext l
        simp
      simp [h0]
    | succ i =>
      rw [Fin.val_succ, List.take_succ_cons, List.sum_cons, ih]
      have h : Iio i.succ = insert 0 ((Iio i).image Fin.succ) := by
        rw [Fin.finsetImage_succ_Iio]
        ext l
        simp only [mem_Iio, mem_insert, mem_Ioo]
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩ <;> simp [Fin.succ_pos]
      rw [h, sum_insert (by simp), sum_image (Fin.succ_injective _).injOn]

private theorem summable_prod_varpi_mul {J : ℕ} (G : List ℤ → ℝ)
    (hG0 : ∀ b, 0 ≤ G b) (hG1 : ∀ b, G b ≤ 1) :
    Summable fun b : Fin J → ℤ ↦ (∏ i, varpi (b i)) * G (List.ofFn b) :=
  (hasSum_prod_varpi J).summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (prod_nonneg fun _ _ ↦ varpi_nonneg _) (hG0 _))
    fun _ ↦ mul_le_of_le_one_right (prod_nonneg fun _ _ ↦ varpi_nonneg _) (hG1 _)

/-- Inserting the law of the raw word: `∑_b ∏_i ϖ(b_i) G(b) = ∑_{β ∈ 𝔅^J} ∏_k bw(βᵏ) G(raw_J(β))`
for a function `G` with values in `[0, 1]`. -/
private theorem tsum_varpi_mul_eq_tsum_chBlockWeight_mul (J : ℕ) (G : List ℤ → ℝ)
    (hG0 : ∀ b, 0 ≤ G b) (hG1 : ∀ b, G b ≤ 1) :
    ∑' b : Fin J → ℤ, (∏ i, varpi (b i)) * G (List.ofFn b) =
      ∑' β : Fin J → {b : List ℤ × ℤ // b.2 ∈ ({4, 5} : Set ℤ)},
        (∏ k, chBlockWeight (β k)) * G (chRaw J (List.ofFn fun k ↦ (β k).1)) := by
  let F : (Fin J → ℤ) × (Fin J → {b : List ℤ × ℤ // b.2 ∈ ({4, 5} : Set ℤ)}) → ℝ := fun x ↦
    ((∏ k, chBlockWeight (x.2 k)) *
      if chRaw J (List.ofFn fun k ↦ (x.2 k).1) = List.ofFn x.1 then 1 else 0) *
        G (List.ofFn x.1)
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ mul_nonneg (mul_nonneg
    (prod_nonneg fun k _ ↦ chBlockWeight_nonneg _) (by split_ifs <;> norm_num)) (hG0 _)
  have hb : ∀ b, HasSum (fun c ↦ F (b, c)) ((∏ i, varpi (b i)) * G (List.ofFn b)) :=
    fun b ↦ (hasSum_prod_chBlockWeight_chRaw_eq le_rfl b).mul_right _
  have hF : Summable F := by
    rw [summable_prod_of_nonneg hF0]
    exact ⟨fun b ↦ (hb b).summable, by
      simpa only [(hb _).tsum_eq] using summable_prod_varpi_mul G hG0 hG1⟩
  have hc : ∀ c : Fin J → {b : List ℤ × ℤ // b.2 ∈ ({4, 5} : Set ℤ)}, HasSum (fun b ↦ F (b, c))
      ((∏ k, chBlockWeight (c k)) * G (chRaw J (List.ofFn fun k ↦ (c k).1))) := by
    intro c
    have hlen : (chRaw J (List.ofFn fun k ↦ (c k).1)).length = J :=
      length_chRaw_of_le_length (by simp)
    set b₀ : Fin J → ℤ := fun i ↦ (chRaw J (List.ofFn fun k ↦ (c k).1))[(i : ℕ)]'(by omega)
    have hb₀ : List.ofFn b₀ = chRaw J (List.ofFn fun k ↦ (c k).1) :=
      List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [b₀]
    have : (fun b ↦ F (b, c)) = fun b ↦
        if b = b₀ then (∏ k, chBlockWeight (c k)) * G (chRaw J (List.ofFn fun k ↦ (c k).1))
        else 0 := by
      funext b
      by_cases h : b = b₀
      · subst h
        simp [F, hb₀]
      · have : chRaw J (List.ofFn fun k ↦ (c k).1) ≠ List.ofFn b := fun h' ↦
          h (List.ofFn_injective (h'.symm.trans hb₀.symm))
        simp [F, h, this]
    rw [this]
    exact hasSum_ite_eq b₀ _
  exact (hF.hasSum.prod_fiberwise hb).tsum_eq.trans
    (((Equiv.prodComm _ _).hasSum_iff.mpr hF.hasSum).prod_fiberwise hc).tsum_eq.symm

private theorem prod_chRawFactor_le_chPenalty_ofFn {n : ℕ} (ξ : ResidueGroup n) {ε : ℝ}
    (hε : (epsStar : ℝ) ≤ ε) (b : Fin (n / 2) → ℤ) :
    ∏ i : Fin (n / 2), chRawFactor n ξ (b i) ((i : ℤ) + 1, ∑ l ∈ Iic i, b l) ≤
      chPenalty n ξ ε (List.ofFn b) := by
  refine le_of_eq_of_le ?_ (prod_chPairFactor_le_chPenalty hε (List.ofFn b))
  rw [← Fin.prod_congr' _ (List.length_ofFn).symm]
  refine prod_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) < (List.ofFn b).length := by simp
  simp only [Fin.val_cast, Fin.getElem_fin, List.getElem_ofFn]
  rw [← List.take_concat_get' _ _ hi, List.sum_append, sum_take_ofFn_eq_sum_Iio,
    ← Iio_insert, sum_insert (by simp)]
  simp [add_comm]


end
theorem norm_refLawDft_le_tsum_holdLaw_mul_chQ (n : ℕ) (ξ : ResidueGroup n) {ε : ℝ}
    (hε : (epsStar : ℝ) ≤ ε) :
    ‖weighted γ n ξ‖ ≤ ∑' h : bkPoints, holdLaw h.1.1.toNat h.1.2 * chQ n ξ ε h := by
  obtain ⟨hP, hS1⟩ := norm_refLawDft_le_tsum_chPairFactor γ hγ n ξ
  refine hP.trans <|
    (Summable.tsum_le_tsum (fun b ↦ mul_le_mul_of_nonneg_left
      (prod_chRawFactor_le_chPenalty_ofFn ξ hε b) (prod_nonneg fun i _ ↦ varpi_nonneg _)) hS1
      (summable_prod_varpi_mul _ (fun b ↦ (chPenalty_pos _ _ _ _).le)
        (chPenalty_le_one _ _ _))).trans ?_
  rw [tsum_varpi_mul_eq_tsum_chBlockWeight_mul _ _ (fun b ↦ (chPenalty_pos _ _ _ _).le)
    (chPenalty_le_one _ _ _)]
  have hw0 := chWhiteFactor_pos n ξ ε 0
  have hsum := chWhiteFactor_zero_mul_tsum_eq_chQFinite n ξ ε
  have hj : ∀ p : bkPoints, 1 ≤ bkJ p.1 := fun p ↦ mem_bkPoints.mp p.2
  generalize hJ : n / 2 = J at hsum hj
  cases J with
  | zero =>
    rw [chQFinite_zero] at hsum
    have h1 : ∑' β : Fin 0 → {b : List ℤ × ℤ // b.2 ∈ ({4, 5} : Set ℤ)},
        (∏ k, chBlockWeight (β k)) *
          chPenalty n ξ ε (chRaw 0 (List.ofFn fun k ↦ (β k).1)) = 1 :=
      (mul_eq_left₀ hw0.ne').mp hsum
    rw [h1, ← tsum_holdLaw_bkPoints]
    refine le_of_eq (tsum_congr fun p ↦ ?_)
    have := hj p
    rw [chQ_eq_one_of_lt_bkJ n ξ ε (by omega), mul_one]
  | succ K =>
    rw [chQFinite_succ, mul_right_inj' hw0.ne'] at hsum
    have hb := hasSum_chBlockWeight_mul_chQ_chBlockPoint n ξ ε
    rw [hsum, ← hb.tsum_eq]
    refine Summable.tsum_le_tsum (fun β ↦ ?_) ?_ hb.summable
    · have hβ := mem_bkPoints.mp (chBlockPoint_mem_bkPoints β.1)
      rw [zero_add, ← chQ_eq_chQFinite n ξ ε (chBlockPoint_mem_bkPoints _) (by omega),
        mul_right_comm]
      exact mul_le_of_le_one_right (mul_nonneg (chBlockWeight_nonneg _) (chQ_nonneg _ _ _ _))
        (chInternalWeight_le_one _ _ _ _ _)
    · refine hasSum_prod_chBlockWeight_single.summable.of_nonneg_of_le (fun β ↦ ?_) fun β ↦ ?_
      · exact mul_nonneg (mul_nonneg (chBlockWeight_nonneg _) (chInternalWeight_nonneg _ _ _ _ _))
          (chQFinite_nonneg _ _ _ _ _)
      · rw [mul_assoc]
        exact mul_le_of_le_one_right (chBlockWeight_nonneg _)
          ((mul_le_of_le_one_left (chQFinite_nonneg _ _ _ _ _)
            (chInternalWeight_le_one _ _ _ _ _)).trans (chQFinite_le_one _ _ _ _ _))


theorem weighted_one (n : ℕ) (ξ : ResidueGroup n) : ‖weighted γ n ξ‖ ≤ 1 := by
  refine le_trans ?_ (norm_tsum_chPairProduct_le_one γ hγ n ξ n 1 0)
  exact le_of_eq (by
    unfold weighted
    congr 1
    refine tsum_congr fun w => ?_
    rw [inv_pow, ← fxChar_neg_dyadicRed_off_mul_eq_chPairProduct n ξ le_rfl 0 w, zero_add]
    congr 4
    simp)

theorem weighted_decay (ι : FIndex) {n : ℕ} (hn : 1 ≤ n) {ξ : ResidueGroup n}
    (hξ : IsResidueUnit ξ) :
    ‖weighted γ n ξ‖ ≤ ((DF ι : ℝ) / n) ^ (Aexp ι : ℝ) := by
  set A : ℝ := (Aexp ι : ℝ) with hAdef
  have hA1 : 1 < A := by rw [hAdef]; exact_mod_cast one_lt_Aexp ι
  have hA52 : A ≤ 5 / 2 := by
    rw [hAdef]
    have : Aexp ι ≤ 5 / 2 := by cases ι <;> norm_num [Aexp]
    exact (Rat.cast_le.2 this).trans_eq (by norm_num)
  have hA0 : 0 ≤ A := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hDF : (DF ι : ℝ) = 2 * (Dstar ι : ℝ) + 6 := cast_DF ι
  rcases le_or_gt (n : ℝ) (DF ι : ℝ) with hsmall | hlarge
  · -- small `n`: the trivial bound
    refine (weighted_one γ hγ n ξ).trans (Real.one_le_rpow ?_ hA0)
    rwa [one_le_div hnR]
  · -- large `n`
    have hD43 : 2 ^ 43 ≤ Dstar ι := (two_pow_43_le_Dbad ι).trans (Dbad_le_Dstar ι)
    have hnD : 2 * Dstar ι + 6 < n := by
      have : ((2 * Dstar ι + 6 : ℕ) : ℝ) < n := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
        linarith
      exact Nat.cast_lt.1 this
    have hJ : Dstar ι + 3 ≤ n / 2 := by omega
    have hmono : ∀ m, Dstar ι ≤ m → m ≤ n / 2 →
        chQm n ξ (epsStar : ℝ) A m ≤ chQm n ξ (epsStar : ℝ) A (m - 1) :=
      fun _ hm _ ↦ chQm_le_chQm_pred_of_Dstar_le ι hξ hm
    have hQ : ∀ h : bkPoints, chQ n ξ (epsStar : ℝ) h ≤
        ((Dstar ι : ℝ) - 1) ^ A * (chDist n h : ℝ) ^ (-A) := fun h ↦
      chQ_le_threshold_rpow_mul n ξ (epsStar : ℝ) hA0 (two_le_Dstar ι) hmono h.2
    have hG := (hasSum_holdLaw_mul_chDist_rpow_neg n hA0).mul_left (((Dstar ι : ℝ) - 1) ^ A)
    have hterm : ∀ h : bkPoints, holdLaw h.1.1.toNat h.1.2 * chQ n ξ (epsStar : ℝ) h ≤
        ((Dstar ι : ℝ) - 1) ^ A * (holdLaw h.1.1.toNat h.1.2 * (chDist n h : ℝ) ^ (-A)) :=
      fun h ↦ by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hQ h) (holdLaw_nonneg _ _)
    have hsf : Summable fun h : bkPoints ↦ holdLaw h.1.1.toNat h.1.2 * chQ n ξ (epsStar : ℝ) h :=
      hG.summable.of_nonneg_of_le
        (fun h ↦ mul_nonneg (holdLaw_nonneg _ _) (chQ_nonneg _ _ _ _)) hterm
    have hJ24 : 2 ^ 24 ≤ n / 2 :=
      (Nat.pow_le_pow_right (by norm_num) (by norm_num) : 2 ^ 24 ≤ 2 ^ 43).trans
        (hD43.trans (by omega))
    have hmom := tsum_nu45_mul_max_rpow_neg_le_sub (A := A) hA1 hA52 (J := ((n / 2 : ℕ) : ℤ))
      (by exact_mod_cast hJ24)
    rw [Int.cast_natCast] at hmom
    set J : ℝ := ((n / 2 : ℕ) : ℝ) with hJdef
    have hJR : (Dstar ι : ℝ) + 3 ≤ J := by
      have := (Nat.cast_le (α := ℝ)).2 hJ
      rwa [Nat.cast_add, Nat.cast_ofNat] at this
    have hn2J : (n : ℝ) ≤ 2 * J + 1 := by
      rw [hJdef]; exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have hD1 : (1 : ℝ) ≤ Dstar ι := Nat.one_le_cast.2 (one_le_Dstar ι)
    have hJpos : 0 < J - 7 / 2 := by linarith
    have hfinal : ((Dstar ι : ℝ) - 1) / (J - 7 / 2) ≤ (DF ι : ℝ) / n := by
      rw [div_le_div_iff₀ hJpos hnR, hDF]
      have h1 := mul_le_mul_of_nonneg_left hn2J (by linarith : (0 : ℝ) ≤ (Dstar ι : ℝ) - 1)
      linarith
    calc ‖weighted γ n ξ‖
        ≤ ∑' h : bkPoints, holdLaw h.1.1.toNat h.1.2 * chQ n ξ (epsStar : ℝ) h :=
          norm_refLawDft_le_tsum_holdLaw_mul_chQ γ hγ n ξ le_rfl
      _ ≤ ((Dstar ι : ℝ) - 1) ^ A * ∑' r : ℕ, nu45 ((r : ℤ) + 1) *
            (((max ((n / 2 : ℕ) - ((r : ℤ) + 1)) 1 : ℤ) : ℝ) ^ (-A)) :=
          hasSum_le hterm hsf.hasSum hG
      _ ≤ ((Dstar ι : ℝ) - 1) ^ A * (J - 7 / 2) ^ (-A) :=
          mul_le_mul_of_nonneg_left hmom (Real.rpow_nonneg (by linarith) _)
      _ = (((Dstar ι : ℝ) - 1) / (J - 7 / 2)) ^ A := by
          rw [Real.rpow_neg hJpos.le, ← div_eq_mul_inv,
            Real.div_rpow (by linarith) hJpos.le]
      _ ≤ ((DF ι : ℝ) / n) ^ A :=
          Real.rpow_le_rpow (div_nonneg (by linarith) hJpos.le) hfinal hA0



#print axioms weighted_decay
end R80
