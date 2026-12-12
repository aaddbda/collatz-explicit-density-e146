import LiftDensity
import UniformSections

/-! A first-moment transfer principle for sections of either depth. -/
namespace CollatzPosDens.TwoStep
open Finset
noncomputable section
set_option exponentiation.threshold 600

theorem two_hit_fraction {L W : Finset ℕ} (hw : W.Nonempty)
    (A : ℕ → ℕ → ℝ) {θ C μ : ℝ} (hθ : 0 ≤ θ) (hc : 0 ≤ C)
    (ha : ∀ l, ∀ y ∈ W, A l y ≤ C)
    (hs : (L.card : ℝ) * (W.card * μ) < ∑ l ∈ L, ∑ y ∈ W, A l y)
    {K : ℕ} (hk : 0 < K)
    (gap : (W.card : ℝ) * C ≤ K * (W.card * μ - (W.card * θ + C))) :
    ∃ G : Finset ℕ, G ⊆ L ∧ L.card < G.card*K ∧
      ∀ l ∈ G, ∃ y ∈ W, ∃ z ∈ W, y ≠ z ∧ θ < A l y ∧ θ < A l z := by
  classical
  let P (l : ℕ) := ∃ y ∈ W, ∃ z ∈ W, y ≠ z ∧ θ < A l y ∧ θ < A l z
  let G := L.filter P
  refine ⟨G,filter_subset _ _,?_,fun _ hl => (mem_filter.mp hl).2⟩
  have bound (l : ℕ) : ∑ y ∈ W, A l y ≤
      ((W.card:ℝ)*θ+C) + (if P l then (W.card:ℝ)*C else 0) := by
    split_ifs with hp
    · have h := sum_le_sum (s := W) (fun y hy => ha l y hy)
      rw [sum_const,nsmul_eq_mul] at h
      exact h.trans (le_add_of_nonneg_left (by positivity))
    rw [add_zero]
    obtain ⟨u,hu,hm⟩ := exists_max_image W (A l) hw
    have h : ∑ y ∈ W, A l y ≤ ∑ y ∈ W, (θ + if u = y then C else 0) := by
      apply sum_le_sum
      intro y hy
      split_ifs with he
      · exact (ha l y hy).trans (le_add_of_nonneg_left hθ)
      rw [add_zero]
      by_contra! ht
      exact hp ⟨u,hu,y,hy,he,ht.trans_le (hm y hy),ht⟩
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hu] using h
  have hh := hs.trans_le (sum_le_sum (fun l _ => bound l))
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  change _ < _ + (G.card : ℝ)*_ at hh
  by_contra! h
  have hh' : (G.card:ℝ)*K ≤ L.card := by exact_mod_cast h
  have hpos : 0 ≤ (W.card:ℝ)*μ-(W.card*θ+C) :=
    nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (W.card:ℝ)*C).trans gap)
      (by exact_mod_cast hk : (0:ℝ) < K)
  linarith only [hh, mul_le_mul_of_nonneg_right hh' hpos,
    mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) G.card)]

def densityFor (u : ℕ) : Prop := ∀ N : ℕ,
    ⌊(N : ℝ) / ((u : ℝ) ^ (25/11 : ℝ) * (doubleDen : ℝ))⌋₊ ≤
      #{n ∈ range N | Odd n ∧
        ReachWithin collatz u n ⌊(1046/100 : ℝ)*Real.log ((n:ℝ)/u)⌋₊ ∧
        ReachWithin collatzAccel (u / 2 ^ padicValNat 2 u) n
          ⌊(34881/10000 : ℝ)*Real.log ((n:ℝ)/u)⌋₊}

def liftResult (m d t K : ℕ) : Prop :=
    ∃ G : Finset ℕ, G ⊆ range (3^(conductor-m)) ∧
      3^(conductor-m) < G.card*K ∧ ∀ l ∈ G, densityFor (t+3^(m+d)*l)

theorem strong_hot (h : 8 ≤ conductor) :
    (3:ℝ)^(conductor-8)*(8731/10000) <
      ∑ y : ResidueGroup conductor with y.val ≡ 6275 [MOD 3^8], pullbackDensity y := by
  rw [sum_filter_pullbackDensity]
  have hp : (3:ℝ)^conductor = 3^(conductor-8)*3^8 := by
    rw [← pow_add,Nat.sub_add_cancel h]
  rw [hp,mul_assoc]
  exact mul_lt_mul_of_pos_left (lt_trans (by norm_num)
    (mul_lt_mul_of_pos_left (lt_sum_filter_selectedTuples _ selEnd_le_generationThreshold_range.1)
      (by norm_num : (0:ℝ) < 3^8))) (by positivity)


theorem section_transfer {m d t : ℕ} (hm : 8 ≤ m) (hq : m ≤ conductor)
    (f : ResidueGroup m → ℕ) (hf : ∀ r, (f r : ResidueGroup m) = r)
    (e : ℕ → ℕ) (R : ℕ → ℕ → Prop)
    (hr : ∀ r, ∀ l, R (t + 3 ^ (m + d) * l) (endpoint m (f r) (e (f r)) l))
    (hc : ∀ u y, R u y → pullbackDensity y ≤ (2 : ℝ) ^ 113)
    (hit : ∀ u y z, R u y → R u z → y ≠ z → cutoff < pullbackDensity y →
      cutoff < pullbackDensity z → densityFor u)
    (gap : (3 : ℝ) ^ (m - 8) * 2 ^ 113 ≤ 2 ^ 119 * ((3 : ℝ) ^ (m - 8) * (8731 / 10000) -
      ((3 : ℝ) ^ (m - 8) * cutoff + 2 ^ 113))) : liftResult m d t (2 ^ 119) := by
  let W := (cylinder m).image f
  let L := range (3^(conductor-m))
  let A (l y : ℕ) := pullbackDensity (endpoint m y (e y) l)
  obtain ⟨hw,hp⟩ := mass_section hq hm f hf pullbackDensity _ (strong_hot (hm.trans hq))
  have hW : W.card = 3^(m-8) := hw
  have hR (y : ℕ) (hy : y ∈ W) (l : ℕ) : R (t+3^(m+d)*l) (endpoint m y (e y) l) := by
    obtain ⟨r,-,rfl⟩ := mem_image.mp hy
    exact hr r l
  have hs : (L.card:ℝ)*(W.card*(8731/10000:ℝ)) < ∑ l ∈ L, ∑ y ∈ W, A l y := by
    rw [hW,Nat.cast_pow,Nat.cast_ofNat,sum_comm]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hp (by unfold L; rw [card_range]; positivity))
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    unfold L A
    rw [card_range,Nat.cast_pow,Nat.cast_ofNat,fibre_sum hq,mul_div_cancel₀ _ (by positivity)]
  have hg : (W.card:ℝ)*2^113 ≤ ((2^119:ℕ):ℝ)*(W.card*(8731/10000:ℝ)-
      (W.card*cutoff+2^113)) := by rw [hW]; simp only [Nat.cast_pow,Nat.cast_ofNat]; exact gap
  obtain ⟨G,hG,hn,hh⟩ := two_hit_fraction (card_pos.mp (by rw [hW]; positivity)) A
    (by rw [cutoff,tailMargin_cast,centralSumMargin_cast]; norm_num : 0 ≤ cutoff)
    (by positivity) (fun l y hy => hc _ _ (hR y hy l)) hs (by positivity) hg
  unfold L at hn
  rw [card_range] at hn
  refine ⟨G,hG,hn,?_⟩
  intro l hl
  obtain ⟨y,hy,z,hz,ne,ay,az⟩ := hh l hl
  refine hit _ _ _ (hR y hy l) (hR z hz l) ?_ ay az
  intro he
  obtain ⟨r,-,rfl⟩ := mem_image.mp hy
  obtain ⟨s,-,rfl⟩ := mem_image.mp hz
  have h := congrArg (fun w : ℕ => (w : ResidueGroup m)) he
  rw [endpoint_reduce,endpoint_reduce,hf,hf] at h
  exact ne (congrArg f h)

theorem transfer_two {t m : ℕ} (_ht : 0 < t) (hm : 220 ≤ m) (hq : m ≤ conductor)
    (f : ResidueGroup m → ℕ)
    (hf : ∀ r, (f r : ResidueGroup m) = r ∧ Nonempty (Path t (f r) (2 ^ 350))) :
    liftResult m 2 t (2^119) := by
  let e := fun y : ℕ => let p := (hf (y : ResidueGroup m)).2.some; p.a+p.b
  apply section_transfer (by omega) hq f (fun r => (hf r).1) e
    (fun u y => Nonempty (Path u y (2^350)))
  · intro r l
    unfold e
    rw [(hf r).1]
    exact ⟨(hf r).2.some.lift m l⟩
  · exact fun _ _ p => path_cap p.some
  · intro u y z py pz ne ay az N
    have hu : 0 < u := by
      have h := py.some.first
      by_contra! hu
      have hz := Nat.eq_zero_of_le_zero hu
      subst u
      rw [mul_zero] at h
      omega
    have h := endpoint_of_seed hu (exists_seed_of_two_hits hu py.some pz.some ne ay az) N
    rwa [targetExp_cast] at h
  · have h : (3:ℝ)^212 ≤ 3^(m-8) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [cutoff,tailMargin_cast,centralSumMargin_cast]
    linarith only [h]

theorem two_330 {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) : liftResult 328 2 t (2^119) := by
  obtain ⟨_,f,_,hf,_,_⟩ := uniform_sections (k:=109) (by decide) ht hu
  exact transfer_two ht (by decide) (le_trans (by decide) three_hundred_fifty_two_le_conductor)
    f (fun r => ⟨(hf r).1,⟨by
      let p := (hf r).2.choose
      exact ⟨p.x,p.a,p.b,p.first,p.second,p.first_pos,p.second_pos,p.floor,
        p.budget.trans (by unfold sectionBound; decide)⟩⟩⟩)

theorem two_329 {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) : liftResult 327 2 t (2^119) := by
  obtain ⟨_,f,_,hf,_,_⟩ := uniform_sections (k:=109) (by decide) ht hu
  let F (r : ResidueGroup 327) := f (r.val : ResidueGroup 328)
  apply transfer_two ht (by decide) level327_le F
  intro r
  obtain ⟨hr,p,-⟩ := hf (r.val : ResidueGroup 328)
  refine ⟨?_,⟨⟨p.x,p.a,p.b,p.first,p.second,p.first_pos,p.second_pos,p.floor,
    p.budget.trans (by unfold sectionBound; decide)⟩⟩⟩
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (he.of_dvd (pow_dvd_pow 3 (by decide : 327 ≤ 328)))).trans (ZMod.natCast_zmod_val r)

end
end CollatzPosDens.TwoStep
