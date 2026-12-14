module
public import Result116
import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
/- Adapted from Rahil Banthia, collatz-density-local 11411b5,
   ClockCount, Count, Union and Descent/Base/Time (ratio lemmas). Changes: two target parameters and local names. -/
namespace R118
open Finset CollatzLocal.Five CollatzLocal.Narrow FourRoute CollatzPosDens.Level.FixedTime
open scoped Classical
set_option maxHeartbeats 1600000
variable {u N t : ℕ}

private theorem ratio_margin {x : ℝ} (hx : 0 ≤ Real.logb 2 x) :
    (1 + 0.000000142) * Real.logb 2 x ≤ clockGamma * (3.47606 * Real.log x) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : (1 + 0.000000142 : ℝ) ≤ 3.47606 * (clockGamma * Real.log 2) := by
    rw [clockGamma_log]
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [Real.logb, le_div_iff₀ hp, zero_mul] at hx
  rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hnum hx]

/-- A single reference height gives a bound for each clock. The second
bound reserves the entire ordinary cost allowed for the seed. -/
theorem ratio_clocks {L D r : ℕ} {P τ x : ℝ} (hP : 0 ≤ P) (hτ : 0 ≤ τ)
    (hsum : P + τ = Real.logb 2 x)
    (hlen : (L : ℝ) ≤ P + L3 * D + 1)
    (hbudget : ClockBudget P τ r ((D : ℝ) - L / 2)) :
    ((D + r : ℕ) : ℝ) ≤ 3.47606 * Real.log x ∧
    ((L + D : ℕ) : ℝ) + (τ + 3 * (r : ℝ)) ≤ 10.42818 * Real.log x := by
  set Δ := max ((D : ℝ) - L / 2) 0 with hΔ
  have hd : (D : ℝ) - L / 2 ≤ Δ := le_max_left _ _
  have hd0 : 0 ≤ Δ := le_max_right _ _
  let C := (P + 2 * Δ + 1) / clockGamma
  have he : clockGamma * C = P + 2 * Δ + 1 := mul_div_cancel₀ _ clockGamma_pos.ne'
  have hc : (D : ℝ) ≤ C := by
    apply (mul_le_mul_iff_of_pos_left clockGamma_pos).mp
    rw [he, clockGamma]
    linarith only [hlen, hd]
  have hl : (L : ℝ) + D ≤ 3 * C := by
    have h3 : 0 ≤ L3 := Real.logb_nonneg (by norm_num) (by norm_num)
    have he' := he
    rw [clockGamma] at he'
    linarith only [hlen, hc, hd0, he', mul_le_mul_of_nonneg_left hc h3]
  have hcap : C + r + τ / 3 ≤ 3.47606 * Real.log x := by
    apply (mul_le_mul_iff_of_pos_left clockGamma_pos).mp
    have hmargin := ratio_margin ((add_nonneg hP hτ).trans_eq hsum)
    rw [← hsum] at hmargin
    unfold ClockBudget at hbudget
    rw [← hΔ] at hbudget
    linarith only [he, hbudget, hmargin, hτ]
  push_cast
  exact ⟨by linarith only [hc, hcap, hτ], by linarith only [hl, hcap]⟩

noncomputable def band (u N : ℕ) : Finset ℕ :=
  {n ∈ range N | N < 3 * n ∧ Odd n ∧
    ReachWithin collatz u n ⌊(10.42818 : ℝ) * Real.log ((n : ℝ)/u)⌋₊ ∧
    ReachWithin collatzAccel (oddPart u) n ⌊(3.47606 : ℝ) * Real.log ((n : ℝ)/u)⌋₊}

structure TimedAt (u t : ℕ) : Prop where
  large : 1024 ≤ t
  simple : ¬ TPeriodic t
  base : 0 < u
  above : u ≤ t
  clocks : ∃ r k : ℕ, collatzAccel^[r] (oddPart t) = oddPart u ∧ collatz^[k] t = u ∧
    (k : ℝ) ≤ Real.logb 2 ((t : ℝ)/u) + 3 * (r : ℝ) ∧
    70500 + 0.416 * (r : ℝ) ≤ 0.861 * Real.logb 2 ((t : ℝ)/u)

theorem visit_mem116 {v : BWord} (h : TimedAt u t) (hN : 3 * t ≤ N)
    (hv : BValid (t : ℚ) v) (hl : v.getLast? = some true)
    (hoff : (boff v : ℝ) ≤ 1)
    (hmin : (t : ℝ) < (bwt v : ℝ) * N) (hmax : (bwt v : ℝ) * N ≤ 2.5 * t)
    (hex : 2 * (ones v : ℝ) - v.length ≤ 70499) :
    clockSrc t v ∈ band u N := by
  have ht := h.large
  have ht0 : 0 < t := by omega
  have hs := clockSrc_eq ht0 hv
  have hn := odd_of_bsrc ht0 hl hs
  have ha := affine_identity v (t : ℚ)
  rw [hs] at ha
  have he := congrArg (fun a : ℚ => (a : ℝ)) ha
  push_cast at he
  have hw : 0 < (bwt v : ℝ) := by exact_mod_cast bwt_pos v
  have hb : 0 ≤ (boff v : ℝ) := by exact_mod_cast boff_nonneg v
  have htR : (1024 : ℝ) ≤ t := by exact_mod_cast ht
  have lo : N < 3 * clockSrc t v := by
    have : (N : ℝ) < 3 * clockSrc t v := by
      apply (mul_lt_mul_iff_of_pos_left hw).mp
      linarith only [he,hmax,hoff,htR]
    exact_mod_cast this
  have hi : clockSrc t v < N := by
    have : (clockSrc t v : ℝ) < N := by
      apply (mul_lt_mul_iff_of_pos_left hw).mp
      linarith only [he,hmin,hb]
    exact_mod_cast this
  have hid : (clockSrc t v : ℝ) * 3 ^ ones v =
      ((t : ℝ) - (boff v : ℝ)) * 2 ^ v.length := by
    rw [bwt] at he
    push_cast at he
    field_simp at he
    linarith only [he]
  have hp : 0 ≤ Real.logb 2 ((clockSrc t v : ℝ) / t) :=
    Real.logb_nonneg (by norm_num)
      ((one_le_div (by exact_mod_cast ht0 : (0 : ℝ) < t)).2 (by exact_mod_cast
        (by omega : t ≤ clockSrc t v)))
  have hu0 : (0:ℝ) < u := by exact_mod_cast h.base
  have ht' : 0 ≤ Real.logb 2 ((t:ℝ)/u) := Real.logb_nonneg (by norm_num)
    ((one_le_div hu0).2 (by exact_mod_cast h.above))
  obtain ⟨r,k,ha',ho,hk,hb'⟩ := h.clocks
  have hsum : Real.logb 2 ((clockSrc t v : ℝ)/t) + Real.logb 2 ((t:ℝ)/u) =
      Real.logb 2 ((clockSrc t v : ℝ)/u) := by
    have hn0 : (0:ℝ) < clockSrc t v := by exact_mod_cast hn.pos
    have htR0 : (0:ℝ) < t := by exact_mod_cast ht0
    rw [Real.logb_div hn0.ne' htR0.ne', Real.logb_div htR0.ne' hu0.ne',
      Real.logb_div hn0.ne' hu0.ne']
    ring
  obtain ⟨acc,hord⟩ := ratio_clocks hp ht' hsum
    (clock_length hn.pos (by omega : 2 ≤ t) hoff hid) (timed_budget hp ht' hb' hex)
  have ord : ((v.length + ones v + k : ℕ) : ℝ) ≤ 10.42818 * Real.log ((clockSrc t v : ℝ)/u) := by
    rw [Nat.cast_add]
    exact (add_le_add le_rfl hk).trans hord
  refine mem_filter.mpr ⟨mem_range.mpr hi,lo,hn,⟨_,Nat.le_floor ord,?_⟩,
    ⟨_,Nat.le_floor acc,?_⟩⟩
  · rw [add_comm, Function.iterate_add_apply, collatz_iterate_of_bsrc ht0 hs, ho]
  · rw [add_comm, Function.iterate_add_apply, collatzAccel_iterate_aux v ht0 hl hs, ha']

theorem visit_injective (ht : 0 < t) (hs : ¬ TPeriodic t)
    {V : Finset BWord} (hV : ∀ v ∈ V, BValid (t : ℚ) v) :
    Set.InjOn (clockSrc t) (V : Set BWord) := by
  intro u hu v hv he
  have h₁ := clockSrc_eq ht (hV u hu)
  have h₂ := clockSrc_eq ht (hV v hv)
  rw [he] at h₁
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact (hs (tPeriodic_of_bsrc_eq ht h h₁ h₂)).elim
  · exact eq_of_bsrc_eq ht h h₁ h₂
  · exact (hs (tPeriodic_of_bsrc_eq ht h h₂ h₁)).elim

theorem count116 (h : VisitPack N t) (ht : TimedAt u t) (hN : 3 * t ≤ N) :
    ∃ U : Finset ℕ, N ≤ 2 ^ 266 * t * U.card ∧ U ⊆ band u N ∧
      ∀ n ∈ U, ∃ j : ℕ, tmap^[j] n = t := by
  obtain ⟨V,hm,hV⟩ := h
  have ht0 : 0 < t := lt_of_lt_of_le (by decide) ht.large
  refine ⟨V.image (clockSrc t), ?_, ?_, ?_⟩
  · rw [card_image_of_injOn (visit_injective ht0 ht.simple fun v hv => (hV v hv).1)]
    have hb : (3 / 2 ^ (266 : ℕ) : ℝ) * N ≤ (V.card : ℝ) * (2.5 * t) := by
      refine (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg N)).trans ?_
      rw [sum_mul]
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := V) (fun v hv => (hV v hv).2.2.2.2.1)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hb
    have h1 : (N : ℝ) ≤ 2 ^ (266 : ℕ) * t * (V.card : ℝ) := by
      linarith only [hb, Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast h1
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨valid,last,off,mn,mx,ex⟩ := hV v hv
    exact visit_mem116 ht hN valid last off mn mx ex
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact ⟨v.length,tmap_iterate_of_bsrc ht0 (clockSrc_eq ht0 (hV v hv).1)⟩


variable {v d a x : ℕ} {F : Finset ℕ}
theorem logLower {k : ℕ} (hu : 0 < u) (ht : 2^k*u ≤ t) :
    (k:ℝ) ≤ Real.logb 2 ((t:ℝ)/u) := by
  have ha := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 2 ^ k)
    ((le_div_iff₀ (by positivity : (0:ℝ)<u)).2 (by exact_mod_cast ht) :
      (2:ℝ)^k ≤ (t:ℝ)/u)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),mul_one] at ha
  exact ha

theorem gain {r E l : ℕ} (p:Trace u t r E) (h:l+2*r≤E) : 2^l*u ≤ t :=
  (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : l ≤ E-2*r))).trans (p.lower (by omega))

private theorem cost {r E : ℕ} (hu:0<u) (w:Trace u t r E) (h:2*r≤E) :
    ((r+E:ℕ):ℝ) ≤ Real.logb 2 ((t:ℝ)/u)+3*(r:ℝ) := by
  have hl := logLower hu (w.lower h)
  rw [Nat.cast_sub h] at hl
  push_cast at hl ⊢
  linarith
theorem timed (hu : 0 < u) (p : Trace u v d a) (hd : d ≤ 1) (hs : ¬TPeriodic v)
    (q : Trace v t 5794075 3752337273) : TimedAt u t := by
  have w := p.trans q
  have high : 2^3000000*u ≤ t := gain w (by omega)
  have hc : 2*(d+5794075) ≤ a+3752337273 := by omega
  have above := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^3000000)).trans high
  have ht : 1024 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 10 ≤ 3000000)).trans ((Nat.le_mul_of_pos_right _ hu).trans high)
  have sn : ¬ TPeriodic t := by
    rintro ⟨j,hj,h⟩
    apply hs
    refine ⟨j,hj,?_⟩
    have eq := trace_leads q
    conv_lhs => rw [← eq]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h,eq]
  refine ⟨ht,sn,hu,above,_,_,w.oddPart_accel,w.ordinary,cost hu w hc,?_⟩
  have h1 : (d:ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : (3000000:ℝ) ≤ Real.logb 2 ((t:ℝ)/u) := by exact_mod_cast logLower hu high
  push_cast
  linarith only [h1,h2]

theorem shift {b c k : ℕ} (ht : t ≤ 2^b*u) (hn : 2^k*u ≤ N) (eq : k = c+b) :
    2^c*t ≤ N := by
  rw [eq,pow_add,mul_assoc] at hn
  exact (Nat.mul_le_mul_left _ ht).trans hn

theorem family (hu : 0 < u) (p : Trace u v d a) (hd : d ≤ 1) (ha : a ≤ 6)
    (hs : ¬TPeriodic v) (hN : 2^3743553810*u ≤ N)
    (hF : ∀ y ∈ F, Offers y) (hx : Trace v x 5791673 3752023969)
    (hr : Routed F 2400 2402 313304 x) :
    ∃ U : Finset ℕ, N ≤ 2^266*(2^3743153888*u)*U.card ∧ U ⊆ band u N ∧
      ∀ z ∈ U, ∃ i : ℕ, tmap^[i] z = x := by
  obtain ⟨t,ht,hy,he,hw,_⟩ := hr.receiver hx.pos
  have q : Trace v t 5794075 3752337273 := hx.trans hw
  have hb := R116.cap p ha q
  have hm := timed hu p hd hs q
  have hn : 2^399922*t ≤ N := shift hb hN (by decide)
  have hn' : 3*t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide)
      (by decide : 2 ≤ 399922)))).trans hn
  obtain ⟨U,hc,hsub,hit⟩ := count116 (hF _ hy N t hm.large rfl (at_level ht hn)) hm hn'
  refine ⟨U,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)),hsub,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := hit z hz
  exact ⟨313304+j,by rw [Function.iterate_add_apply,hj,he]⟩

theorem cancel {b k r l z : ℕ} (hc : k+b=l+r)
    (h : 2^l*N ≤ 2^k*(2^b*u)*z) : N ≤ 2^r*u*z := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^l)
  rw [←mul_assoc,←pow_add,hc,pow_add,mul_assoc,mul_assoc] at h
  rwa [mul_assoc _ u z]

theorem fromProfile (loss : bad F 2400 2402 313304 1 * 2^398 ≤ 3^4801)
    (offers : ∀ y ∈ F, Offers y) (h3 : ¬3 ∣ u) (hN : 2^3743553810*u ≤ N) :
    N ≤ 2^3742996211*u*(band u N).card := by
  classical
  have hu : 0 < u := Nat.pos_of_ne_zero (fun e => h3 (e ▸ dvd_zero _))
  obtain ⟨v,d,a,p,hd,ha,hs,hv⟩ := R116.anchor hu h3
  obtain ⟨A,hA,good⟩ := R116.entries rfl p.pos hv loss
  have fam := fun x hx => family hu p hd ha hs hN offers (good x hx).1 (good x hx).2
  choose! B c using fam
  have sn : ∀ i : ℕ, 0 < i → tmap^[i] v ≠ v := fun i hi e => hs ⟨i,hi,e⟩
  have sum := SynchronizedPaths.sum_bound tmap sn A (band u N) B 3752023969 N
    (2^266*(2^3743153888*u)) (fun x hx => trace_leads (good x hx).1)
    (fun x hx => (c x hx).2.1) (fun x hx => (c x hx).2.2) (fun x hx => (c x hx).1)
  exact cancel (b := 3743153888) (k := 266) (l := 157943) (by decide)
    ((Nat.mul_le_mul_right N hA).trans sum)

/-- Uniform in the target coprime to three. Both deadlines hold for the same starts. -/
theorem fixedTarget {u N : ℕ} (h3 : ¬3 ∣ u) (hN : 2^3743553810*u ≤ N) :
    N ≤ 2^3742996211*u*
      #{n ∈ range N | N < 3*n ∧ Odd n ∧
        ReachWithin collatz u n ⌊(10.42818 : ℝ)*Real.log ((n : ℝ)/u)⌋₊ ∧
        ReachWithin collatzAccel (oddPart u) n ⌊(3.47606 : ℝ)*Real.log ((n : ℝ)/u)⌋₊} := by
  obtain ⟨F,loss,offers⟩ := CollatzLocal.Narrow.receivers116
  exact fromProfile loss offers h3 hN

#print axioms fixedTarget
end R118
end
