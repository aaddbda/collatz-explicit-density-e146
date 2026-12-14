module
public import Level.Count.Tree.Range
@[expose] public section
/- Adapted from Rahil Banthia, collatz-density-local 11411b5,
   ClockCount, Count and Union. Changes: two target parameters and local names. -/
namespace R116
open Finset CollatzLocal.Five CollatzLocal.Narrow FourRoute CollatzPosDens.Level.FixedTime
open scoped Classical
set_option maxHeartbeats 1600000
variable {u N t : ℕ}

noncomputable def band (u N : ℕ) : Finset ℕ :=
  {n ∈ range N | N < 3 * n ∧ Odd n ∧
    ReachWithin collatz u n ⌊(10.42818 : ℝ) * Real.log n⌋₊ ∧
    ReachWithin collatzAccel (oddPart u) n ⌊(3.47606 : ℝ) * Real.log n⌋₊}

structure TimedAt (u t : ℕ) : Prop where
  large : 1024 ≤ t
  simple : ¬ TPeriodic t
  clocks : ∃ r k : ℕ, collatzAccel^[r] (oddPart t) = oddPart u ∧ collatz^[k] t = u ∧
    (k : ℝ) ≤ Real.logb 2 t + 3 * (r : ℝ) ∧
    70500 + 0.416 * (r : ℝ) ≤ 0.861 * Real.logb 2 t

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
  have ht' : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast ht0 : (1 : ℝ) ≤ t)
  obtain ⟨r,k,ha',ho,hk,hb'⟩ := h.clocks
  obtain ⟨acc,ord⟩ := clock_inequalities hn.pos ht0
    (clock_length hn.pos (by omega : 2 ≤ t) hoff hid) hk (timed_budget hp ht' hb' hex)
  refine mem_filter.mpr ⟨mem_range.mpr hi,lo,hn,⟨_,Nat.le_floor ord,?_⟩,
    ⟨_,Nat.le_floor acc,?_⟩⟩
  · rw [add_comm, Function.iterate_add_apply, collatz_iterate_of_bsrc ht0 hs, ho]
  · rw [add_comm, Function.iterate_add_apply, collatzAccel_iterate_aux v ht0 hl hs, ha']

private theorem visit_injective (ht : 0 < t) (hs : ¬ TPeriodic t)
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


#print axioms count116
end R116
end
