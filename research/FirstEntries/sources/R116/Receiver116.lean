module
public import Anchor116
@[expose] public section
namespace R116
open Finset CollatzLocal.Five CollatzLocal.Narrow FourRoute CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1200000
variable {u v t d a x N : ℕ} {F : Finset ℕ}

-- Logarithmic comparison adapted from Level/Count/Tree/Height, with a variable target.
private theorem logmin {k : ℕ} (ht : 2^k ≤ t) : (k:ℝ) ≤ Real.logb 2 t := by
  have ha := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < 2 ^ k)
    (show (2:ℝ)^k ≤ t by exact_mod_cast ht)
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num),mul_one] at ha
  exact ha

private theorem big {k E r : ℕ} (hv : 0 < v) (p : Trace v t r E)
    (h : k + 2*r ≤ E) : 2^k ≤ t :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ E-2*r)).trans
    ((Nat.le_mul_of_pos_right _ hv).trans (p.lower (by omega)))

theorem timed (hu : 0 < u) (p : Trace u v d a) (hd : d ≤ 1) (hs : ¬TPeriodic v)
    (q : Trace v t 5794075 3752337273) : TimedAt u t := by
  have high : 2^3000000 ≤ t := big p.pos q (by decide)
  have ht : 1024 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 10 ≤ 3000000)).trans high
  have sn : ¬ TPeriodic t := by
    rintro ⟨j,hj,h⟩
    apply hs
    refine ⟨j,hj,?_⟩
    have eq := trace_leads q
    conv_lhs => rw [← eq]
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h,eq]
  have w := p.trans q
  refine ⟨ht,sn,_,_,w.oddPart_accel,w.ordinary,trace_cost hu w,?_⟩
  have h1 : (d:ℝ) ≤ 1 := by exact_mod_cast hd
  have h2 : (3000000:ℝ) ≤ Real.logb 2 t := by exact_mod_cast logmin high
  push_cast
  linarith only [h1,h2]

private theorem shift {b c k : ℕ} (ht : t ≤ 2^b*u) (hn : 2^k*u ≤ N) (eq : k = c+b) :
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
  have hb := cap p ha q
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

#print axioms family
end R116
end
