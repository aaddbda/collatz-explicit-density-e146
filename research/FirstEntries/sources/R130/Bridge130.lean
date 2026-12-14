module
public import Price130
/- Relative trace cost adapted from Rahil Banthia, Level/Count/Tree/Height,
   collatz-density-local 11411b5 (Apache-2.0). -/
@[expose] public section
namespace R130
open R119
open FourRoute R118 R118.Safe R118.First CollatzLocal.Five CollatzLocal.Narrow
open Finset CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1600000
variable {u B v x t r E j e d a N : ℕ} {F : Finset ℕ}

theorem relative_cost (hu : 0 < u) (h : Trace u t r E) :
    ((r+E : ℕ):ℝ) ≤ Real.logb 2 ((t:ℝ)/u)+3*r := by
  have hh : 2^E*u ≤ 2^(2*r)*t := by rw [pow_mul]; exact h.bounds.1
  have ht := h.pos
  have hl : (2:ℝ)^E ≤ 2^(2*r)*((t:ℝ)/u) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast hh
  have ha := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hl
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at ha
  push_cast at ha ⊢
  linarith only [ha]

private theorem budget (hr : r ≤ 699592) (hp : 0<u) (h : 2^427091*u ≤ t) :
    70500+0.416*(r:ℝ) ≤ 0.861*Real.logb 2 ((t:ℝ)/u) := by
  have h1 : (r:ℝ) ≤ 699592 := by exact_mod_cast hr
  have h2 : (427091:ℝ) ≤ Real.logb 2 ((t:ℝ)/u) := by exact_mod_cast logLower hp h
  linarith only [h1,h2]

private theorem prepare (ho : Odd u) (hb : u ≤ B) (q : Trace u t r E)
    (hr : r ≤ 699592) (hs : ¬TPeriodic t) (hg : Guard B t r)
    (h : 2^427091*B ≤ t) : Ready B u t := by
  have bp := ho.pos.trans_le hb
  have l : 1024*B ≤ t := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 10≤427091))).trans h
  have b := budget hr bp h
  have c := budget hr ho.pos ((Nat.mul_le_mul_left _ hb).trans h)
  refine ⟨⟨by clear * - l bp; omega,hs,ho.pos,by clear * - l hb; omega,
    _,_,q.oddPart_accel,q.ordinary,relative_cost ho.pos q,c⟩,bp,
    by clear * - l bp; omega,_,?_,hg,b⟩
  rw [q.oddPart_accel,oddPart_of_odd ho]

theorem batch (ho : Odd u) (hb : u ≤ B) (p : Trace u v d a) (hd : d ≤ 1)
    (gp : Guard B v d) (hs : ¬TPeriodic v) (hN : 2^764137*B ≤ N)
    (hF : ∀ y ∈ F, EarlyOffers y) (hj : j ≤ 690000)
    (hx : Trace v x j e) (gx : Guard B x j) (lo : 2^9591*B < x)
    (up : x ≤ 3^11991*(2^1578*B)) (hr : Routed F 2400 9591 436682 x) :
    ∃ U : Finset ℕ, N ≤ 2^266*(2^442064*B)*U.card ∧ U ⊆ starts B u N ∧
      ∀ z ∈ U, ∃ i : ℕ, tmap^[i] z = x := by
  obtain ⟨t,ht,hy,he,hw,cap⟩ := R130.receiver hx.pos up hr
  have q := hx.trans hw
  have sn : ¬TPeriodic t := by
    rintro ⟨i,hi,g⟩
    apply hs
    refine ⟨i,hi,?_⟩
    have eq := trace_leads q
    conv_lhs => rw [← eq]
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,g,eq]
  have gt := Safe.join q gp (Safe.join hw gx (small_guard hw lo).1)
  have tall : 2^427091*B ≤ t :=
    by
      rw [show (427091:ℕ) = 417500+9591 by decide, pow_add, mul_assoc]
      exact (Nat.mul_le_mul_left _ lo.le).trans (gain hw (by decide))
  have hm := prepare ho hb (p.trans q) (by clear * - hd hj; omega) sn gt tall
  have hn : 2^322073*t ≤ N := shift cap hN (by decide)
  have hn' : 3*t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide)
      (by decide : 2 ≤ 322073)))).trans hn
  obtain ⟨U,hc,hsub,hit⟩ := First.count (hF _ hy N t hm.large rfl (at_level123 ht hn)) hm hn'
  refine ⟨U,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)),hsub,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := hit z hz
  exact ⟨436682+i,by rw [Function.iterate_add_apply,hi,he]⟩

end R130
end
