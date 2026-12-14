module
public import Bridge130
/- Relative trace cost adapted from Rahil Banthia, Level/Count/Tree/Height,
   collatz-density-local 11411b5 (Apache-2.0). -/
@[expose] public section
namespace R130.Hit
open R119
open FourRoute R118 R118.Safe R118.First CollatzLocal.Five CollatzLocal.Narrow
open Finset CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1600000
variable {u B v x t r E j e d a N : ℕ} {F : Finset ℕ}

private theorem budget (hr : r ≤ 699592) (hp : 0<u) (h : 2^427091*u ≤ t) :
    70500+0.416*(r:ℝ) ≤ 0.861*Real.logb 2 ((t:ℝ)/u) := by
  have h1 : (r:ℝ) ≤ 699592 := by exact_mod_cast hr
  have h2 : (427091:ℝ) ≤ Real.logb 2 ((t:ℝ)/u) := by exact_mod_cast logLower hp h
  linarith only [h1,h2]

theorem batch (ho : 0 < u) (hb : u ≤ B) (p : Trace u v d a) (hd : d ≤ 1)
    (hs : ¬TPeriodic v) (hN : 2^764137*B ≤ N)
    (hF : ∀ y ∈ F, EarlyOffers y) (hj : j ≤ 690000)
    (hx : Trace v x j e) (lo : 2^9591*B < x)
    (up : x ≤ 3^11991*(2^1578*B)) (hr : Routed F 2400 9591 436682 x) :
    ∃ U : Finset ℕ, N ≤ 2^266*(2^442064*B)*U.card ∧ U ⊆ R118.band u N ∧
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
  have tall : 2^427091*B ≤ t :=
    by
      rw [show (427091:ℕ) = 417500+9591 by decide, pow_add, mul_assoc]
      exact (Nat.mul_le_mul_left _ lo.le).trans (gain hw (by decide))
  have high := (Nat.mul_le_mul_left (2^427091) hb).trans tall
  have w := p.trans q
  have limit : 1024*u ≤ t := (Nat.mul_le_mul_right u
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 10≤427091))).trans high
  have hm : TimedAt u t := ⟨by clear * - limit ho; omega,sn,ho,by clear * - limit; omega,
    _,_,w.oddPart_accel,w.ordinary,relative_cost ho w,
    budget (by clear * - hd hj; omega) ho high⟩
  have hn : 2^322073*t ≤ N := shift cap hN (by decide)
  have hn' : 3*t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide)
      (by decide : 2 ≤ 322073)))).trans hn
  obtain ⟨U,hc,hsub,hit⟩ := R118.count116 (hF _ hy N t hm.large rfl (at_level123 ht hn)) hm hn'
  refine ⟨U,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)),hsub,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := hit z hz
  exact ⟨436682+i,by rw [Function.iterate_add_apply,hi,he]⟩

theorem conditional (tree : ∀ w : ℕ, w%3=2 → 6*(2^1571*B)<w →
    w ≤ 2^1578*B → ¬TPeriodic w → R130.Rich w)
    (ho : 0 < u) (h3 : ¬3 ∣ u) (hb : u ≤ B) (hN : 2^764137*B ≤ N) :
    N ≤ 2^425280*B*(R118.band u N).card := by
  classical
  have l := Nat.le_mul_of_pos_left B (Nat.two_pow_pos 1571)
  obtain ⟨z,d,a,p,hd,up,hs,nd,low,g⟩ := First.anchor ho h3 (hb.trans l)
  have aux : ∃ v b, Trace u v d b ∧ Guard B v d ∧ ¬ TPeriodic v ∧ v%3=2 ∧
      6*(2^1571*B)<v ∧ v ≤ 2^1578*B := by
    have gp : Guard B z d := fun i hi => l.trans_lt (g i hi)
    have u2 : 2*z ≤ 2^1578*B := by
      rw [show 1578=7+1571 by decide,pow_add,mul_assoc]
      exact (Nat.mul_le_mul_left 2 up).trans (by rw [←mul_assoc]; exact le_rfl)
    have lo : 6*(2^1571*B)<z := (Nat.mul_le_mul_left 6 (Nat.le_succ _)).trans_lt low
    by_cases hz : z%3=2
    · exact ⟨z,a,p,gp,hs,hz,lo,(by omega : z ≤ 2*z).trans u2⟩
    have dbl : Trace z (2*z) 0 1 := (Trace.refl p.pos).doubles 1
    refine ⟨2*z,a+1,p.doubles 1,Safe.join dbl gp (fun _ h => by omega),?_,
      by clear * - nd hz; omega,lo.trans_le (by omega),u2⟩
    rintro ⟨i,hi,h⟩
    apply hs
    refine ⟨i,hi,?_⟩
    conv_lhs => rw [← tmap_two_mul z]
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',h,tmap_two_mul]
  obtain ⟨v,b,p',gp,s,hv,lo,hu⟩ := aux
  obtain ⟨F,A,j,e,offers,hj,card,good⟩ := R130.select (ho.trans_le hb) lo hu
    (tree v hv lo hu s)
  have fam := fun x hx => batch ho hb p' hd s hN offers hj (good x hx).1
    (good x hx).2.2.1 (good x hx).2.2.2.1 (good x hx).2.2.2.2
  choose! C c using fam
  have sn : ∀ i : ℕ, 0 < i → tmap^[i] v ≠ v := fun i hi eq => s ⟨i,hi,eq⟩
  have sum := SynchronizedPaths.sum_bound tmap sn A (R118.band u N) C e N
    (2^266*(2^442064*B)) (fun x hx => trace_leads (good x hx).1)
    (fun x hx => (c x hx).2.1) (fun x hx => (c x hx).2.2) (fun x hx => (c x hx).1)
  exact R118.cancel (b:=442064) (k:=266) (l:=17050) (by decide)
    ((Nat.mul_le_mul_right N card).trans sum)

end R130.Hit
namespace R130
open Finset CollatzPosDens.Level.FixedTime
open scoped Classical
theorem fixedTarget {u N : ℕ} (h3 : ¬3 ∣ u) (hN : 2^764137*u ≤ N) :
    N ≤ 2^425280*u*
      #{n ∈ range N | N < 3*n ∧ Odd n ∧
        ReachWithin collatz u n ⌊(10.42818 : ℝ)*Real.log ((n : ℝ)/u)⌋₊ ∧
        ReachWithin collatzAccel (oddPart u) n ⌊(3.47606 : ℝ)*Real.log ((n : ℝ)/u)⌋₊} := by
  have hu : 0 < u := Nat.pos_of_ne_zero (fun h => h3 (h ▸ dvd_zero 3))
  apply Hit.conditional _ hu h3 le_rfl hN
  intro v hv hl _ _
  exact R130.rich hv ((Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left (2^1571) (show 1 ≤ u from hu))).trans_lt hl)
#print axioms fixedTarget
end R130
end
