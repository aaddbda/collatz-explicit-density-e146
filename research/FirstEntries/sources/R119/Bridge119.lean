module
public import Select119
/- Relative trace cost adapted from Rahil Banthia, Level/Count/Tree/Height,
   collatz-density-local 11411b5 (Apache-2.0). -/
@[expose] public section
namespace R119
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

private theorem budget (hr : r ≤ 699592) (hp : 0<u) (h : 2^427013*u ≤ t) :
    70500+0.416*(r:ℝ) ≤ 0.861*Real.logb 2 ((t:ℝ)/u) := by
  have h1 : (r:ℝ) ≤ 699592 := by exact_mod_cast hr
  have h2 : (427013:ℝ) ≤ Real.logb 2 ((t:ℝ)/u) := by exact_mod_cast logLower hp h
  linarith only [h1,h2]

private theorem prepare (ho : Odd u) (hb : u ≤ B) (q : Trace u t r E)
    (hr : r ≤ 699592) (hs : ¬TPeriodic t) (hg : Guard B t r)
    (h : 2^427013*B ≤ t) : Ready B u t := by
  have bp := ho.pos.trans_le hb
  have l : 1024*B ≤ t := (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 10≤427013))).trans h
  have b := budget hr bp h
  have c := budget hr ho.pos ((Nat.mul_le_mul_left _ hb).trans h)
  refine ⟨⟨by clear * - l bp; omega,hs,ho.pos,by clear * - l hb; omega,
    _,_,q.oddPart_accel,q.ordinary,relative_cost ho.pos q,c⟩,bp,
    by clear * - l bp; omega,_,?_,hg,b⟩
  rw [q.oddPart_accel,oddPart_of_odd ho]

theorem batch (ho : Odd u) (hb : u ≤ B) (p : Trace u v d a) (hd : d ≤ 1)
    (gp : Guard B v d) (hs : ¬TPeriodic v) (hN : 2^865952*B ≤ N)
    (hF : ∀ y ∈ F, Offers y) (hj : j ≤ 690000)
    (hx : Trace v x j e) (gx : Guard B x j) (lo : 2^9591*B < x)
    (up : x ≤ 3^11991*(2^16031*B)) (hr : Routed F 2400 9591 446195 x) :
    ∃ U : Finset ℕ, N ≤ 2^266*(2^466030*B)*U.card ∧ U ⊆ starts B u N ∧
      ∀ z ∈ U, ∃ i : ℕ, tmap^[i] z = x := by
  obtain ⟨t,ht,hy,he,hw,cap⟩ := receiver hx.pos up hr
  have q := hx.trans hw
  have sn : ¬TPeriodic t := by
    rintro ⟨i,hi,g⟩
    apply hs
    refine ⟨i,hi,?_⟩
    have eq := trace_leads q
    conv_lhs => rw [← eq]
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,g,eq]
  have gt := Safe.join q gp (Safe.join hw gx (small_guard hw lo).1)
  have bx := (Nat.le_mul_of_pos_left B (Nat.two_pow_pos 9591)).trans lo.le
  have tall : 2^427013*B ≤ t :=
    (Nat.mul_le_mul_left _ bx).trans (gain hw (by decide))
  have hm := prepare ho hb (p.trans q) (by clear * - hd hj; omega) sn gt tall
  have hn : 2^399922*t ≤ N := shift cap hN (by decide)
  have hn' : 3*t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide)
      (by decide : 2 ≤ 399922)))).trans hn
  obtain ⟨U,hc,hsub,hit⟩ := First.count (hF _ hy N t hm.large rfl (at_level ht hn)) hm hn'
  refine ⟨U,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)),hsub,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := hit z hz
  exact ⟨446195+i,by rw [Function.iterate_add_apply,hi,he]⟩

theorem conditional (tree : ∀ w : ℕ, w%3=2 → 6*(2^16024*B)<w →
    w ≤ 2^16031*B → ¬TPeriodic w → Population w)
    (ho : Odd u) (h3 : ¬3 ∣ u) (hb : u ≤ B) (hN : 2^865952*B ≤ N) :
    N ≤ 2^449261*B*(starts B u N).card := by
  classical
  have l := Nat.le_mul_of_pos_left B (Nat.two_pow_pos 16024)
  obtain ⟨z,d,a,p,hd,up,hs,nd,low,g⟩ := First.anchor ho.pos h3 (hb.trans l)
  have aux : ∃ v b, Trace u v d b ∧ Guard B v d ∧ ¬ TPeriodic v ∧ v%3=2 ∧
      6*(2^16024*B)<v ∧ v ≤ 2^16031*B := by
    have gp : Guard B z d := fun i hi => l.trans_lt (g i hi)
    have u2 : 2*z ≤ 2^16031*B := by
      rw [show 16031=7+16024 by decide,pow_add,mul_assoc]
      exact (Nat.mul_le_mul_left 2 up).trans (by rw [←mul_assoc]; exact le_rfl)
    have lo : 6*(2^16024*B)<z := (Nat.mul_le_mul_left 6 (Nat.le_succ _)).trans_lt low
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
  obtain ⟨F,A,j,e,offers,hj,card,good⟩ := R119.select (ho.pos.trans_le hb) lo hu
    (tree v hv lo hu s)
  have fam := fun x hx => batch ho hb p' hd gp s hN offers hj (good x hx).1
    (good x hx).2.1 (good x hx).2.2.1 (good x hx).2.2.2.1 (good x hx).2.2.2.2
  choose! C c using fam
  have sn : ∀ i : ℕ, 0 < i → tmap^[i] v ≠ v := fun i hi eq => s ⟨i,hi,eq⟩
  have sum := SynchronizedPaths.sum_bound tmap sn A (starts B u N) C e N
    (2^266*(2^466030*B)) (fun x hx => trace_leads (good x hx).1)
    (fun x hx => (c x hx).2.1) (fun x hx => (c x hx).2.2) (fun x hx => (c x hx).1)
  exact R118.cancel (b:=466030) (k:=266) (l:=17035) (by decide)
    ((Nat.mul_le_mul_right N card).trans sum)

#print axioms conditional
end R119
end
