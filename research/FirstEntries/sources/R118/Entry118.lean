module
public import Anchor118
/- Adapted from Rahil Banthia, collatz-density-local 11411b5, Apache-2.0,
   PassagePath, Entry, Count and Union. General receiver and threshold. -/
@[expose] public section
namespace R118.First
open Finset CollatzLocal.Five CollatzLocal.Narrow FourRoute CollatzPosDens.Level.FixedTime
open scoped Classical
open R118.Safe
set_option maxHeartbeats 1800000
variable {u N t B v d a x : ℕ} {F : Finset ℕ}
private theorem weight_le_offset (v : BWord) : bwt v ≤ 1 + boff v := by
  induction v with
  | nil => simp [boff]
  | cons a v ih =>
    rw [bwt_cons, boff]
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith only [ih]

/-- Cut just after the next odd source when reading the path forward. -/
private theorem split_at_one {w : BWord} {i : ℕ} (hi : i < ones w) :
    ∃ v z : BWord, w = v ++ z ∧ v.getLast? = some true ∧ ones z = i := by
  induction w with
  | nil => simp at hi
  | cons a w ih =>
    by_cases h : i < ones w
    · obtain ⟨v, z, rfl, hv, hz⟩ := ih h
      refine ⟨a :: v, z, rfl, ?_, hz⟩
      cases v with
      | nil => simp at hv
      | cons => rwa [List.getLast?_cons_cons]
    cases a with
    | false =>
      rw [show ones (false :: w) = ones w by simp [ones]] at hi
      exact (h hi).elim
    | true =>
      rw [show ones (true :: w) = ones w + 1 by simp [ones]] at hi
      exact ⟨[true], w, rfl, rfl, by omega⟩

private theorem prefix_high {t b : ℕ} {v z : BWord} (ht : 2 * b + 1 < t)
    (hs : bsrc v t = (clockSrc t v : ℚ)) (ho : boff (v ++ z) ≤ 1) :
    b < clockSrc t v := by
  rw [boff_append] at ho
  have hv : boff v ≤ 1 :=
    (le_add_of_nonneg_right (mul_nonneg (bwt_pos v).le (boff_nonneg z))).trans ho
  have hw : bwt v ≤ 2 := by linarith only [hv, weight_le_offset v]
  have ha := affine_identity v (t : ℚ)
  rw [hs] at ha
  have ht' : 2 * (b : ℚ) + 1 < t := by exact_mod_cast ht
  have h : (b : ℚ) < clockSrc t v := by
    apply (mul_lt_mul_iff_of_pos_left (bwt_pos v)).mp
    linarith only [ht', ha, hv, mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg b)]
  exact_mod_cast h

private theorem iterate_high {t b : ℕ} {w : BWord} (ht : 2 * b + 1 < t)
    (hl : w.getLast? = some true) (hv : BValid (t : ℚ) w) (ho : boff w ≤ 1)
    {i : ℕ} (hi : i < ones w) : b < collatzAccel^[i] (clockSrc t w) := by
  obtain ⟨v, z, rfl, hvlast, rfl⟩ := split_at_one hi
  have ht0 : 0 < t := by omega
  have hvalid : BValid (t : ℚ) v := by
    have hv' : BValid ((t : ℤ) : ℚ) (v ++ z) := by simpa using hv
    simpa using (bvalid_append_iff.mp hv').1
  have hs := clockSrc_eq ht0 hvalid
  have hhigh := prefix_high ht hs ho
  by_cases hz : z = []
  · subst z
    simpa using hhigh
  rw [List.getLast?_append_of_ne_nil v hz] at hl
  have hsrc : bsrc z (clockSrc t v) = (clockSrc t (v ++ z) : ℚ) := by
    rw [← hs, ← bsrc_append, clockSrc_eq ht0 hv]
  rw [collatzAccel_iterate_of_bsrc (odd_of_bsrc ht0 hvlast hs) hl hsrc]
  exact hhigh

def Enters (B b n : ℕ) : Prop :=
  (∃ i : ℕ, collatzAccel^[i] n = b ∧ (∀ j < i, B < collatzAccel^[j] n) ∧
     (i : ℝ) ≤ 3.47606 * Real.log ((n : ℝ) / B)) ∧
  ReachWithin collatz b n ⌊(10.42818 : ℝ) * Real.log ((n : ℝ) / b)⌋₊


noncomputable def starts (B u N : ℕ) : Finset ℕ :=
  {n ∈ range N | N < 3*n ∧ Odd n ∧ Enters B u n}
structure Ready (B u t : ℕ)  : Prop extends TimedAt u t where
  posB : 0 < B
  high : 2*B+1 < t
  safe : ∃ r : ℕ, collatzAccel^[r] (oddPart t) = u ∧ Guard B t r ∧
    70500 + 0.416 * (r : ℝ) ≤ 0.861 * Real.logb 2 ((t : ℝ)/B)
theorem visit {v : BWord} (h : Ready B u t) (hN : 3 * t ≤ N)
    (hv : BValid (t : ℚ) v) (hl : v.getLast? = some true)
    (hoff : (boff v : ℝ) ≤ 1)
    (hmin : (t : ℝ) < (bwt v : ℝ) * N) (hmax : (bwt v : ℝ) * N ≤ 2.5 * t)
    (hex : 2 * (ones v : ℝ) - v.length ≤ 70499) :
    clockSrc t v ∈ starts B u N := by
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
  have high := h.high
  have ab : B ≤ t := by omega
  have hu0 : (0:ℝ) < B := by exact_mod_cast h.posB
  have ht' : 0 ≤ Real.logb 2 ((t:ℝ)/B) := Real.logb_nonneg (by norm_num)
    ((one_le_div hu0).2 (by exact_mod_cast ab))
  obtain ⟨r,ha',hg,hb'⟩ := h.safe
  have hsum : Real.logb 2 ((clockSrc t v : ℝ)/t) + Real.logb 2 ((t:ℝ)/B) =
      Real.logb 2 ((clockSrc t v : ℝ)/B) := by
    have hn0 : (0:ℝ) < clockSrc t v := by exact_mod_cast hn.pos
    have htR0 : (0:ℝ) < t := by exact_mod_cast ht0
    rw [Real.logb_div hn0.ne' htR0.ne', Real.logb_div htR0.ne' hu0.ne',
      Real.logb_div hn0.ne' hu0.ne']
    ring
  obtain ⟨acc,hord⟩ := ratio_clocks hp ht' hsum
    (clock_length hn.pos (by omega : 2 ≤ t) hoff hid) (timed_budget hp ht' hb' hex)
  have old := visit_mem116 h.toTimedAt hN hv hl hoff hmin hmax hex
  have ordinary := (mem_filter.mp old).2.2.2.1
  refine mem_filter.mpr ⟨mem_range.mpr hi,lo,hn,⟨_,?_,?_,acc⟩,ordinary⟩
  · rw [add_comm, Function.iterate_add_apply, collatzAccel_iterate_aux v ht0 hl hs, ha']
  intro i hi'
  by_cases le : i < ones v
  · exact iterate_high high hl hv (by exact_mod_cast hoff) le
  rw [← Nat.sub_add_cancel (le_of_not_gt le), Function.iterate_add_apply,
    collatzAccel_iterate_aux v ht0 hl hs]
  exact hg _ (by omega)

theorem count (h : VisitPack N t) (ht : Ready B u t) (hN : 3 * t ≤ N) :
    ∃ U : Finset ℕ, N ≤ 2 ^ 266 * t * U.card ∧ U ⊆ starts B u N ∧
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
    exact visit ht hN valid last off mn mx ex
  · intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact ⟨v.length,tmap_iterate_of_bsrc ht0 (clockSrc_eq ht0 (hV v hv).1)⟩


theorem entries {q : ℕ} (hq : q = 99652) (hv : 0 < v) (h3 : ¬3 ∣ v)
    (high : 6*(B+1)<v) (loss : bad F 2400 2402 313304 1 * 2^398 ≤ 3^4801) :
    ∃ A : Finset ℕ, 2^157943 ≤ A.card ∧ ∀ x ∈ A,
      Trace v x 5791673 3752023969 ∧ Guard B x 5791673 ∧ Routed F 2400 2402 313304 x := by
  classical
  obtain ⟨S,hb,good⟩ := R116.labels hq loss
  let R := fun a : ZMod (3^q) => ∃ x : ℕ, Trace v x 5791673 3752023969 ∧ Guard B x 5791673 ∧ (x : ZMod (3^q)) = a
  have hit (U : Finset (ZMod (3^q))) (hU : 2*Route.P q ≤ 2^30*U.card) : ∃ a ∈ U, R a := by
    obtain ⟨x,hx,g,_,h⟩ := Safe.route hq U hU hv h3 high
    exact ⟨_,h,x,hx,g,rfl⟩
  have count := SynchronizedPaths.many S R _ _ _ hit hb
  have obtainX : ∀ a ∈ S.filter R, R a := fun _ ha => (mem_filter.mp ha).2
  unfold R at obtainX
  choose! f hf using obtainX
  refine ⟨(S.filter R).image f,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact count.le
    intro a ha b hb' e
    exact (hf a ha).2.2.symm.trans ((congrArg (fun x : ℕ => (x : ZMod (3^q))) e).trans (hf b hb').2.2)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨(hf a ha).1, (hf a ha).2.1, good _ (by rw [(hf a ha).2.2]; exact (mem_filter.mp ha).1)⟩

private theorem align (i j k l u : ℕ) (h : i+j=k+l) :
    2^i*(2^j*u) = 2^k*(2^l*u) := by rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,h]

theorem cap (ha : v ≤ 64*u)
    (q : Trace v t 5794075 3752337273) : t ≤ 2^3743153888*u := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^9183391)
  calc
    _ ≤ 3^5794075*t := Nat.mul_le_mul_right _ R116.denom
    _ ≤ 2^3752337273*v := R116.sharp q
    _ ≤ 2^3752337273*(2^6*u) := Nat.mul_le_mul_left _ ha
    _ = _ := align _ _ _ _ _ (by decide)

theorem family (hu : Odd u) (hB : u ≤ B) (p : Trace u v d a) (hd : d ≤ 1) (ha : v ≤ 64*B) (hl : 6*(B+1)<v) (gp : Guard B v d)
    (hs : ¬TPeriodic v) (hN : 2^3743553810*B ≤ N)
    (hF : ∀ y ∈ F, Offers y) (hx : Trace v x 5791673 3752023969)
    (gx : Guard B x 5791673) (hr : Routed F 2400 2402 313304 x) :
    ∃ U : Finset ℕ, N ≤ 2^266*(2^3743153888*B)*U.card ∧ U ⊆ starts B u N ∧
      ∀ z ∈ U, ∃ i : ℕ, tmap^[i] z = x := by
  obtain ⟨t,ht,hy,he,hw,_⟩ := hr.receiver hx.pos
  have q : Trace v t 5794075 3752337273 := hx.trans hw
  have hb := cap ha q
  have pos := hu.pos
  have hm : Ready B u t := by
    have bx : 2^2402*B < x := lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (by clear * - hl; omega : B<v) (Nat.two_pow_pos _))
      (gain hx (by decide))
    have gt := Safe.join q gp (Safe.join hw gx (small_guard hw bx).1)
    have tall : 2^3000000*B ≤ t := (Nat.mul_le_mul_left _ (by clear * - hl; omega : B ≤ v)).trans
      (gain q (by decide))
    have bp := pos.trans_le hB
    have low : 2^2*B ≤ t := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0<2) (by decide : 2 ≤ 3000000))).trans tall
    refine ⟨timed pos p hd hs q,bp,by clear * - low bp; norm_num at low; omega,_,?_,gt,?_⟩
    · rw [(p.trans q).oddPart_accel,oddPart_of_odd hu]
    have h1 : (d:ℝ) ≤ 1 := by exact_mod_cast hd
    have h2 : (3000000:ℝ) ≤ Real.logb 2 ((t:ℝ)/B) := by exact_mod_cast logLower bp tall
    push_cast
    linarith only [h1,h2]
  have hn : 2^399922*t ≤ N := shift hb hN (by decide)
  have hn' : 3*t ≤ N := (Nat.mul_le_mul_right t
    ((by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide)
      (by decide : 2 ≤ 399922)))).trans hn
  obtain ⟨U,hc,hsub,hit⟩ := count (hF _ hy N t hm.large rfl (at_level ht hn)) hm hn'
  refine ⟨U,hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)),hsub,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := hit z hz
  exact ⟨313304+j,by rw [Function.iterate_add_apply,hj,he]⟩

theorem fromProfile (loss : bad F 2400 2402 313304 1 * 2^398 ≤ 3^4801)
    (offers : ∀ y ∈ F, Offers y) (ho : Odd u) (hB : u ≤ B) (h3 : ¬3 ∣ u) (hN : 2^3743553810*B ≤ N) :
    N ≤ 2^3742996211*B*(starts B u N).card := by
  classical
  have hu : 0 < u := Nat.pos_of_ne_zero (fun e => h3 (e ▸ dvd_zero _))
  obtain ⟨v,d,a,p,hd,ha,hs,hv,hl,gp⟩ := anchor hu h3 hB
  obtain ⟨A,hA,good⟩ := entries rfl p.pos hv hl loss
  have fam := fun x hx => family ho hB p hd ha hl gp hs hN offers (good x hx).1 (good x hx).2.1 (good x hx).2.2
  choose! C c using fam
  have sn : ∀ i : ℕ, 0 < i → tmap^[i] v ≠ v := fun i hi e => hs ⟨i,hi,e⟩
  have sum := SynchronizedPaths.sum_bound tmap sn A (starts B u N) C 3752023969 N
    (2^266*(2^3743153888*B)) (fun x hx => trace_leads (good x hx).1)
    (fun x hx => (c x hx).2.1) (fun x hx => (c x hx).2.2) (fun x hx => (c x hx).1)
  exact cancel (b := 3743153888) (k := 266) (l := 157943) (by decide)
    ((Nat.mul_le_mul_right N hA).trans sum)


theorem first_entry (ho : Odd u) (h3 : ¬3 ∣ u) (hB : u ≤ B)
    (hN : 2^3743553810*B ≤ N) :
    ∃ A : Finset ℕ, (∀ n ∈ A, N < 3*n ∧ n < N ∧ Odd n ∧ Enters B u n) ∧
      (N : ℝ) ≤ 2^(3742996211 : ℕ)*B*(A.card : ℝ) := by
  obtain ⟨F,loss,offers⟩ := receivers116
  refine ⟨starts B u N,?_,?_⟩
  · intro n hn
    obtain ⟨hi,lo,h⟩ := mem_filter.mp hn
    exact ⟨lo,mem_range.mp hi,h⟩
  exact_mod_cast fromProfile loss offers ho hB h3 hN

#print axioms first_entry
end R118.First
end
