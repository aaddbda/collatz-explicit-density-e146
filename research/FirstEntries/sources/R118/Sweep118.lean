module
public import Link118
/- Adapted from Rahil Banthia, collatz-density-local 11411b5, Apache-2.0.
   LiftPad, SweepLaw, Sweep and Lift, specialized to guarded reachability. -/
@[expose] public section
namespace R118.Safe
open Finset Real FourRoute.Sweep FourRoute
open Route (P fiber loss)
open scoped Pointwise
set_option maxHeartbeats 1800000


namespace BadReal

variable {q n e D : ℕ} {G : Goal} {d d' : ℝ}

/-- It suffices to bound the loss of each potential failure slice whose
sumset lies in the failure fiber of digit one. -/
theorem block (h : BadReal q G n e d) (hD : 18 ≤ D)
    (hinc : ∀ z : ℤ, ¬ (3 : ℤ) ∣ z → ∀ A : Finset (ZMod (P n)), A.Nonempty →
      d ≤ loss n (A + shifts n D z 1).card → d' ≤ loss n A.card) :
    BadReal q G (n + 4) (e + D) d' := by
  have hq := h.1
  have hn : 1 ≤ n := by omega
  have h1 : ¬ (3 : ℤ) ∣ 1 := by norm_num
  refine ⟨by omega, ?_⟩
  intro y hy hnew
  obtain ⟨z, hz, hlarge⟩ := large_slice hn (fun x => ¬ Can q G (n + 4) (e + D) x) hy
  obtain ⟨A, hcard, hback⟩ := back_sum (can_link hq G e D hD) hz h1
  rw [← hcard] at hlarge
  have ha : A.Nonempty := by
    apply card_pos.mp
    have hpos := hnew.card_pos.trans_le hlarge
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at hpos
    exact (lt_irrefl _) hpos
  have hp := (ha.add (shifts_nonempty n hD hz 1)).card_pos
  have hold := h.2 1 h1 (card_pos.mp (hp.trans_le hback))
  have hbound := hinc z hz A ha (hold.trans (loss_card n hp hback))
  have hnew' := loss_card (n + 4) hnew.card_pos hlarge
  rw [loss_lift hn] at hnew'
  exact hbound.trans hnew'

/-- Extra doublings change the digit and rescale the coordinate. -/
theorem doubles (h : BadReal q G n e d) (D : ℕ) : BadReal q G n (e + D) d := by
  have hn : 1 ≤ n := Nat.succ_le_iff.mpr (Nat.zero_le q |>.trans_lt h.1)
  refine ⟨h.1, ?_⟩
  intro y hy hnew
  have hz : ¬ (3 : ℤ) ∣ 2 ^ D * y := by
    intro he
    have h2 := Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd he).resolve_right hy)
    norm_num at h2
  have hcard : (fiber n (fun x => ¬ Can q G n (e + D) x) y).card ≤
      (fiber n (fun x => ¬ Can q G n e x) (2 ^ D * y)).card := by
    rw [← card_image_of_injective _ (scale_bijective n D).1]
    apply card_le_card
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    refine fiber_at.mpr (fun hp => (fiber_at.mp hu) ?_)
    unfold Can
    rw [show e + D + 1 = D + (e + 1) by omega]
    apply Reaches.doubles_coord hn (z := 2 ^ D * y) (c := 0) (by ring) u
    rw [Int.cast_zero, add_zero]
    exact hp
  exact (h.2 _ hz (card_pos.mp (hnew.card_pos.trans_le hcard))).trans
    (loss_card n hnew.card_pos hcard)

/-- Spend k further blocks and any common budget of at least 18 per block. -/
theorem pad (h : BadReal q G n e d) {k : ℕ} (hD : 18 * k ≤ D) :
    BadReal q G (n + 4 * k) (e + D) d := by
  induction k generalizing D with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using h.doubles D
  | succ k ih =>
    have hsmall := ih (D := D - 18) (by omega)
    rw [show n + 4 * (k + 1) = n + 4 * k + 4 by omega,
      show e + D = e + (D - 18) + 18 by omega]
    apply hsmall.block (le_refl 18)
    intro z hz A ha hd
    exact hd.trans (loss_card _ ha.card_pos (card_le_card_add_right
      (shifts_nonempty _ (le_refl 18) hz 1)))

end BadReal


section
variable {α : Type*} [DecidableEq α]

private noncomputable def flat (A : Finset α) (x : α) : ℝ :=
  if x ∈ A then (A.card : ℝ)⁻¹ else 0

private theorem flat_nonneg (A : Finset α) (x : α) : 0 ≤ flat A x := by
  unfold flat
  split <;> positivity

private theorem flat_pos {A : Finset α} (ha : A.Nonempty) (x : α) :
    0 < flat A x ↔ x ∈ A := by
  have hc := ha.card_pos
  by_cases h : x ∈ A
  · simp only [flat, h, ite_true]
    exact iff_of_true (by positivity) trivial
  · simp [flat, h]

variable [Fintype α]

private theorem flat_sum {A : Finset α} (ha : A.Nonempty) : ∑ x, flat A x = 1 := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  simp only [flat, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

private theorem flat_cross {p : α → ℝ} {A : Finset α}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hpa : ∀ x, 0 < p x → x ∈ A) :
    (∑ x, -p x * log (flat A x)) = log A.card := by
  calc
    _ = ∑ x, -p x * log (A.card : ℝ)⁻¹ := by
      refine sum_congr rfl fun x _ => ?_
      rcases (hp x).eq_or_lt with h | h
      · simp [← h]
      · simp only [flat, hpa x h, ite_true]
    _ = _ := by rw [← sum_mul, sum_neg_distrib, hs, log_inv]; ring

private theorem flat_ent {A : Finset α} (ha : A.Nonempty) : ent (flat A) = log A.card := by
  simpa only [ent, negMulLog_def] using
    flat_cross (flat_nonneg A) (flat_sum ha) (fun x => (flat_pos ha x).mp)

omit [DecidableEq α] in
private theorem ent_on {p : α → ℝ} {A : Finset α}
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hpa : ∀ x, 0 < p x → x ∈ A) :
    A.Nonempty ∧ ent p ≤ log A.card := by
  classical
  have ha : A.Nonempty := by
    by_contra he
    have h : ∑ x, p x ≤ 0 := sum_nonpos fun x _ => le_of_not_gt fun hx =>
      he ⟨x, hpa x hx⟩
    exact one_pos.not_ge (hs.symm.le.trans h)
  exact ⟨ha, (ent_le_cross hp hs (flat_nonneg A) (flat_sum ha).le
    (fun x hx => (flat_pos ha x).mpr (hpa x hx))).trans_eq (flat_cross hp hs hpa)⟩

end


/-- The input digit and the law may depend on the stage. The remaining
duration does not depend on the sampled state. -/
def Laws (q : ℕ) (G : Goal) : State :=
  fun n e M u f => ∃ (y : ℤ) (p : ZMod (P n) → ℝ), ¬ (3 : ℤ) ∣ y ∧
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    (∀ x, 0 < p x → ¬ Can q G n e (y + 3 * (x.val : ℤ))) ∧
    u = deficit p ∧ f = noise p M

private theorem loss_eq {n : ℕ} {A : Finset (ZMod (P n))} (h : A.Nonempty) :
    loss n A.card = log (P n) - log A.card := by
  have hc := h.card_pos
  exact log_div (by unfold P; positivity) (by positivity)

theorem laws_initial {q n e : ℕ} {G : Goal} {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y)
    (ha : (fiber n (fun x => ¬ Can q G n e x) y).Nonempty) :
    ∃ f ≤ 208, Laws q G n e (2 ^ 300)
      (loss n (fiber n (fun x => ¬ Can q G n e x) y).card) f := by
  let A := fiber n (fun x => ¬ Can q G n e x) y
  refine ⟨noise (flat A) (2 ^ 300), ?_, y, flat A, hy, flat_nonneg A, flat_sum ha,
    fun x hx => fiber_at.mp ((flat_pos ha x).mp hx), ?_, rfl⟩
  · exact noise_start (flat_nonneg A) (flat_sum ha)
  · rw [deficit, loss_eq ha, flat_ent (show A.Nonempty from ha)]

theorem laws_terminal {q n e : ℕ} {G : Goal} {d : ℝ}
    (h : BadReal q G n e d) : Terminal (Laws q G) n e d := by
  intro k b M v g _ hcost hM hs
  obtain ⟨y, p, hy, hp, hsum, hbad, rfl, rfl⟩ := hs
  obtain ⟨ha, hle⟩ := ent_on (A := fiber (n + 4 * k) (fun x => ¬ Can q G (n + 4 * k) b x) y)
    hp hsum (fun x hx => fiber_at.mpr (hbad x hx))
  have hb := h.pad (k := k) (D := b - e) (by omega)
  rw [show e + (b - e) = b by omega] at hb
  refine ⟨(hb.2 y hy ha).trans ?_, ?_⟩
  · rw [deficit, loss_eq ha]
    exact sub_le_sub_left hle _
  · exact noise_terminal hp hsum hM

theorem step_of_extend {q : ℕ} {G : Goal} (hx : Extend (Laws q G) q) :
    Step (BadReal q G) := by
  intro n e d d' _ hN _ hdd h
  refine ⟨h.1.trans_le (by unfold after; omega), ?_⟩
  intro y hy ha
  obtain ⟨f, hf, hs⟩ := laws_initial hy ha
  exact hdd.trans (budget hx (laws_terminal h) h.1 hN hf hs)



private theorem pos_of_sum {α : Type*} [Fintype α] {f : α → ℝ}
    (h : 0 < ∑ x, f x) : ∃ x, 0 < f x := by
  by_contra! he
  exact h.not_ge (sum_nonpos fun x _ => he x)

private theorem mix_support {n q D e : ℕ} {G : Goal} (hn : q < n)
    (hD : 18 ≤ D) (he : D ≤ e) {y : ℤ} {w : Fin 81 → ℝ}
    {p : ZMod (P (n + 4)) → ℝ} {A B : Fin 81 → ZMod (P n) → ℝ}
    {T : Fin 81 → ZMod (P n) → ZMod (P n) → ℝ}
    (hw : ∀ v, 0 ≤ w v) (z : Fin 81 → ℤ) (hz : ∀ v, ¬ (3 : ℤ) ∣ z v)
    (hz' : ∀ v, z v = y + 3 * (v.val : ℤ))
    (hp : ∀ x, 0 < p x → ¬ Can q G (n + 4) e (y + 3 * (x.val : ℤ)))
    (hs : ∀ v x, 0 < w v → 0 < A v x → 0 < p (pack v x))
    (ht : ∀ v, Transport (fun a b => b - a ∈ shifts n D (z v) 1)
      (scaled n D (A v)) (B v) (T v)) (b : ZMod (P n)) (hb : 0 < mix w B b) :
    ¬ Can q G n (e - D) (1 + 3 * (b.val : ℤ)) := by
  obtain ⟨v, hv⟩ := pos_of_sum (f := fun v => w v * B v b) hb
  have hwv := pos_of_mul_pos_left hv ((ht v).output_nonneg b)
  have hB := pos_of_mul_pos_right hv (hw v)
  rw [← (ht v).col b] at hB
  obtain ⟨a, ha⟩ := pos_of_sum hB
  let x := (scaleEquiv n D).symm a
  have hx : 0 < A v x := ha.trans_le ((ht v).le_row a b)
  have hax : (2 : ZMod (P n)) ^ D * x = a := (scaleEquiv n D).apply_symm_apply a
  intro hc
  have hl := can_link hn G (e - D) D hD (z v) 1 (hz v) (by norm_num) x (b - a)
    ((ht v).positive_edge ha)
  rw [hax, show a + (b - a) = b by ring, Nat.sub_add_cancel he] at hl
  apply hp _ (hs v x hwv hx)
  rw [pack_val (by omega)]
  have hcoord : y + 3 * ((↑(v.val + 81 * x.val : ℕ)) : ℤ) =
      z v + Q * (x.val : ℤ) := by rw [hz', Q]; push_cast; ring
  rw [hcoord]
  exact hl hc

/-- Entropy gain and control of the auxiliary noise for a single
active block, with one duration selected from the whole input law. -/
theorem laws_extend (q : ℕ) (G : Goal) : Extend (Laws q G) q := by
  classical
  intro n e M u f hq hn he hM h
  obtain ⟨y, p, hy, hp, hps, hbad, rfl, rfl⟩ := h
  obtain ⟨w, A, hw, hws, ha, has, _, hpos, hent, hnoise⟩ :=
    split_law (n := n) (by omega) hp hps
  let z (v : Fin 81) : ℤ := y + 3 * (v.val : ℤ)
  have hz (v : Fin 81) : ¬ (3 : ℤ) ∣ z v := by unfold z; omega
  obtain ⟨j, hj, hj', hprice⟩ := choose_length hw hws hz ha has
  choose B T ht ho hgain using fun v =>
    exists_cap (hz v) (ha v) (by omega : 2 ≤ j)
  have hb (v : Fin 81) := (ht v).output_nonneg
  have hbs (v : Fin 81) := (ht v).output_sum ((sum_scaled n _ _).trans (has v))
  have hlength : 2 ^ 293 ≤ M / 81 := noise_quotient_lower hM
  have hlo : 0 < M / 81 := by omega
  have hhi : n ≤ 10 ^ 7 := by omega
  have htelescope (v : Fin 81) :=
    noise_telescope hhi (hz v) (ha v) (has v) hj hj' hlength (ht v) (ho v)
  have hdef := mix_deficit (by omega) hw hws hb hent hgain
  have haux := mix_noise hp hps hM hw hws hb (hnoise hlo) htelescope hprice
  refine ⟨j * 166, deficit (mix w B), noise (mix w B) (2 ^ (j * 166) * (M / 81)),
    by omega, by omega, ?_, ?_⟩
  · refine ⟨1, mix w B, by norm_num, ?_, ?_, ?_, rfl, rfl⟩
    · exact fun x => sum_nonneg fun v _ => mul_nonneg (hw v) (hb v x)
    · rw [sum_mix]; simpa only [hbs, mul_one] using hws
    · exact mix_support hq (by omega) (by omega : j * 166 ≤ e) hw z hz (fun _ => rfl) hbad hpos ht
  · linarith only [hdef, haux]

theorem step (q : ℕ) (G : Goal) : Step (BadReal q G) :=
  step_of_extend (laws_extend q G)

theorem BadReal.finish {q n e : ℕ} {G : Goal} {d : ℝ} (h : BadReal q G n e d)
    (hd : 1.1 * (n : ℝ) ≤ d) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    Can q G n e y := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le q).trans_lt h.1
  have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  refine h.can (lt_of_lt_of_le ?_ hd) hy
  rw [P, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  calc
    _ ≤ (n : ℝ) * log 3 := mul_le_mul_of_nonneg_right hle (log_nonneg (by norm_num))
    _ < 1.1 * n := by
      rw [mul_comm (1.1 : ℝ)]
      exact mul_lt_mul_of_pos_left (by linarith only [log_three_lt_d9]) hn


set_option linter.constructorNameAsVariable false in
theorem route {q B : ℕ} (hq : q = 99652)
    (S : Finset (ZMod (3 ^ q))) (hd : 2 * P q ≤ 2 ^ 30 * S.card)
    {u : ℕ} (hu : 0 < u) (hu3 : ¬ 3 ∣ u) (high : 6*(B+1) < u) :
    ∃ t : ℕ, Trace u t 5791673 3752023969 ∧ Guard B t 5791673 ∧
      Odd t ∧ (t : ZMod (3 ^ q)) ∈ S := by
  let G : Goal := (B, fun v => Odd v ∧ (v : ZMod (3 ^ q)) ∈ S)
  have hw : BadReal q G 150553 2533749312 1500 := by
    have h := warm_odd hq S hd
    refine ⟨h.1,?_⟩
    intro y hy hn
    have sub : fiber 150553 (fun x => ¬ Can q G 150553 2533749312 x) y ⊆
        fiber 150553 (fun x => ¬ FourRoute.Can q G.2 150553 2533749312 x) y := by
      intro x hx
      rw [fiber_at] at hx ⊢
      intro hc
      apply hx
      intro z hz he hl
      obtain ⟨v,p,hv⟩ := hc z hz he
      exact ⟨v,p,(small_guard p ((Nat.mul_le_mul_right G.1 (Nat.pow_le_pow_right
        (by decide : 0<2) (by rw [hq]; decide : 150553-q ≤ reserve 150553))).trans_lt ((Nat.mul_le_mul_left _ (by omega : G.1 ≤ 6*(G.1+1))).trans_lt hl))).1,hv⟩
    exact (h.2 y hy (hn.mono sub)).trans (loss_card _ hn.card_pos (card_le_card sub))
  have h := FourRoute.Sweep.finish (step _ _) hw
  have hy : ¬ (3 : ℤ) ∣ (u : ℤ) := by exact_mod_cast hu3
  have h' := h.finish (by rw [mul_comm, Nat.cast_ofNat]; exact above_full.le)
    hy u hu (Int.ModEq.refl _) (by rw [show reserve 5891325=0 by decide,pow_zero,one_mul]; exact high)
  subst q
  exact h'

#print axioms route
end R118.Safe
end
