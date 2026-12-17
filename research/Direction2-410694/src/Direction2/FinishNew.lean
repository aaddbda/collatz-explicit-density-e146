import Direction2.MultiLift
import Direction2.SweepNew
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finish-gain closure, bad-class exclusion, and budget bridge (`P_new = 410694`)

Self-contained fractional-moment tree truncation, class exclusion at depth `10873`,
and kernel-verified deadline / Sprout / decimal-digit inequalities for our GPU-discovered
`K = 2, T = 3, g = 113 / 125, H_ratio = 58` certificate.
-/

namespace Direction2.Finish

open Real Finset

-- --- Shortcut Collatz map, inverse traces, and branch separation ---

/-- Collatz shortcut map `T(n) = n / 2` (even), `(3n + 1) / 2` (odd). -/
def tmap (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def Leads (a b : ℕ) : Prop :=
  ∃ k, tmap^[k] a = b

theorem Leads.refl (x : ℕ) : Leads x x :=
  ⟨0, rfl⟩

theorem Leads.trans {a b c : ℕ} (h₁ : Leads a b) (h₂ : Leads b c) : Leads a c := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

private theorem tmap_two_mul (n : ℕ) : tmap (2 * n) = n := by
  rw [tmap, ite_eq_left (by omega)]
  omega

private theorem tmap_odd {n : ℕ} (hn : Odd n) : tmap n = (3 * n + 1) / 2 := by
  rw [tmap, ite_eq_right (by rw [Nat.odd_iff.mp hn]; decide)]

private theorem tmap_iterate_two_pow_mul (d n : ℕ) : tmap^[d] (2 ^ d * n) = n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, tmap_two_mul, ih]

theorem principal_leads (x : ℕ) : Leads (4 * x) x :=
  ⟨2, by rw [show 4 * x = 2 ^ 2 * x by ring, tmap_iterate_two_pow_mul]⟩

private theorem tmap_four_loop (n : ℕ) :
    tmap^[n] 4 = 4 ∨ tmap^[n] 4 = 2 ∨ tmap^[n] 4 = 1 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h
    · rw [h]; right; left; decide
    · rw [h]; right; right; decide
    · rw [h]; right; left; decide

private theorem five_nonrepeat {m : ℕ} (hm : 1 ≤ m) : tmap^[m] 5 ≠ 5 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · decide
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
    rw [hn, Nat.add_comm 2 n, Function.iterate_add_apply, show tmap^[2] 5 = 4 by decide]
    rcases tmap_four_loop n with h | h | h <;> rw [h] <;> decide

private theorem five_unique {z i k : ℕ} (hi : tmap^[i] z = 5) (hk : tmap^[k] z = 5) :
    i = k := by
  rcases lt_trichotomy i k with h | rfl | h
  · exfalso
    have hdiff : tmap^[k - i] 5 = 5 := by
      calc tmap^[k - i] 5 = tmap^[k - i] (tmap^[i] z) := by rw [hi]
        _ = tmap^[k] z := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
        _ = 5 := hk
    exact five_nonrepeat (by omega) hdiff
  · rfl
  · exfalso
    have hdiff : tmap^[i - k] 5 = 5 := by
      calc tmap^[i - k] 5 = tmap^[i - k] (tmap^[k] z) := by rw [hk]
        _ = tmap^[i] z := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
        _ = 5 := hi
    exact five_nonrepeat (by omega) hdiff

/-- Positive inverse path from `u` to `v` using `r` odd inversions and `E` halvings. -/
inductive Trace (u : ℕ) : ℕ → ℕ → ℕ → Prop
  | refl (hu : 0 < u) : Trace u u 0 0
  | doubles {v r E : ℕ} (p : Trace u v r E) (d : ℕ) : Trace u (2 ^ d * v) r (E + d)
  | letter {v r E d t : ℕ} (p : Trace u v r E) (hd : 1 ≤ d) (ht : Odd t)
      (he : 3 * t + 1 = 2 ^ d * v) : Trace u t (r + 1) (E + d)

theorem Trace.trans {u v w r E r' E' : ℕ}
    (h : Trace u v r E) (h' : Trace v w r' E') : Trace u w (r + r') (E + E') := by
  induction h' with
  | refl => exact h
  | doubles _ d ih =>
    rw [← Nat.add_assoc E]
    exact ih.doubles d
  | letter _ hd ht he ih =>
    rw [← Nat.add_assoc E]
    exact ih.letter hd ht he

theorem trace_leads {u v r E : ℕ} (h : Trace u v r E) : Leads v u := by
  induction h with
  | refl => exact Leads.refl _
  | doubles _ d ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + d, by rw [Function.iterate_add_apply, tmap_iterate_two_pow_mul, hk]⟩
  | @letter v _ _ d t _ hd ht he ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (d - 1 + 1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, tmap_odd ht]
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    rw [hpow, mul_assoc] at he
    have hdiv : (3 * t + 1) / 2 = 2 ^ (d - 1) * v := by omega
    rw [hdiv, tmap_iterate_two_pow_mul, hk]

theorem second_trace {x y : ℕ} (hx : 0 < x) (s : Direction2.Second x y) :
    ∃ e, Trace x y 1 e := by
  obtain ⟨_, z, d, _, hz, hz', rfl⟩ := s
  exact ⟨1 + d, ((Trace.refl hx).letter (by decide : 1 ≤ 1) hz hz').doubles d⟩

theorem second_leads {x y : ℕ} (hx : 0 < x) (s : Direction2.Second x y) : Leads y x := by
  obtain ⟨e, h⟩ := second_trace hx s
  exact trace_leads h

theorem second_lt {X x y : ℕ} (s : Direction2.Second x y) (hx : 4 * x < X) : y < X := by
  obtain ⟨_, z, d, hd, _, hz, rfl⟩ := s
  have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  omega

theorem second_separate {x y z : ℕ} (s : Direction2.Second x y) (hx : Leads x 5)
    (hp : Leads z (4 * x)) (hs : Leads z y) : False := by
  obtain ⟨_, a, d, _, ha, he, rfl⟩ := s
  obtain ⟨i, hi⟩ := hp
  obtain ⟨k, hk⟩ := hs
  obtain ⟨b, hb⟩ := hx
  have h₁ : tmap^[i + 1] z = 2 * x := by
    rw [Function.iterate_succ_apply', hi, show 4 * x = 2 * (2 * x) by omega, tmap_two_mul]
  have h₂ : tmap^[d + k] z = a := by
    rw [Function.iterate_add_apply, hk, tmap_iterate_two_pow_mul]
  have ht : tmap a = x := by
    rw [tmap_odd ha, he]
    omega
  have h₃ : tmap^[b + (i + 1 + 1)] z = 5 := by
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', h₁, tmap_two_mul, hb]
  have h₄ : tmap^[b + (d + k + 1)] z = 5 := by
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', h₂, ht, hb]
  have heq := Nat.succ.inj (Nat.add_left_cancel (five_unique h₃ h₄))
  rw [heq, h₂] at h₁
  have := Nat.odd_iff.mp ha
  omega

def Separated (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z i j : ℕ, tmap^[i] z = x → tmap^[j] z = y → x = y

def Leaf (x : ℕ) : Prop :=
  x < 3 ^ 10873 ∧ 3 ^ 10873 ≤ 4 * x ∧ ¬ 3 ∣ x ∧
    ∃ j ≤ 602024, ∃ e, Trace 5 x j e

structure Cut (X D x : ℕ) (U : Finset ℕ) : Prop where
  below : ∀ u ∈ U, u < X
  paths : ∀ u ∈ U, ¬ 3 ∣ u ∧ ∃ j ≤ D, ∃ e, Trace 5 u j e
  parent : ∀ u ∈ U, Leads u x
  apart : ∀ u ∈ U, ∀ v ∈ U, ∀ z, Leads z u → Leads z v → u = v

theorem Cut.single {X D j E x : ℕ} (hx : x < X) (hu : x % 3 = 2) (hj : j ≤ D)
    (h : Trace 5 x j E) : Cut X D x {x} := by
  constructor
  · intro u hu'; rwa [mem_singleton.mp hu']
  · intro u hu'; rw [mem_singleton.mp hu']; exact ⟨by omega, j, hj, E, h⟩
  · intro u hu'; rw [mem_singleton.mp hu']; exact Leads.refl _
  · intro u hu' v hv _ _ _; exact (mem_singleton.mp hu').trans (mem_singleton.mp hv).symm

theorem Cut.up {X D x y : ℕ} {U : Finset ℕ} (h : Cut X D y U) (hp : Leads y x) :
    Cut X D x U :=
  ⟨h.below, h.paths, fun u hu => (h.parent u hu).trans hp, h.apart⟩

theorem Cut.join {X D x y : ℕ} {U V : Finset ℕ} (hxpos : 0 < x)
    (h : Cut X D (4 * x) U) (g : Cut X D y V)
    (s : Direction2.Second x y) (hx : Leads x 5) : Disjoint U V ∧ Cut X D x (U ∪ V) := by
  have sep (u) (hu : u ∈ U) (v) (hv : v ∈ V) (z) (a : Leads z u) (b : Leads z v) :
      False := second_separate s hx (a.trans (h.parent u hu)) (b.trans (g.parent v hv))
  refine ⟨disjoint_left.mpr (fun u hu hv => sep u hu u hv u (.refl _) (.refl _)), ?_⟩
  constructor
  · intro u hu; exact (mem_union.mp hu).elim (h.below u) (g.below u)
  · intro u hu; exact (mem_union.mp hu).elim (h.paths u) (g.paths u)
  · intro u hu
    exact (mem_union.mp hu).elim
      ((h.up (principal_leads x)).parent u) ((g.up (second_leads hxpos s)).parent u)
  · intro u hu v hv z a b
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact h.apart u hu v hv z a b
    · exact (sep u hu v hv z a b).elim
    · exact (sep v hv u hu z b a).elim
    · exact g.apart u hu v hv z a b

def crossed (X : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter fun u => X ≤ 4 * u

-- --- Fractional-moment tree truncation (`D_cut = 602024`, `log X ≤ 11946`) ---

noncomputable def credit (X j : ℕ) (m : ℝ) : ℝ :=
  m - (799 / 800 : ℝ) ^ j * (256 * (X : ℝ)) ^ (1 / 16 : ℝ) * m ^ (17 / 16 : ℝ)

private theorem left_end : (1 / 220 : ℝ) ^ (17 / 16 : ℝ) ≤ 18 / (25 * 220) := by
  apply le_of_pow_le_pow_left₀ (n := 16) (by positivity) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 220),
    show (17 / 16 : ℝ) * ((16 : ℕ) : ℝ) = (17 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private theorem contraction {q : ℝ} (hq : 1 / 220 ≤ q) (hu : q < 1) :
    799 / 800 * q ^ (17 / 16 : ℝ) + (1 - q) ^ (17 / 16 : ℝ) ≤ 799 / 800 := by
  let a := (1 - q) * 220 / 219
  have ha : 0 ≤ a := by unfold a; linarith only [hu]
  have hb : 0 ≤ 1 - a := by unfold a; linarith only [hq]
  have h := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 17 / 16)).2
    (show (1 / 220 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) ha hb (by ring)
  dsimp only at h
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show a * (1 / 220) + (1 - a) * 1 = q by unfold a; ring, Real.one_rpow] at h
  have h₁ := mul_le_mul_of_nonneg_left left_end ha
  have h₂ : (1 - q) ^ (17 / 16 : ℝ) ≤ 1 - q :=
    Real.rpow_le_self_of_le_one (by linarith only [hu]) (by linarith only [hq]) (by norm_num)
  unfold a at h h₁
  linarith only [h, h₁, h₂, hu]

theorem split_credit {X j : ℕ} {m q : ℝ}
    (hm : 0 < m) (hq : 1 / 220 ≤ q) (hu : q < 1) :
    credit X (j + 1) m ≤ credit X (j + 1) (m * q) + credit X j (m * (1 - q)) := by
  have hq₀ : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have h := mul_le_mul_of_nonneg_left (contraction hq hu)
    (show 0 ≤ (799 / 800 : ℝ) ^ j * (256 * (X : ℝ)) ^ (1 / 16 : ℝ) *
      m ^ (17 / 16 : ℝ) by positivity)
  rw [credit, credit, credit, pow_succ, Real.mul_rpow hm.le hq₀.le,
    Real.mul_rpow hm.le (sub_nonneg.mpr hu.le)]
  linarith only [h]

private theorem exhausted {X : ℕ} {m : ℝ} (hx : 0 < X) (hm : 0 < m) :
    credit X 0 m ≤ 1 / (256 * (X : ℝ)) := by
  rw [credit, pow_zero, one_mul]
  rcases le_or_gt m (1 / (256 * (X : ℝ))) with h | h
  · exact (sub_le_self _ (by positivity)).trans h
  rw [div_lt_iff₀ (by positivity), mul_comm] at h
  have hs := Real.one_le_rpow h.le (by norm_num : (0 : ℝ) ≤ 1 / 16)
  rw [Real.mul_rpow (by positivity) hm.le] at hs
  rw [show (17 / 16 : ℝ) = 1 / 16 + 1 by norm_num, Real.rpow_add hm, Real.rpow_one]
  linarith only [mul_le_mul_of_nonneg_right hs hm.le,
    show 0 ≤ 1 / (256 * (X : ℝ)) by positivity]

private theorem initial_new {X : ℕ} (hx : 0 < X) (hl : log X ≤ 11946) :
    255 / 256 ≤ credit X 602024 1 := by
  have hr : (799 / 800 : ℝ) ^ (602024 : ℕ) * (256 * (X : ℝ)) ^ (1 / 16 : ℝ)
      ≤ 1 / 256 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
      log_mul (by positivity) (by positivity), one_div (256 : ℝ), log_inv,
      show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, log_pow]
    push_cast
    linarith only [hl, log_two_lt_d9,
      log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 799 / 800)]
  rw [credit, Real.one_rpow, mul_one]
  exact (by norm_num : (255 / 256 : ℝ) ≤ 1 - 1 / 256).trans (sub_le_sub_left hr 1)

noncomputable def paid (X : ℕ) (B : ℝ) (U : Finset ℕ) : ℝ :=
  (U.card : ℝ) / (256 * X) + B * (crossed X U).card

private theorem paid_union {X : ℕ} {B : ℝ} {U V : Finset ℕ} (hd : Disjoint U V) :
    paid X B (U ∪ V) = paid X B U + paid X B V := by
  have h : Disjoint (crossed X U) (crossed X V) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  have he : crossed X (U ∪ V) = crossed X U ∪ crossed X V := by simp [crossed, filter_union]
  rw [paid, paid, paid, he, card_union_of_disjoint hd, card_union_of_disjoint h,
    Nat.cast_add, Nat.cast_add, add_div]
  ring

private theorem stop {X j x : ℕ} {m B : ℝ} (hx : 0 < X) (hm : 0 < m)
    (hb : X ≤ 4 * x → m ≤ B) (ht : j = 0 ∨ X ≤ 4 * x) :
    credit X j m ≤ paid X B {x} := by
  by_cases h : X ≤ 4 * x
  · simp only [paid, crossed, filter_singleton, ite_eq_left h, card_singleton,
      Nat.cast_one, mul_one]
    unfold credit
    exact (sub_le_self _ (by positivity)).trans ((hb h).trans
      (le_add_of_nonneg_left (by positivity)))
  simpa [paid, crossed, filter_singleton, h, ht.resolve_right h] using exhausted hx hm

private theorem build {X D : ℕ} {w : ℕ → ℝ} {B : ℝ}
    (c : Direction2.Capacity X w B) (l : ℕ) :
    ∀ x j E : ℕ, ∀ m : ℝ, x < X → x % 3 = 2 → j ≤ D → Trace 5 x (D - j) E →
      0 < m → m ≤ w x → j * X + (X - x) ≤ l →
      ∃ U, Cut X D x U ∧ (∀ u ∈ U, u % 3 = 2) ∧ credit X j m ≤ paid X B U := by
  induction l with
  | zero =>
    intro x j E m hx _ _ _ _ _ hlen
    omega
  | succ l ih =>
    intro x j E m hx hu hj tr hm hc hlen
    by_cases ht : j = 0 ∨ X ≤ 4 * x
    · exact ⟨{x}, Cut.single hx hu (Nat.sub_le _ _) tr, by simpa using hu,
        stop (by omega) hm (fun h => hc.trans (c.crossing x hu h)) ht⟩
    have hs : 4 * x < X := by omega
    have hxpos : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | hxp
      · exfalso; norm_num at hu
      · exact hxp
    have hp : Trace 5 (4 * x) (D - j) (E + 2) := tr.doubles 2
    have pr (p : ℝ) (h : 0 < p) (hu' : p ≤ w (4 * x)) :=
      ih (4 * x) j (E + 2) p hs (by omega) hj hp h hu' (by omega)
    rcases c.step x hu hs with h | ⟨y, q, s, hq, hq', hp', hy'⟩
    · obtain ⟨A, hA, ha, hb⟩ := pr m hm (hc.trans h)
      exact ⟨A, hA.up (principal_leads x), ha, hb⟩
    have hq₀ : 0 < q := by linarith only [hq]
    have hr₀ : 0 < 1 - q := sub_pos.mpr hq'
    obtain ⟨A, hA, huA, ha⟩ := pr _ (mul_pos hm hq₀)
      ((mul_le_mul_of_nonneg_right hc hq₀.le).trans hp')
    obtain ⟨e, hy⟩ := second_trace hxpos s
    have hytr : Trace 5 y (D - (j - 1)) (E + e) := by
      rw [show D - (j - 1) = D - j + 1 by omega]
      exact tr.trans hy
    have shorter : (j - 1) * X + (X - y) ≤ l := by
      have hj' : j = j - 1 + 1 := by omega
      have hmul : j * X = (j - 1) * X + X := by
        conv_lhs => rw [hj']
        rw [Nat.succ_mul]
      omega
    obtain ⟨V, hV, huV, hv⟩ := ih y (j - 1) (E + e) (m * (1 - q)) (second_lt s hs) s.1 (by omega)
      hytr (mul_pos hm hr₀) ((mul_le_mul_of_nonneg_right hc hr₀.le).trans hy') shorter
    obtain ⟨hd, hcut⟩ := hA.join hxpos hV s (trace_leads tr)
    have hsplit := split_credit (X := X) (j := j - 1) hm hq hq'
    rw [show j - 1 + 1 = j by omega] at hsplit
    exact ⟨A ∪ V, hcut, fun u hu => (mem_union.mp hu).elim (huA u) (huV u),
      (hsplit.trans (add_le_add ha hv)).trans_eq (paid_union hd).symm⟩

theorem cut_new {X : ℕ} {w : ℕ → ℝ} {B : ℝ}
    (c : Direction2.Capacity X w B) (hx : 5 < X) (hl : log X ≤ 11946) :
    ∃ A : Finset ℕ, (∀ x ∈ A, x < X ∧ X ≤ 4 * x ∧ x % 3 = 2 ∧
      ∃ j ≤ 602024, ∃ e, Trace 5 x j e) ∧
      Separated A ∧ 254 / 256 ≤ B * (A.card : ℝ) := by
  have h : Trace 5 5 (602024 - 602024) 0 := by
    rw [Nat.sub_self]
    exact Trace.refl (by decide)
  obtain ⟨U, hu, hu', hb⟩ := build (D := 602024) c (602024 * X + (X - 5)) 5 602024 0 1 hx
    (by decide) le_rfl h (by norm_num) c.root le_rfl
  have sub : crossed X U ⊆ U := filter_subset _ _
  refine ⟨crossed X U, ?_, ?_, ?_⟩
  · intro x hh
    exact ⟨hu.below x (sub hh), (mem_filter.mp hh).2, hu' x (sub hh), (hu.paths x (sub hh)).2⟩
  · intro x h₁ y h₂ z i j hi hj
    exact hu.apart x (sub h₁) y (sub h₂) z ⟨i, hi⟩ ⟨j, hj⟩
  · have hX : 0 < X := by omega
    have hcard : (U.card : ℝ) ≤ X := by
      exact_mod_cast (card_le_card (show U ⊆ range X from
        fun u h => mem_range.mpr (hu.below u h))).trans_eq (card_range X)
    have herr : (U.card : ℝ) / (256 * X) ≤ 1 / 256 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hcard]
    rw [paid] at hb
    linarith only [initial_new hX hl, hb, herr]

-- --- Tightened leaf capacity, headcount, and bad-class exclusion at `n_final = 10873` ---

private theorem crossing_pow :
    (20 : ℕ) ^ 113 * 20 ^ 125 ≤ 301 ^ 125 := by decide +kernel

private theorem crossing_new {X x : ℕ} (hx : 0 < x) (hX : 0 < X) (h : X ≤ 4 * x) :
    Direction2.scaleAt x ≤ (301 / 20 : ℝ) / exp ((113 / 125 : ℝ) * log X) := by
  have hh : (X : ℝ) ≤ 4 * x := by exact_mod_cast h
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at ht
  have hc : ((20 : ℝ) ^ 113) * (20 : ℝ) ^ 125 ≤ (301 : ℝ) ^ 125 := by
    exact_mod_cast crossing_pow
  have hl := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    show (20 : ℝ) = 4 * 5 by norm_num, log_mul (by positivity) (by positivity)] at hl
  push_cast at hl
  rw [Direction2.scaleAt, le_div_iff₀ (exp_pos _), ← exp_add]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp, log_div (by positivity) (by positivity),
    show ((20 : ℝ)) = 20 by norm_num,
    show (20 : ℝ) = 4 * 5 by norm_num, log_mul (by positivity) (by positivity)]
  linarith only [ht, hl]

private theorem capacity_new {X : ℕ} {v : ℕ → ℕ}
    (c : Direction2.RowTable v) (hX : 0 < X) :
    Direction2.Capacity X (Direction2.densityWeight v)
      ((8729 / 10 : ℝ) / exp ((113 / 125 : ℝ) * log X)) := by
  have h := c.cap hX
  refine ⟨h.root, ?_, h.step⟩
  intro x _ hx
  have hx' : 0 < x := by omega
  have hh : (Direction2.raw v x : ℝ) ≤ Direction2.hRatio * Direction2.raw v 5 := by
    exact_mod_cast c.bound x
  have hs := crossing_new hx' hX hx
  have hv : 0 < (Direction2.raw v 5 : ℝ) := Nat.cast_pos.mpr c.tip
  have hBeq : (8729 / 10 : ℝ) = (Direction2.hRatio : ℝ) * (301 / 20 : ℝ) := by
    unfold Direction2.hRatio
    norm_num
  rw [Direction2.densityWeight, div_le_iff₀ hv, hBeq]
  have he : 0 < Direction2.scaleAt x := exp_pos _
  refine (mul_le_mul hh hs he.le (by positivity)).trans_eq ?_
  ring

private theorem spend_new {X : ℕ} (hx : X = 3 ^ 10873) : log X ≤ 11946 := by
  rw [hx, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [log_three_lt_d9]

private theorem total_shift_pow :
    (29050112 : ℕ) ^ 20 ≤ (15240 : ℕ) ^ 20 * 2 ^ 218 := by decide +kernel

private theorem total_new {X : ℕ} (hx : X = 3 ^ 10873) :
    ((29050112 : ℝ) / 15240) * (2 : ℝ) ^ 15568
      ≤ exp ((113 / 125 : ℝ) * log X) := by
  have hc : (29050112 : ℝ) ^ (20 : ℕ) ≤
      (15240 : ℝ) ^ (20 : ℕ) * (2 : ℝ) ^ (218 : ℕ) := by
    exact_mod_cast total_shift_pow
  have h := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at h
  push_cast at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_exp, hx, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  push_cast
  linarith only [h, log_two_lt_d9, log_three_gt_d9]

private theorem ratio_new {a b c : ℝ}
    (ht : ((29050112 : ℝ) / 15240) * a ≤ b)
    (hr : 254 / 256 * b ≤ (8729 / 10 : ℝ) * c) :
    (13 : ℝ) * a ≤ (6 : ℝ) * c := by
  have hB : (29050112 : ℝ) / 15240 =
      (256 / 254 : ℝ) * (8729 / 10 : ℝ) * (13 / 6 : ℝ) := by norm_num
  rw [hB] at ht
  linarith only [ht, hr]

private theorem headcount_new {X c : ℕ} (hx : X = 3 ^ 10873)
    (h : 254 / 256 ≤ (8729 / 10 : ℝ) / exp ((113 / 125 : ℝ) * log X) * (c : ℝ)) :
    13 * 2 ^ 15568 ≤ 6 * c := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (exp_pos _)] at h
  have hr := ratio_new (total_new hx) h
  exact_mod_cast hr

theorem leaves_new (h : Direction2.PrincipalTable) :
    ∃ A : Finset ℕ, 13 * 2 ^ 15568 ≤ 6 * A.card ∧
      (∀ x ∈ A, Leaf x ∧ x % 3 = 2) ∧ Separated A := by
  obtain ⟨v, hv⟩ := h
  have hx : 5 < 3 ^ 10873 := by decide +kernel
  obtain ⟨A, ha, hb, hc⟩ :=
    cut_new (capacity_new hv (Nat.zero_lt_of_lt hx)) hx (spend_new rfl)
  refine ⟨A, headcount_new (c := A.card) rfl hc, ?_, hb⟩
  intro x hxA
  obtain ⟨hx1, hx2, hx3, htrace⟩ := ha x hxA
  exact ⟨⟨hx1, hx2, by omega, htrace⟩, hx3⟩

open Classical in
theorem discard_new {F A : Finset ℕ} {q R C : ℕ} (hq : 0 < q)
    (h : ∀ x ∈ A, x < 3 ^ (q + R) ∧ x % 3 = 2) :
    A.card ≤ #{x ∈ A | Direction2.Sweep.Routed F q R C x} +
      Direction2.Sweep.bad F q R C 2 := by
  let G := {x ∈ A | Direction2.Sweep.Routed F q R C x}
  let D := {u ∈ range (3 ^ (q + R - 1)) | ¬ Direction2.Sweep.Routed F q R C (2 + 3 * u)}
  have hsub : A ⊆ G ∪ D.image (fun u => 2 + 3 * u) := by
    intro x hx
    by_cases hr : Direction2.Sweep.Routed F q R C x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hr⟩)
    obtain ⟨hb, hd⟩ := h x hx
    have he : x = 2 + 3 * (x / 3) := by omega
    have hp : 3 ^ (q + R) = 3 * 3 ^ (q + R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q + R), pow_succ']
    rw [hp] at hb
    refine mem_union_right _ (mem_image.mpr
      ⟨x / 3, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he.symm⟩)
    rwa [← he]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

private theorem one_class_new {a b d e m l D : ℕ} (hd : 0 < d) (he : 0 < e)
    (heq : 65536 = d * e) (h : a ^ 65536 * 2 ^ D ≤ b ^ 65536)
    (ht : (6 * b) ^ d ≤ 7 ^ d * 2 ^ m) (hl : m * e ≤ l * 65536 + D) :
    6 * a ≤ 7 * 2 ^ l := by
  rw [heq] at h hl
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos hd he).ne').mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  calc
    _ = 6 ^ (d * e) * (a ^ (d * e) * 2 ^ D) := by rw [mul_pow, mul_assoc]
    _ ≤ 6 ^ (d * e) * b ^ (d * e) := Nat.mul_le_mul_left _ h
    _ = ((6 * b) ^ d) ^ e := by rw [← mul_pow, pow_mul]
    _ ≤ (7 ^ d * 2 ^ m) ^ e := Nat.pow_le_pow_left ht _
    _ = 7 ^ (d * e) * 2 ^ (m * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 7 ^ (d * e) * 2 ^ (l * (d * e) + D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)
    _ = _ := by rw [mul_pow (7 : ℕ), ← pow_mul (2 : ℕ), mul_assoc, pow_add]

private theorem price_new :
    (6 * (3 : ℕ) ^ (10873 - 1)) ^ 16 ≤ 7 ^ 16 * 2 ^ 275704 := by
  decide +kernel

private theorem class_limit_new {F : Finset ℕ} {q R C D L : ℕ}
    (h : Direction2.Sweep.Deficit F q R C D)
    (ht : q + R = 10873) (hl : 275704 * 4096 ≤ L * 65536 + D) :
    6 * Direction2.Sweep.bad F q R C 2 ≤ 7 * 2 ^ L := by
  have hh := h 2 (.inr rfl)
  rw [show q + R - 1 = 10873 - 1 by omega] at hh
  exact one_class_new (d := 16) (e := 4096) (m := 275704) (b := 3 ^ (10873 - 1))
    (by decide) (by decide) (by decide) hh price_new hl

private theorem survive_new {a b t u : ℕ}
    (ha : 13 * t ≤ 6 * a) (hu : 6 * u ≤ 7 * t)
    (hb : a ≤ b + u) : t ≤ b := by omega

open Classical in
theorem survivors_new {F A : Finset ℕ} {C : ℕ}
    (h : Direction2.Sweep.Deficit F 2400 8473 C 109100695)
    (ha : 13 * 2 ^ 15568 ≤ 6 * A.card)
    (hm : ∀ x ∈ A, Leaf x ∧ x % 3 = 2) :
    2 ^ 15568 ≤ #{x ∈ A | Direction2.Sweep.Routed F 2400 8473 C x} := by
  exact survive_new ha (class_limit_new h (by decide) (by decide))
    (discard_new (F := F) (R := 8473) (C := C) (by decide : 0 < 2400) fun x hx =>
      ⟨by rw [show 2400 + 8473 = 10873 by decide]; exact (hm x hx).1.1, (hm x hx).2⟩)

-- --- Kernel-verified Height / Range / Sprout / Decimal-Digit Certificates ---

theorem height_lo_new : 2 ^ (17231 + 2) ≤ 3 ^ 10873 := by
  decide +kernel

theorem timed_budget_new :
    (70500 : ℚ) + 416 / 1000 * (1 + 602024 + 8473) ≤
      861 / 1000 * (422192 + 17231 - 2 * 8473) := by
  norm_num

theorem count_large_budget_new : 422192 + 3804 + 266 ≤ 410694 + 15568 := by
  decide

theorem sprout_budget_new : 12 * (399922 + 422192 + 3804) + 320 ≤ 25 * 410694 := by
  decide

theorem denominator_new :
    10 ^ (123632 - 1) < (2 : ℕ) ^ 410694 ∧ (2 : ℕ) ^ 410694 < 10 ^ 123632 := by
  decide +kernel

open Classical in
/-- End-to-end structural witness combining `PrincipalTable`, `SweepLaw`, and `Deficit`. -/
theorem final_density_certificate {F : Finset ℕ} {longPoly : Prop}
    (htree : Direction2.PrincipalTable)
    (hlaw : Direction2.Sweep.SweepLaw F longPoly) (hlong : longPoly)
    (h0 : Direction2.Sweep.Deficit F 2400 2402 313304 26083328) :
    ∃ B : Finset ℕ, 2 ^ 15568 ≤ B.card ∧ Separated B ∧
      (∀ x ∈ B, Leaf x ∧ Direction2.Sweep.Routed F 2400 8473 422192 x) ∧
      422192 + 3804 + 266 ≤ 410694 + 15568 ∧
      12 * (399922 + 422192 + 3804) + 320 ≤ 25 * 410694 := by
  have hr := Direction2.Sweep.terminal_new hlaw hlong h0
  obtain ⟨A, ha, hm, hs⟩ := leaves_new htree
  let B := {x ∈ A | Direction2.Sweep.Routed F 2400 8473 422192 x}
  have sub : B ⊆ A := filter_subset _ _
  refine ⟨B, survivors_new hr ha hm, ?_, ?_, count_large_budget_new, sprout_budget_new⟩
  · intro x hx y hy z i j hi hj
    exact hs x (sub hx) y (sub hy) z i j hi hj
  · intro x hx
    exact ⟨(hm x (sub hx)).1, (mem_filter.mp hx).2⟩

end Direction2.Finish
