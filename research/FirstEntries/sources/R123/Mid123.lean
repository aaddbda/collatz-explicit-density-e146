module
public import Date122
public import Level.Count.Comparison.Mid
/- Adapted from Rahil Banthia, collatz-density-local 11411b5 (Apache-2.0).
   Isolated clock threshold experiment. Source selection in mid.py. -/
@[expose] public section

-- MidBook

namespace CollatzLocal.Narrow.Mid123
open CollatzLocal.Narrow.Mid

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t K i j : ℕ} {u v w : BWord}

def live (A : Finset BWord) (N t : ℕ) (w : BWord) : Prop :=
  ∀ i ≤ 256, ∀ u ∈ family A i, u <+: w → Yv u < clockLevel N t - 68

open Classical in
noncomputable def stop (A : Finset BWord) (α : BWord → ℝ) (N t : ℕ) (w : BWord) : ℝ :=
  if live A N t w then extendWeight A α w else 0

theorem live.prefix (h : live A N t w) (hp : u <+: w) : live A N t u :=
  fun i hi z hz hzu => h i hi z hz (hzu.trans hp)

private theorem prefix_eq (hp : BPrefixFree A) (hu : u ∈ A) (hv : v ∈ A)
    (hu' : u <+: w) (hv' : v <+: w) : u = v := by
  rcases List.prefix_or_prefix_of_prefix hu' hv' with h | h
  · exact hp _ hu _ hv h
  exact (hp _ hv _ hu h).symm

private theorem at_head (hA : Seed A) (hj : j ≤ 256) (hij : j ≤ i)
    (hu : u ∈ family A j) (hw : w ∈ family A i) (hp : w <+: u) : w = u := by
  obtain ⟨a,ha,ha'⟩ := family_head hA hij hw
  have he := prefix_eq (family_prefix hA hj) ha hu (ha'.trans hp) (List.prefix_refl _)
  subst a
  exact hp.eq_of_length (le_antisymm hp.length_le ha'.length_le)

theorem stop_seed (hA : Seed A) (hL : 322071 ≤ clockLevel N t) (α : BWord → ℝ)
    (u : BWord) (hu : u ∈ A) : stop A α N t u = α u := by
  have hh : live A N t u := by
    intro i _ w hw hp
    have hu₀ : u ∈ family A 0 := by rwa [family]
    rw [at_head hA (by decide : 0 ≤ 256) (Nat.zero_le i) hu₀ hw hp, Yv]
    have hlen : (u.length : ℝ) ≤ 4223 := by exact_mod_cast (hA u hu).2.2.2.1
    linarith only [hL, hlen, mul_nonneg (Nat.cast_nonneg (ones u)) (zero_lt_one.trans one_lt_L3).le]
  rw [stop, ite_eq_left hh, extendWeight_eq hA α hu (List.prefix_refl _)]

theorem live_child (hA : Seed A) (hj : j < 256)
    (hu : u ∈ family A j) (hv : v ∈ block j u.length)
    (hl : live A N t u) (hy : Yv (u ++ v) < clockLevel N t - 68) :
    live A N t (u ++ v) := by
  intro i hi w hw hp
  rcases lt_or_ge i (j+1) with h|h
  · obtain ⟨z,hz,hz'⟩ := family_head hA (Nat.le_of_lt_succ h) hu
    have he := prefix_eq (family_prefix hA hi) hw hz hp (hz'.trans (List.prefix_append _ _))
    rw [he]
    exact hl i hi z hz hz'
  have hm : u ++ v ∈ family A (j+1) := mem_family.mpr ⟨_,hu,_,hv,rfl⟩
  rw [at_head hA hj h hm hw hp]
  exact hy

theorem stop_weighted (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (N t : ℕ) : Weighted A (stop A α N t) := by
  intro j hj u hu
  rw [stop]
  split
  · exact extendWeight_weighted hA hα j hj u hu
  exact ⟨le_rfl,zero_le_one⟩

theorem stop_decreasing (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (N t : ℕ) : Decreasing A (stop A α N t) := by
  intro j hj u hu v hv
  by_cases h : live A N t (u ++ v)
  · rw [stop, ite_eq_left h, stop, ite_eq_left (h.prefix (List.prefix_append _ _)),
      extendWeight_inherited hA α j hj u hu v hv]
  rw [stop, ite_eq_right h]
  exact (stop_weighted hA hα N t j hj.le u hu).1

theorem dropped (hA : Seed A) (hj : j < 256) (hu : u ∈ family A j)
    (hv : v ∈ block j u.length) (hd : stop A α N t (u ++ v) ≠ stop A α N t u) :
    Yv u < clockLevel N t - 68 ∧ clockLevel N t - 68 ≤ Yv (u ++ v) := by
  have hl : live A N t u := by
    by_contra bad
    have hn : ¬ live A N t (u ++ v) := fun h => bad (h.prefix (List.prefix_append _ _))
    exact hd (by rw [stop, ite_eq_right hn, stop, ite_eq_right bad])
  refine ⟨hl j hj.le u hu (List.prefix_refl _), ?_⟩
  by_contra! bad
  apply hd
  rw [stop, ite_eq_left (live_child hA hj hu hv hl bad), stop, ite_eq_left hl,
    extendWeight_inherited hA α j hj u hu v hv]

end CollatzLocal.Narrow.Mid123

-- MidPad

namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

namespace Mid123

variable {x : ℤ} {N t k : ℕ} {u : BWord}

theorem source_unit (hk : 0 < k) (h : 0 < refDensity k (x : ResidueGroup k)) :
    ¬ (3 : ℤ) ∣ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rintro ⟨c, rfl⟩
  have no (a : ℕ) (z : ResidueGroup m) :
      refStep m a z ≠ ((3 * c : ℤ) : ResidueGroup (m+1)) := by
    intro he
    rw [refStep_eq] at he
    have he' := congrArg (fun y => (2 : ResidueGroup (m+1)) ^ a * y) he
    rw [mul_left_comm, two_pow_mul_inv_two_pow, mul_one] at he'
    have hh := congrArg (residueReduction (show 1 ≤ m+1 by omega)) he'
    have hz : (3 : ResidueGroup 1) = 0 := by decide
    push_cast at hh
    simp only [map_add, map_mul, map_ofNat, map_one, hz, zero_mul, zero_add, mul_zero] at hh
    exact (by decide : (1 : ResidueGroup 1) ≠ 0) hh
  have hz : refLaw (m+1) ((3*c : ℤ) : ResidueGroup (m+1)) = 0 := by
    rw [refLaw_succ_apply]
    push_cast at no
    simp [no]
  rw [refDensity, hz] at h
  simp at h

private theorem pad_residue (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ 6 ∧ (9 : ℤ) ∣ x - 2 ^ b - 3 := by
  have h : (9 : ℤ) ∣ x - 2 - 3 ∨ (9 : ℤ) ∣ x - 4 - 3 ∨
      (9 : ℤ) ∣ x - 8 - 3 ∨ (9 : ℤ) ∣ x - 16 - 3 ∨
      (9 : ℤ) ∣ x - 32 - 3 ∨ (9 : ℤ) ∣ x - 64 - 3 := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨1, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨2, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨3, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨4, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨5, by decide, by decide, by norm_num; exact h⟩
  · exact ⟨6, by decide, by decide, by norm_num; exact h⟩

private def gap (a : ℕ) : BWord := List.replicate (a-1) false ++ [true]

private theorem gap_length {a : ℕ} (ha : 1 ≤ a) : (gap a).length = a := by
  simp only [gap, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem gap_ones (a : ℕ) : ones (gap a) = 1 := by
  simp [gap, ones, List.count_replicate]

private theorem gap_src {a : ℕ} (ha : 1 ≤ a) (y : ℚ) :
    bsrc (gap a) y = (2 ^ a * y - 1) / 3 := by
  have h (b : ℕ) (z : ℚ) : bsrc (List.replicate b false) z = 2 ^ b * z := by
    induction b generalizing z with
    | zero => simp [bsrc]
    | succ b ih =>
      rw [List.replicate_succ]
      change bsrc (List.replicate b false) (2*z) = _
      rw [ih, pow_succ]
      ring
  rw [gap, bsrc_append, h]
  change (2 * (2 ^ (a - 1) * y) - 1) / 3 = _
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]

theorem pad_exists (hx : ¬ (3 : ℤ) ∣ x) {g : ℕ} (hg : 7 ≤ g) :
    ∃ v : BWord, v.length = g ∧ ones v = 2 ∧ v.getLast? = some true ∧ BValid x v := by
  have hmul : ¬ (3 : ℤ) ∣ 2 ^ g * x := by
    clear hg
    induction g with
    | zero => simpa using hx
    | succ g ih =>
      rw [pow_succ', mul_assoc]
      omega
  obtain ⟨b, hb, hb', z, hz⟩ := pad_residue hmul
  let a := g-b
  have ha : 1 ≤ a := by unfold a; omega
  have hab : b + a = g := by unfold a; omega
  refine ⟨gap a ++ gap b, ?_, ?_, ?_, bvalid_iff_exists_int.mpr ⟨z, ?_⟩⟩
  · rw [List.length_append, gap_length ha, gap_length hb, add_comm, hab]
  · rw [ones_append, gap_ones, gap_ones]
  · exact List.getLast?_eq_some_iff.mpr ⟨gap a ++ List.replicate (b-1) false,
      by rw [List.append_assoc]; rfl⟩
  rw [bsrc_append, gap_src ha, gap_src hb]
  have hz' : (2 : ℚ) ^ g * x - 2 ^ b - 3 = 9 * z := by exact_mod_cast hz
  rw [← hab, pow_add] at hz'
  linear_combination hz' / 9

/-- A crossing has at least four units of height left for the adjustment. -/
structure Crossing (N t : ℕ) (u : BWord) : Prop where
  valid : BValid (t : ℚ) u
  unit : ¬ (3 : ℤ) ∣ (bsrc u t).num
  offset : (boff u : ℝ) ≤ 0.95
  lower : clockLevel N t - 68 ≤ Yv u
  upper : Yv u ≤ clockLevel N t - 4
  cost : 2 * (ones u : ℝ) - u.length ≤ 70495

theorem Crossing.pad (h : Crossing N t u) (hL : 322071 ≤ clockLevel N t) :
    ∃ w : BWord, u <+: w ∧ ClockWord N t w ∧
      2 * (ones w : ℝ) - w.length ≤ 70499 ∧
      (bwt u : ℝ) ≤ 2 ^ 70 * (bwt w : ℝ) := by
  let g := ⌈clockLevel N t - Yv u + 2 * L3⌉₊
  have h₁ : clockLevel N t - Yv u + 2 * L3 ≤ g := Nat.le_ceil _
  have h₂ : (g : ℝ) < clockLevel N t - Yv u + 2 * L3 + 1 :=
    Nat.ceil_lt_add_one (by linarith only [h.upper, one_lt_L3])
  have hg : 7 ≤ g := by
    exact_mod_cast (by linarith only [h₁, h.upper, one_lt_L3, clockGamma_bounds.2,
      show clockGamma = 2-L3 from rfl] : (7 : ℝ) ≤ g)
  have hg' : g ≤ 73 := by
    exact_mod_cast (by linarith only [h₂, h.lower, L3_lt_two] : (g : ℝ) ≤ 73)
  obtain ⟨v,hv,hc,hl,ha⟩ := pad_exists h.unit hg
  refine ⟨u ++ v, List.prefix_append _ _, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [show ((bsrc u t).num : ℚ) = bsrc u t from (Rat.den_eq_one_iff _).mp h.valid] at ha
    simpa using (bvalid_append_iff (n := (t : ℤ)) (u := u) (v := v)).mpr
      ⟨by simpa using h.valid, by simpa using ha⟩
  · rwa [List.getLast?_append_of_ne_nil _ (by intro hv0; simp [hv0] at hl)]
  · have hw : (bwt u : ℝ) * 2 ^ (100 : ℕ) ≤ 1 := by
      rw [← clock_weight_identity u]
      apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr (bwt_pos _).le)
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith only [h.lower, hL]
    have hb : (boff v : ℝ) ≤ 2 ^ (73 : ℕ) := by
      have hh := Rat.cast_le (K := ℝ) |>.mpr (boff_le v)
      push_cast at hh
      rw [hv] at hh
      exact hh.trans ((sub_le_self _ zero_le_one).trans
        ((pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3/2)
          (by norm_num : (3:ℝ)/2 ≤ 2) g).trans (pow_le_pow_right₀ (by norm_num) hg')))
    rw [boff_append, Rat.cast_add, Rat.cast_mul]
    linarith only [h.offset, hw, mul_le_mul_of_nonneg_left hb
      (Rat.cast_nonneg.mpr (bwt_pos u).le)]
  · rw [Yv_append, show Yv v = v.length - (ones v : ℝ) * L3 from rfl, hv, hc]
    push_cast
    linarith only [h₁]
  · rw [Yv_append, show Yv v = v.length - (ones v : ℝ) * L3 from rfl, hv, hc]
    push_cast
    linarith only [h₂]
  · rw [ones_append, List.length_append, hc]
    push_cast
    linarith only [h.cost, Nat.cast_nonneg (α := ℝ) v.length]
  · rw [bwt_append, Rat.cast_mul, mul_left_comm]
    refine le_mul_of_one_le_right (Rat.cast_nonneg.mpr (bwt_pos u).le) ?_
    unfold bwt
    rw [hc, hv]
    push_cast
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hg').trans (by norm_num)

open Classical in
noncomputable def saved (N t : ℕ) (w : BWord) : ℝ :=
  if Crossing N t w then (bwt w : ℝ) else 0

theorem saved_nonneg (N t : ℕ) (w : BWord) : 0 ≤ saved N t w := by
  unfold saved
  split
  · exact Rat.cast_nonneg.mpr (bwt_pos _).le
  exact le_rfl

/- The extensions stay distinct because their original prefixes are disjoint. -/
open Classical in
theorem saved_bound (hN : 0 < N) (ht : 0 < t) (hL : 322071 ≤ clockLevel N t)
    (bad : ¬ VisitPack N t) {V : Finset BWord} (hp : BPrefixFree V) :
    (∑ w ∈ V, saved N t w) ≤ 2 ^ 70 * (3 / 2 ^ 266) := by
  let A := V.filter (Crossing N t)
  have he : ∀ u ∈ A, ∃ w : BWord, u <+: w ∧ ClockWord N t w ∧
      2 * (ones w : ℝ) - w.length ≤ 70499 ∧
      (bwt u : ℝ) ≤ 2 ^ 70 * (bwt w : ℝ) :=
    fun _ hu => Crossing.pad (mem_filter.mp hu).2 hL
  choose! f hf using he
  have hi : Set.InjOn f (A : Set BWord) := by
    intro a ha b hb hab
    have hu := (hf a ha).1
    have hv := (hf b hb).1
    rw [hab] at hu
    rcases List.prefix_or_prefix_of_prefix hu hv with h|h
    · exact hp a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 h
    exact (hp b (mem_filter.mp hb).1 a (mem_filter.mp ha).1 h).symm
  have hm : (∑ w ∈ A.image f, (bwt w : ℝ)) ≤ 3 / 2 ^ 266 := by
    by_contra! h
    apply bad
    refine ⟨_, h.le, ?_⟩
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨_,hc,hx,_⟩ := hf u hu
    obtain ⟨hl,hh⟩ := hc.weights hN ht
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    exact ⟨hc.valid,hc.last,hc.offset,by linarith only [ht',hl],by linarith only [ht',hh],hx⟩
  rw [sum_image hi] at hm
  unfold saved
  rw [← sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 ^ 70))
  rw [mul_sum]
  exact sum_le_sum fun u hu => (hf u hu).2.2.2

end Mid123
end CollatzLocal.Narrow

-- MidRate

namespace CollatzLocal.Narrow.Mid123
open CollatzLocal.Narrow.Mid

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {N t d h q D : ℕ} {u w : BWord} {U : Finset BWord} {I : Finset ℕ}

noncomputable def level (N t d S : ℕ) : ℝ :=
  clockLevel N t - 68 - ((S : ℝ) - (d : ℝ) * L3)

noncomputable def hit (N t d D h q : ℕ) (u : BWord) : Finset BWord :=
  tips (level N t d u.length) D h q

theorem level_eq (N t : ℕ) (hu : ones u = d) :
    level N t d u.length = clockLevel N t - 68 - Yv u := by
  rw [level, Yv, hu]

theorem prefix_hit (hp : BPrefixFree U) (N t d D h q : ℕ) :
    BPrefixFree (U.biUnion fun u => (hit N t d D h q u).image fun w => u ++ w) := by
  intro a ha b hb hab
  obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp ha
  obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv'
  have he : u = v := by
    rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hab)
        (List.prefix_append v z) with ht|ht
    · exact hp _ hu _ hv ht
    exact (hp _ hv _ hu ht).symm
  subst v
  have hwz : w <+: z := by
    obtain ⟨a,ha⟩ := hab
    rw [List.append_assoc] at ha
    exact ⟨a,List.append_cancel_left ha⟩
  exact congrArg (u ++ ·) (tips_free (level N t d u.length) D h q w hw z hz hwz)

/-- A terminal first crossing with a nonzero, nonexceptional continuation
has an integral unit source and can be padded. -/
private theorem can_pad (hu : ones u = d) (hw : w ∈ hit N t d D h q u)
    (hoff : (boff (u ++ w) : ℝ) ≤ 0.95)
    (hbudget : clockGamma * ((d : ℝ) + h) ≤ clockLevel N t + 70382)
    (h1 : ovs w (level N t d u.length) ≤ 64)
    (h2 : 0 < credit t (q - ones w) (u ++ w)) : Crossing N t (u ++ w) := by
  obtain ⟨_,hf,hc,hl⟩ := mem_tips.mp hw
  have hq : ones w < q := hl.resolve_right (not_lt.mpr h1)
  have hv : BValid (t : ℚ) (u ++ w) := by
    by_contra hn
    simp [credit, rawTerm, hn] at h2
  have hρ : 0 < refDensity (q - ones w)
      ((bsrc (u ++ w) t).num : ResidueGroup (q - ones w)) :=
    pos_of_mul_pos_right h2 (rawTerm_nonneg _ _)
  have hlo := hf.2.1
  rw [level_eq N t hu] at hlo
  rw [ovs, level_eq N t hu] at h1
  have hy : clockLevel N t - 68 ≤ Yv (u ++ w) := by
    rw [Yv_append]
    linarith only [hlo]
  refine ⟨hv, source_unit (by omega) hρ, hoff, hy, ?_, ?_⟩
  · rw [Yv_append]
    linarith only [h1]
  have hl' : (ones (u ++ w) : ℝ) ≤ (d : ℝ) + h := by
    exact_mod_cast (show ones (u ++ w) ≤ d + h by rw [ones_append, hu]; omega)
  have hm := (mul_le_mul_of_nonneg_left hl' clockGamma_pos.le).trans hbudget
  unfold clockGamma at hm
  unfold Yv at hy
  linarith only [hm,hy]

private theorem split_credit (hh : h ≤ q)
    (hu : ones u = d) (hw : w ∈ hit N t d D h q u)
    (hoff : (boff (u ++ w) : ℝ) ≤ 0.95)
    (hbudget : clockGamma * ((d : ℝ) + h) ≤ clockLevel N t + 70382) :
    credit t (q - ones w) (u ++ w) ≤ 2 ^ 110 * saved N t (u ++ w) +
      rawTerm t u * bT q (q - ones w) w (fee (level N t d u.length) q w)
        ((bsrc u t).num : ResidueGroup q) := by
  have hq := (mem_tips.mp hw).2.2.1.trans hh
  rw [← transfer_raw (by omega)]
  have hs : 0 ≤ 2 ^ 110 * saved N t (u ++ w) :=
    mul_nonneg (by positivity) (saved_nonneg _ _ _)
  have hr := rawTerm_nonneg (t : ℚ) (u ++ w)
  have hfee : 0 ≤ rawTerm t (u ++ w) *
      fee (level N t d u.length) q w ((bsrc (u ++ w) t).num : ResidueGroup (q - ones w)) := by
    apply mul_nonneg hr
    unfold fee
    split
    · exact refDensity_nonneg _ _
    positivity
  rcases le_or_gt (credit t (q - ones w) (u ++ w)) 0 with hz|hz
  · exact hz.trans (add_nonneg hs hfee)
  by_cases hbig : 64 < ovs w (level N t d u.length)
  · rw [fee, ite_eq_left hbig]
    exact le_add_of_nonneg_left hs
  let r := refDensity (q - ones w) ((bsrc (u ++ w) t).num : ResidueGroup (q - ones w))
  rcases le_or_gt r (2 ^ 110) with hsmall|hlarge
  · have hp := can_pad hu hw hoff hbudget (not_lt.mp hbig) hz
    refine le_trans ?_ (le_add_of_nonneg_right hfee)
    rw [saved, ite_eq_left hp, mul_comm (2 ^ 110 : ℝ)]
    have he : rawTerm t (u ++ w) = (bwt (u ++ w) : ℝ) := ite_eq_left hp.valid
    rw [← he]
    exact mul_le_mul_of_nonneg_left hsmall hr
  refine le_trans ?_ (le_add_of_nonneg_left hs)
  rw [fee, ite_eq_right hbig]
  refine mul_le_mul_of_nonneg_left ?_ hr
  change r ≤ r ^ 2 / 2 ^ 110
  rw [le_div_iff₀ (by positivity), sq]
  exact mul_le_mul_of_nonneg_left hlarge.le (refDensity_nonneg _ _)

private theorem tax_all
    (hE : ∀ m ≤ q, residueAvg m (fun y => refDensity m y ^ 2) ≤ 2 ^ 66)
    (hh : h ≤ q)
    (hu : ∀ u ∈ U, ones u = d ∧ u.length ∈ I ∧ Yv u < clockLevel N t - 68)
    (hI : I.card ≤ 2 ^ 23)
    (hs : ∀ S ∈ I, Spaced q (1 / (3 * 2 ^ 65)) t (U.filter fun u => u.length = S)) :
    (3 * 2 ^ 65) * (∑ u ∈ U, rawTerm t u *
      tax (level N t d u.length) q (hit N t d D h q u)
        ((bsrc u t).num : ResidueGroup q)) ≤ 1 / 2 ^ 20 := by
  rw [← sum_fiberwise_of_maps_to (s := U) (t := I) (g := List.length)
    (fun u h => (hu _ h).2.1), mul_sum]
  calc
    _ ≤ ∑ _S ∈ I, ((1 : ℝ) / 2 ^ 64 + 1 / 2 ^ 44) := by
      refine sum_le_sum fun S hS => ?_
      rcases (U.filter fun u => u.length = S).eq_empty_or_nonempty with he|⟨u,hmem⟩
      · rw [he,sum_empty,mul_zero]
        positivity
      have hm : u ∈ U := (mem_filter.mp hmem).1
      have he : u.length = S := (mem_filter.mp hmem).2
      subst S
      have hl : 0 < level N t d u.length := by
        rw [level_eq N t (hu _ hm).1]
        exact sub_pos.mpr (hu _ hm).2.2
      have hw (w : BWord) (hw : w ∈ hit N t d D h q u) : IsFP (level N t d u.length) w ∧
          ones w ≤ q := ⟨(mem_tips.mp hw).2.1,(mem_tips.mp hw).2.2.1.trans hh⟩
      refine le_trans ?_ (slice_tax hE hl hw (hs u.length hS))
      apply le_of_eq
      apply congrArg ((3 * 2 ^ 65 : ℝ) * ·)
      refine sum_congr rfl fun a ha => ?_
      unfold hit
      rw [(mem_filter.mp ha).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hc : (I.card : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hI
      linarith only [hc]

theorem hit_bound (hN : 0 < N) (ht : 0 < t) (hL : 322071 ≤ clockLevel N t)
    (bad : ¬ VisitPack N t)
    (hE : ∀ m ≤ q, residueAvg m (fun y => refDensity m y ^ 2) ≤ 2 ^ 66)
    (hh : h ≤ q) (hbudget : clockGamma * ((d : ℝ) + h) ≤ clockLevel N t + 70382)
    (hp : BPrefixFree U)
    (hu : ∀ u ∈ U, ones u = d ∧ u.length ∈ I ∧ Yv u < clockLevel N t - 68)
    (hoff : ∀ u ∈ U, ∀ w : BWord, ones w ≤ h → (boff (u ++ w) : ℝ) ≤ 0.95)
    (hI : I.card ≤ 2 ^ 23)
    (hs : ∀ S ∈ I, Spaced q (1 / (3 * 2 ^ 65)) t (U.filter fun u => u.length = S)) :
    (3 * 2 ^ 65) * (∑ u ∈ U, ∑ w ∈ hit N t d D h q u,
      credit t (q - ones w) (u ++ w)) ≤ 0.00001 := by
  have hm := saved_bound hN ht hL bad (prefix_hit hp N t d D h q)
  rw [seed_prefix_sum hp] at hm
  have hx := tax_all (D := D) hE hh hu hI hs
  have hs' (u : BWord) (hu' : u ∈ U) :
      (∑ w ∈ hit N t d D h q u, credit t (q - ones w) (u ++ w)) ≤
      2 ^ 110 * (∑ w ∈ hit N t d D h q u, saved N t (u ++ w)) +
      rawTerm t u * tax (level N t d u.length) q (hit N t d D h q u)
        ((bsrc u t).num : ResidueGroup q) := by
    rw [tax,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun w hw => split_credit hh (hu _ hu').1 hw
      (hoff _ hu' w (mem_tips.mp hw).2.2.1) hbudget
  have hb := sum_le_sum hs'
  rw [sum_add_distrib,← mul_sum] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 3 * 2 ^ 65)).trans ?_
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 ^ 110))
    (by positivity : (0 : ℝ) ≤ 3 * 2 ^ 65)) hx).trans ?_
  rw [show 266 = 133 + 133 by decide, pow_add]
  norm_num

end CollatzLocal.Narrow.Mid123

-- MidFrame

namespace CollatzLocal.Narrow.Mid123
open CollatzLocal.Narrow.Mid

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t K i j D h q : ℕ} {u v w : BWord}

structure Input (A : Finset BWord) (N t : ℕ) : Prop where
  seed : Seed A
  Npos : 0 < N
  tpos : 0 < t
  lower : 322071 ≤ clockLevel N t
  fail : ¬ VisitPack N t
  strip : ∀ j ≤ 256, ∀ u ∈ family A j, 59 / 64 ≤ (boff u : ℝ) ∧
    (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 78

theorem Input.off (a : Input A N t) (hj : j < 253) (hu : u ∈ family A j)
    (hw : ones w ≤ nextQ j) : (boff (u ++ w) : ℝ) ≤ 0.95 := by
  obtain ⟨ho,_,hs⟩ := family_shape a.seed (by omega) hu
  have hb : (boff w : ℝ) ≤ 3 ^ ones w :=
    ((boff_count_bound w).trans (sub_le_self _ zero_le_one)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hp : (bwt u : ℝ) * (boff w : ℝ) ≤ 1 / 2 ^ 77 := by
    refine (mul_le_mul_of_nonneg_left hb (Rat.cast_nonneg.mpr (bwt_pos _).le)).trans ?_
    rw [mul_comm, bwt, ho]
    push_cast
    rw [← mul_div_assoc, ← pow_add]
    exact packing (by omega) hw hs
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  linarith only [hp,(a.strip j (by omega) u hu).2]

theorem Input.stage (a : Input A N t) (hj : j < 253) (hh : h ≤ q) (hq : q ≤ nextQ j)
    (hb : clockGamma * ((d j : ℝ) + h) ≤ clockLevel N t + 70382)
    {f : BWord → ℝ}
    (hf : ∀ u ∈ family A j, f u ≤ if Yv u < clockLevel N t - 68 then
      scale * (∑ w ∈ hit N t (d j) D h q u, credit t (q - ones w) (u ++ w)) else 0) :
    (∑ u ∈ family A j, f u) ≤ 0.00001 := by
  let U := (family A j).filter fun u => Yv u < clockLevel N t - 68
  have hq' : q ≤ 400000000 := by
    have htop := d_le (i := j+4) (j := 256) (by omega) (by decide)
    rw [final_date] at htop
    unfold nextQ at hq
    omega
  have hu (u : BWord) (hu : u ∈ U) :
      ones u = d j ∧ u.length ∈ window j ∧ Yv u < clockLevel N t - 68 := by
    obtain ⟨hu,hl⟩ := mem_filter.mp hu
    obtain ⟨ho,_,hs⟩ := family_shape a.seed (by omega) hu
    exact ⟨ho,hs,hl⟩
  have hp : BPrefixFree U :=
    fun u hu v hv => family_prefix a.seed (by omega : j ≤ 256) u
      (mem_filter.mp hu).1 v (mem_filter.mp hv).1
  have hs (S : ℕ) (hS : S ∈ window j) :
      Spaced q (1 / (3 * 2 ^ 65)) t (U.filter fun u => u.length = S) := by
    refine strip_spaced (b := 59 / 64) (a := 1 / 2 ^ 67 + 1 / 2 ^ 78)
      (S := S) (d := d j) a.tpos (by positivity) ?_ ?_
    · intro w hw
      obtain ⟨hm,he⟩ := mem_filter.mp hw
      obtain ⟨hl,hh'⟩ := a.strip j (by omega) w (mem_filter.mp hm).1
      exact ⟨he,(hu _ hm).1,hl,by linarith only [hh']⟩
    linarith only [packing (by omega) hq hS]
  refine (sum_le_sum hf).trans ?_
  rw [← sum_filter, ← mul_sum]
  exact hit_bound a.Npos a.tpos a.lower a.fail (fun _ hm => refDensity_sq (hm.trans hq'))
    hh hb hp hu (fun _ hm _ hw => a.off hj (mem_filter.mp hm).1 (hw.trans (hh.trans hq)))
    (grid_extra (by omega : j < 256)).1 hs

end CollatzLocal.Narrow.Mid123

-- MidStage

namespace CollatzLocal.Narrow.Mid123
open CollatzLocal.Narrow.Mid

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t K i j D h q : ℕ} {u v w : BWord}

private theorem drop_height (a : Input A N t) (hj : j < 253) (hu : u ∈ family A j)
    (hv : v ∈ block j u.length) (hd : stop A α N t (u ++ v) ≠ stop A α N t u) :
    Yv u < clockLevel N t - 68 ∧ level N t (d j) u.length ≤ Yv v := by
  have he := (family_shape a.seed (by omega) hu).1
  obtain ⟨hl,hh⟩ := dropped a.seed (by omega) hu hv hd
  rw [level_eq N t he]
  rw [Yv_append] at hh
  exact ⟨hl, by linarith only [hh]⟩

theorem Input.drop_bound (a : Input A N t) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (hj : j < 253) (hb : clockGamma * d (j + 1) ≤ clockLevel N t + 70382) :
    drops A (stop A α N t) t j ≤ 0.00001 := by
  let β := stop A α N t
  let h := d (j + 1) - d j
  let D := 2 * d (j + 1) + hi (j + 1)
  let q := nextQ j
  have hd : d (j + 1) < d (j + 4) := lt_of_lt_of_le (d_lt (by omega : j + 1 < 259))
    (d_le (show j + 1 + 1 ≤ j + 4 by omega) (by omega))
  have ht := (grid (by omega : j < 256)).lt
  have hh : h < q := by unfold h q nextQ; omega
  have he : q - h = curQ (j + 1) := by
    unfold q h
    rw [next_add (by omega), Nat.add_sub_cancel]
  have hb' : clockGamma * ((d j : ℝ) + h) ≤ clockLevel N t + 70382 := by
    rw [← Nat.cast_add, show d j + h = d (j + 1) by unfold h; omega]
    exact hb
  unfold drops
  refine a.stage (D := D) hj hh.le le_rfl hb' ?_
  intro u hu
  let V := (block j u.length).filter fun v => β (u ++ v) ≠ β u
  let p := fun v => (β u - β (u ++ v)) * scale *
    value t (j + 1) (look (j + 1)) (curQ (j + 1)) (u ++ v)
  have hp : (∑ v ∈ V, p v) = ∑ v ∈ block j u.length, p v := by
    refine sum_subset (filter_subset _ _) ?_
    intro v hv hn
    have hn' : β (u ++ v) = β u := by
      by_contra he'
      exact hn (mem_filter.mpr ⟨hv,he'⟩)
    simp [p,hn']
  change (∑ v ∈ block j u.length, p v) ≤ _
  rw [← hp]
  split
  · have hf (v : BWord) (hv : v ∈ V) :
        v.length ≤ D ∧ ones v = h ∧ v.getLast? = some true ∧ level N t (d j) u.length ≤ Yv v ∧
        (h < q ∨ 64 < ovs v (level N t (d j) u.length)) := by
      obtain ⟨hm,hn⟩ := mem_filter.mp hv
      obtain ⟨ho,hl,hs⟩ := mem_block.mp hm
      exact ⟨(Nat.le_add_left _ _).trans (mem_window.mp hs).2,ho,hl,
        (drop_height a hj hu hm hn).2,.inl hh⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (crossing_le (t := t) (u := u) hh.le hf) scale_pos.le)
    rw [mul_sum,he]
    refine sum_le_sum fun v hv => ?_
    have hm := mem_family.mpr ⟨u,hu,v,(mem_filter.mp hv).1,rfl⟩
    have hβ := stop_weighted a.seed hα N t
    have hx : β u - β (u ++ v) ≤ 1 :=
      (sub_le_self _ (hβ (j + 1) (by omega) _ hm).1).trans (hβ j (by omega) _ hu).2
    have hq' := q_look (by omega : j + 1 ≤ 256)
    have hval := value_le_ref (by have := look_le (j + 1); omega) hq' t (u ++ v)
    exact mul_le_mul (mul_le_of_le_one_left scale_pos.le hx) hval
      (value_nonneg _ _ _ _ _) scale_pos.le
  · rename_i hn
    have hz : V = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact hn (drop_height a hj hu (mem_filter.mp hv).1 (mem_filter.mp hv).2).1
    rw [hz,sum_empty]

theorem Input.book_bound (a : Input A N t) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (hj : j < 253) (hl : d (j + 3) ≤ K) (hK : clockGamma * K ≤ clockLevel N t + 70382) :
    booked A (stop A α N t) t j ≤ 0.00252 := by
  unfold booked
  calc
    _ ≤ ∑ _i ∈ range j, (0.00001 : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hd := (d_le (show i + 1 ≤ j + 3 by omega) (by omega)).trans hl
      exact a.drop_bound hα (by omega) ((mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hd) clockGamma_pos.le).trans hK)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hh : (j : ℝ) ≤ 252 := by exact_mod_cast (by omega : j ≤ 252)
      linarith only [hh]

end CollatzLocal.Narrow.Mid123

-- MidLast

namespace CollatzLocal.Narrow.Mid123
open CollatzLocal.Narrow.Mid

open Finset CollatzPosDens.Level.FixedTime Five Active
open CollatzPosDens (ResidueGroup)

variable {A : Finset BWord} {α : BWord → ℝ} {N t K j : ℕ} {u v : BWord}

private theorem central_tip (hu : ones u = d j) (hk : d j ≤ K)
    (hK : clockLevel N t + 70381 ≤ clockGamma * K)
    (hv : ones v = K - d j ∧ v.getLast? = some true ∧
      2 * K ≤ u.length + v.length + 70380 ∧ u.length + v.length ≤ 2 * K + 170000) :
    v.length ≤ 2 * K + 170000 ∧ ones v = K - d j ∧ v.getLast? = some true ∧
    level N t (d j) u.length ≤ Yv v ∧
    64 < ovs v (level N t (d j) u.length) := by
  obtain ⟨hc,hl,ha,hD⟩ := hv
  refine ⟨(Nat.le_add_left v.length u.length).trans hD,hc,hl,?_⟩
  have he : ones (u ++ v) = K := by rw [ones_append,hu,hc,Nat.add_sub_of_le hk]
  have hh : clockLevel N t + 1 ≤ Yv (u ++ v) := by
    have ha' : 2 * (K : ℝ) ≤ u.length + (v.length : ℝ) + 70380 := by exact_mod_cast ha
    rw [Yv,he,List.length_append,Nat.cast_add]
    unfold clockGamma at hK
    linarith only [ha',hK]
  rw [level_eq N t hu, ovs]
  rw [Yv_append] at hh
  exact ⟨by linarith only [hh], by linarith only [hh]⟩

/-- The enumeration of the duration window only enters via its membership criterion. -/
private theorem window_bound {b : ℝ} (hb : b ≤ 1) (hp : ones u = d j) (hd : d j ≤ K)
    (hK : clockLevel N t + 70381 ≤ clockGamma * K)
    (V : Finset BWord)
    (hV : ∀ v, v ∈ V ↔ ones v = K - d j ∧ v.getLast? = some true ∧
      2 * K ≤ u.length + v.length + 70380 ∧ u.length + v.length ≤ 2 * K + 170000) :
    scale * b * (∑ v ∈ V, rawTerm t (u ++ v)) ≤
      scale * (∑ w ∈ hit N t (d j) (2 * K + 170000) (K - d j) (K - d j) u,
        credit t (K - d j - ones w) (u ++ w)) := by
  have h := crossing_le (u := u) (t := t) (D := 2 * K + 170000)
    (ℓ := level N t (d j) u.length) (le_refl (K - d j)) (W := V) (fun v hv => by
      obtain ⟨hvD,hc,hlast,hy,ho⟩ := central_tip (v := v) hp hd hK ((hV v).mp hv)
      exact ⟨hvD,hc,hlast,hy,.inr ho⟩)
  rw [Nat.sub_self] at h
  have he (v : BWord) : credit t 0 v = rawTerm t v := by
    simp [credit, CollatzPosDens.refDensity]
  simp only [he] at h
  exact mul_le_mul (mul_le_of_le_one_right scale_pos.le hb)
    h (sum_nonneg fun _ _ => rawTerm_nonneg _ _) scale_pos.le

theorem Input.last_bound (a : Input A N t) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (hj : j < 253) (hl : d (j + 3) ≤ K) (hu : K ≤ d (j + 4))
    (hK : clockLevel N t + 70381 ≤ clockGamma * K)
    (hK' : clockGamma * K ≤ clockLevel N t + 70382) :
    (∑ u ∈ family A j, scale * stop A α N t u * rawTerm t u *
      suffixLaw (K - d j) u.length (clockWindow K) ((bsrc u t).num : ResidueGroup (K - d j)))
      ≤ 0.00001 := by
  have hd : d j < K :=
    lt_of_lt_of_le (d_lt (by omega : j < 259))
      ((d_le (show j + 1 ≤ j + 3 by omega) (by omega)).trans hl)
  have hq : K - d j ≤ nextQ j := Nat.sub_le_sub_right hu _
  have hb : clockGamma * ((d j : ℝ) + (K - d j : ℕ)) ≤ clockLevel N t + 70382 := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hd.le]
    exact hK'
  refine a.stage (D := 2 * K + 170000) hj le_rfl hq hb ?_
  intro u hm
  rw [mul_assoc (scale * stop A α N t u), append_window (Nat.sub_pos_of_lt hd)]
  split
  · have hp := (family_shape a.seed (by omega) hm).1
    exact window_bound (stop_weighted a.seed hα N t j (by omega) u hm).2 hp hd.le hK
      (central (K - d j) K u.length) fun v =>
        mem_central (q := K - d j) (K := K) (S := u.length) (v := v)
  · rename_i hn
    have hz : ¬ live A N t u :=
      fun h => hn (h j (by omega) u hm (List.prefix_refl _))
    rw [stop, ite_eq_right hz, mul_zero,zero_mul]

end CollatzLocal.Narrow.Mid123

-- MidBound

namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t : ℕ}

theorem visit123_of_strip (ht : 1 ≤ t) (hL : 322071 ≤ clockLevel N t)
    (hU : clockLevel N t < 149999998) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hm : Mid.Terminal A α t)
    (hs : ∀ j ≤ 256, ∀ u ∈ family A j, 59 / 64 ≤ (boff u : ℝ) ∧
      (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 78) : VisitPack N t := by
  by_contra bad
  have hN : 0 < N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at hL
    norm_num [clockLevel, Real.logb] at hL
  have a : Mid123.Input A N t := ⟨hA,hN,ht,hL,bad,hs⟩
  obtain ⟨j,K,hl,hj,hd,he,hk,hk'⟩ := Mid.date122 hL hU
  have hx := hm _ (Mid123.stop_weighted hA hα N t) (Mid123.stop_decreasing hA hα N t)
    (Mid123.stop_seed hA hL α) j K hl hj hd he
  have hb := hx.trans (add_le_add (a.book_bound hα hj hd hk') (a.last_bound hα hj hd he hk hk'))
  norm_num at hb

end CollatzLocal.Narrow

-- Mid

namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five Active

variable {A : Finset BWord} {α : BWord → ℝ} {N t : ℕ}

theorem visit123 (ht : 1 ≤ t) (hL : 322071 ≤ clockLevel N t)
    (hU : clockLevel N t < 149999998) (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hm : Mid.Terminal A α t) : VisitPack N t :=
  visit123_of_strip ht hL hU hA hα hm fun _ hj _ hu => family_offset hA hj hu

end CollatzLocal.Narrow

#print axioms CollatzLocal.Narrow.visit123
end
