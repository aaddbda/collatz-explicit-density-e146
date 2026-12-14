module
public import Entry130
public import Level.Descent.Landings.Eventual
public import Level.Descent.Base.PassageEscape
import all Level.Descent.Base.PassageEscape
import CollatzPosDens.Maps.CollatzOfInverse
import Mathlib.Order.Preorder.Finite
/- Adapted from Rahil Banthia, collatz-density-local 11411b5 (Apache-2.0).
   Level/Descent sources listed in R122/generate.py and R123/downstream.py. Isolated namespace, R130 inputs,
   smaller onset and loss, omit unrelated descent dependencies. -/
@[expose] public section
namespace R130
open CollatzLocal R118.First R119
set_option maxHeartbeats 1600000
namespace Gate

open Finset Passage

def band (N : ℕ) := {n ∈ range N | N < 3 * n ∧ Odd n}

theorem mem_band {n N : ℕ} :
    n ∈ band N ↔ N < 3 * n ∧ n < N ∧ Odd n := by
  simp only [band, mem_filter, mem_range]
  tauto

/-- Minimum on the entire odd orbit, including attainment. -/
def Minimum (b n : ℕ) : Prop :=
  (∃ i : ℕ, collatzAccel^[i] n = b) ∧ (∀ i : ℕ, b ≤ collatzAccel^[i] n)

variable {n b c x L N : ℕ}

theorem Minimum.unique (h : Minimum b n) (h' : Minimum c n) : b = c := by
  obtain ⟨i, hi⟩ := h.1
  obtain ⟨j, hj⟩ := h'.1
  exact le_antisymm ((h.2 j).trans_eq hj) ((h'.2 i).trans_eq hi)

theorem minimum_of_entry (hb : Bottom b) (h : Enters b b n) : Minimum b n := by
  obtain ⟨i, hi, hg, _⟩ := h.1
  refine ⟨⟨i, hi⟩, fun j => ?_⟩
  rcases lt_or_ge j i with hlt | hge
  · exact (hg j hlt).le
  rw [← Nat.sub_add_cancel hge, Function.iterate_add_apply, hi]
  exact hb.2.2 _

private theorem unscale {d y z : ℕ} (h : (n : ℝ) ≤ 2 ^ d * y * (z : ℝ)) :
    n ≤ 2 ^ d * y * z := by exact_mod_cast h

def Floor (onset loss : ℕ) : Prop :=
  ∀ {b N : ℕ}, Bottom b → onset * b ≤ N →
    ∃ A : Finset ℕ, A ⊆ band N ∧ (∀ n ∈ A, Minimum b n) ∧ N ≤ loss * b * A.card

theorem atom : Floor (2 ^ (764137 : ℕ)) (2 ^ (425280 : ℕ)) := by
  intro b N hb hN
  obtain ⟨A, ha, hm⟩ := R130.first_entry hb.1 hb.2.1 le_rfl hN
  refine ⟨A, ?_, ?_, unscale hm⟩
  · intro n hn
    obtain ⟨hl, hh, ho, _⟩ := ha n hn
    exact mem_band.mpr ⟨hl, hh, ho⟩
  · exact fun n hn => minimum_of_entry hb (ha n hn).2.2.2

/-- One and the same minimum b for every subsequent sufficiently large N. -/
theorem Floor.escape_tail {onset loss : ℕ} (h : Floor onset loss) (hx : Odd x)
    (hd : ∀ i j : ℕ, collatzAccel^[i] x = collatzAccel^[j] x → i = j) (hxL : x ≤ L) :
    ∃ b, L < b ∧ b ≤ 2 * L ∧ Bottom b ∧ ∀ N, onset * (2 * L) ≤ N →
      ∃ A : Finset ℕ, A ⊆ band N ∧ (∀ n ∈ A, Minimum b n) ∧
        N ≤ loss * (2 * L) * A.card := by
  obtain ⟨b, hl, hu, hb⟩ := after_escape hx hd hxL
  refine ⟨b, hl, hu, hb, fun N hN => ?_⟩
  obtain ⟨A, ha, hm, hc⟩ := h hb ((Nat.mul_le_mul_left onset hu).trans hN)
  exact ⟨A, ha, hm, hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))⟩

/-- All but the listed exceptions have a visit at or below the tested height. -/
def Tested (onset loss L N : ℕ) : Prop :=
  onset * (2 * L) ≤ N ∧ ∃ E : Finset ℕ,
    loss * (2 * L) * E.card < N ∧
    ∀ n ∈ band N, n ∉ E → ∃ i : ℕ, collatzAccel^[i] n ≤ L

theorem Floor.repeats {onset loss : ℕ} (hp : Floor onset loss) (h : Tested onset loss L N)
    (hx : Odd x) (hxL : x ≤ L) :
    ∃ i j : ℕ, i < j ∧ collatzAccel^[i] x = collatzAccel^[j] x := by
  by_contra! hf
  have hd (i j : ℕ) (hij : collatzAccel^[i] x = collatzAccel^[j] x) : i = j :=
    le_antisymm (not_lt.mp (fun h => hf j i h hij.symm)) (not_lt.mp (fun h => hf i j h hij))
  obtain ⟨b, hl, _, _, hs⟩ := hp.escape_tail hx hd hxL
  obtain ⟨hN, E, hc, he⟩ := h
  obtain ⟨A, ha, hm, hlower⟩ := hs N hN
  have hsub : A ⊆ E := by
    intro n hn
    by_contra ho
    obtain ⟨i, hi⟩ := he n (ha hn) ho
    exact hl.not_ge (((hm n hn).2 i).trans hi)
  exact hc.not_ge (hlower.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))

theorem Floor.all_repeat_of_tests {onset loss : ℕ} (hp : Floor onset loss)
    (h : ∀ K : ℕ, ∃ L N, K ≤ L ∧ Tested onset loss L N) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ collatz^[i] x = collatz^[j] x := by
  apply ordinary_repeat_of_accel
  intro x hx
  obtain ⟨_, _, hL, ht⟩ := h x
  exact hp.repeats ht hx hL

end Gate
namespace Ceiling

open CollatzPosDens CollatzPosDens.Level.FixedTime
open Passage Gate Finset Filter Topology

variable {x y M b : ℕ}

def Lands (M x : ℕ) := ∃ i : ℕ, collatz^[i] x < M

theorem normal (hx : Odd x) (i : ℕ) :
    0 < collatz^[i] x ∧ ∃ j, collatzAccel^[j] x = oddPart (collatz^[i] x) := by
  induction i with
  | zero => exact ⟨hx.pos, 0, (oddPart_of_odd hx).symm⟩
  | succ i ih =>
    obtain ⟨hp,j,he⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize collatz^[i] x = z at *
    by_cases hz : z % 2 = 0
    · have hd : 2 * (z / 2) = z := by omega
      rw [collatz, ite_eq_left hz]
      refine ⟨by omega, j, he.trans ?_⟩
      exact (congrArg oddPart hd.symm).trans (oddPart_two_mul (by omega))
    · rw [collatz, ite_eq_right hz]
      refine ⟨by omega, j+1, ?_⟩
      rw [Function.iterate_succ_apply', he, oddPart_of_odd (Nat.odd_iff.mpr (by omega)),
        collatzAccel_eq_oddPart]

theorem stays (hy : Odd y) (hm : Minimum b y) (hb : M ≤ b) : ¬ Lands M y := by
  rintro ⟨i,hi⟩
  obtain ⟨_,j,hj⟩ := normal hy i
  have h := (hb.trans (hm.2 j)).trans_eq hj
  exact hi.not_ge (h.trans (Nat.div_le_self _ _))

theorem bottom (hx : 0 < x) (h : ¬ Lands M x) :
    ∃ b, M ≤ b ∧ b ≤ 2 * x ∧ Bottom b := by
  obtain ⟨k, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨i, hi, hb⟩ := future_bottom hy
  refine ⟨_, ?_, hi.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))), hb⟩
  obtain ⟨l, _, hl⟩ := lift_time hy (i + 1)
  by_contra! hlt
  apply h
  exact ⟨l+k, by rwa [Function.iterate_add_apply, collatz_iterate_two_pow_mul, hl]⟩

open Classical in
theorem many_misses (hx : 0 < x) (h : ¬ Lands M x) {N : ℕ}
    (hn : 2 ^ (764137 : ℕ) * (2 * x) ≤ N) :
    N ≤ 2 ^ (425280 : ℕ) * (2 * x) *
      #{y ∈ range N | N < 3 * y ∧ Odd y ∧ ¬ Lands M y} := by
  obtain ⟨b, hb, he, hm⟩ := bottom hx h
  obtain ⟨A,ha,hi,hc⟩ := atom hm ((Nat.mul_le_mul_left _ he).trans hn)
  refine hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) (card_le_card ?_))
  intro y hy
  obtain ⟨hl,hu,ho⟩ := mem_band.mp (ha hy)
  exact mem_filter.mpr ⟨mem_range.mpr hu, hl, ho, stays ho (hi y hy) hb⟩

end Ceiling
namespace Ceiling
open CollatzPosDens CollatzPosDens.Level.FixedTime Passage Gate Finset

variable {x y b M N : ℕ}

/-- The largest possible next odd state from an odd input. -/
def rim (x : ℕ) : ℕ := (3 * x + 1) / 2

theorem odd_next (hx : Odd x) : collatzAccel x ≤ rim x := by
  have h := two_pow_mul_collatzAccel x
  generalize padicValNat 2 (3 * x + 1) = k at h
  have hk : 2 ≤ 2 ^ k := by
    cases k with
    | zero =>
      rw [pow_zero, one_mul] at h
      have ho := odd_collatzAccel x
      rw [Nat.odd_iff] at hx ho
      omega
    | succ k =>
      rw [pow_succ]
      have := Nat.two_pow_pos k
      omega
  have := Nat.mul_le_mul_right (collatzAccel x) hk
  unfold rim
  omega

/-- Retain the index of the least odd state after the first odd update. -/
theorem marked_minimum (hx : Odd x) :
    ∃ i : ℕ, collatzAccel^[i + 1] x ≤ rim x ∧ Bottom (collatzAccel^[i + 1] x) := by
  classical
  have h : ∃ c : ℕ, ∃ i : ℕ, collatzAccel^[i + 1] x = c := ⟨collatzAccel x, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec h
  refine ⟨i, ?_, odd_iterate hx _, ?_, ?_⟩
  · rw [hi]
    exact le_trans (Nat.find_min' h ⟨0, rfl⟩) (odd_next hx)
  · rw [Function.iterate_succ_apply']
    exact unit_step _
  · intro j
    rw [← Function.iterate_add_apply, hi]
    exact Nat.find_min' h ⟨j + i, by rw [Nat.add_assoc]⟩

theorem orbit_point (hx : 0 < x) :
    ∃ b, b ≤ rim x ∧ Bottom b ∧ ∃ t : ℕ, collatz^[t] x = b := by
  obtain ⟨k, y, hy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨i, hi, hb⟩ := marked_minimum hy
  obtain ⟨t, _, ht⟩ := lift_time hy (i + 1)
  refine ⟨_, hi.trans ?_, hb, t + k, ?_⟩
  · have : y ≤ 2 ^ k * y := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    unfold rim
    omega
  · rw [Function.iterate_add_apply, collatz_iterate_two_pow_mul, ht]

open Classical in
/-- Starts that meet b quickly and never go below b, even after the meeting. -/
noncomputable def arrivals (b N : ℕ) : Finset ℕ :=
  {y ∈ range N | N < 3 * y ∧ Odd y ∧ (∀ i : ℕ, b ≤ collatz^[i] y) ∧
    ReachWithin collatz b y ⌊(10.42818 : ℝ) * Real.log ((y : ℝ) / b)⌋₊ ∧
    ReachWithin collatzAccel b y ⌊(3.47606 : ℝ) * Real.log ((y : ℝ) / b)⌋₊}

theorem arrival_count (hb : Bottom b) (hn : 2 ^ (764137 : ℕ) * b ≤ N) :
    N ≤ 2 ^ (425280 : ℕ) * b * (arrivals b N).card := by
  classical
  obtain ⟨A, ha, hA⟩ := R130.first_entry hb.1 hb.2.1 le_rfl hn
  have sub : A ⊆ arrivals b N := by
    intro y hy
    obtain ⟨hl, hu, ho, he⟩ := ha y hy
    have hs := stays ho (minimum_of_entry hb he) le_rfl
    obtain ⟨i, hi, _, ht⟩ := he.1
    exact mem_filter.mpr ⟨mem_range.mpr hu, hl, ho, fun j =>
      le_of_not_gt (fun h => hs ⟨j,h⟩), he.2, i, Nat.le_floor ht, hi⟩
  have hc : N ≤ 2 ^ (425280 : ℕ) * b * A.card := by exact_mod_cast hA
  exact hc.trans (Nat.mul_le_mul_left _ (card_le_card sub))

/-- The meeting point depends on the original orbit but not on N. -/
theorem common_point (hx : 0 < x) (hs : ∀ j : ℕ, M ≤ collatz^[j] x) :
    ∃ b, M ≤ b ∧ b ≤ rim x ∧ (∃ j : ℕ, collatz^[j] x = b) ∧
      ∀ N, 2 ^ (764137 : ℕ) * b ≤ N →
        N ≤ 2 ^ (425280 : ℕ) * b * (arrivals b N).card := by
  obtain ⟨b, hu, hb, j, hj⟩ := orbit_point hx
  exact ⟨b, (hs j).trans_eq hj, hu, ⟨j,hj⟩, fun _ hn => arrival_count hb hn⟩

/-- A nonrepeating odd orbit has a future minimum in (M,(3M+1)/2]. -/
theorem thin_minimum (hx : Odd x)
    (hd : ∀ i j : ℕ, collatzAccel^[i] x = collatzAccel^[j] x → i = j) (hm : x ≤ M) :
    ∃ b, M < b ∧ b ≤ rim M ∧ Bottom b ∧ ∃ j : ℕ, collatzAccel^[j] x = b := by
  let f : ℕ → ℕ := fun i => collatzAccel^[i] x
  have hinj : Function.Injective f := fun {i j} => hd i j
  have hfin : (f ⁻¹' Set.Iic M).Finite := (Set.finite_Iic M).preimage hinj.injOn
  obtain ⟨j, hj, hlast⟩ := hfin.exists_maximal ⟨0, hm⟩
  change collatzAccel^[j] x ≤ M at hj
  obtain ⟨i, hle, hb⟩ := marked_minimum (odd_iterate hx j)
  refine ⟨_, ?_, hle.trans ?_, hb, i + 1 + j, Function.iterate_add_apply ..⟩
  · rw [← Function.iterate_add_apply]
    apply lt_of_not_ge
    intro h
    have : i + 1 + j ≤ j := hlast h (by omega)
    omega
  · unfold rim
    omega

open Classical in
/-- The count only asks where the path bottoms out, with no upper
restriction on other values along that path. -/
noncomputable def bandHits (M N : ℕ) : Finset ℕ :=
  {y ∈ range N | N < 3 * y ∧ Odd y ∧
    ∃ b : ℕ, M < b ∧ b ≤ rim M ∧ (∃ i : ℕ, collatz^[i] y = b) ∧
      ∀ j : ℕ, b ≤ collatz^[j] y}

theorem required_band (hx : Odd x)
    (hd : ∀ i j : ℕ, collatzAccel^[i] x = collatzAccel^[j] x → i = j) (hm : x ≤ M)
    (hn : 2 ^ (764137 : ℕ) * rim M ≤ N) :
    N ≤ 2 ^ (425280 : ℕ) * rim M * (bandHits M N).card := by
  classical
  obtain ⟨b, hl, hu, hb, _⟩ := thin_minimum hx hd hm
  have hc := arrival_count hb ((Nat.mul_le_mul_left _ hu).trans hn)
  apply hc.trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
  apply card_le_card
  intro y hy
  obtain ⟨hy', ha, ho, hmin, ⟨i, _, hit⟩, _⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy', ha, ho, b, hl, hu, ⟨i, hit⟩, hmin⟩

/-- Arbitrarily high bands with too few minima force repetition for
every positive start, including starts outside the tested intervals. -/
theorem repeats_of_thin_bands
    (ht : ∀ K : ℕ, ∃ M N : ℕ, K ≤ M ∧ 2 ^ (764137 : ℕ) * rim M ≤ N ∧
      2 ^ (425280 : ℕ) * rim M * (bandHits M N).card < N) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ collatz^[i] x = collatz^[j] x := by
  apply ordinary_repeat_of_accel
  intro x hx
  obtain ⟨M, N, hM, hN, hthin⟩ := ht x
  by_contra! h
  apply hthin.not_ge
  apply required_band hx _ hM hN
  intro i j he
  exact le_antisymm (not_lt.mp fun hji => h j i hji he.symm)
    (not_lt.mp fun hij => h i j hij he)

end Ceiling
namespace Ceiling
open Finset Gate Passage

variable {N T b c y D : ℕ}

/-- The smallest of the first T+1 values, including the start. -/
def observed (y T : ℕ) : ℕ :=
  ((range (T + 1)).image (fun i => collatz^[i] y)).min'
    ⟨y,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩

def totalMin (N T : ℕ) : ℕ := ∑ y ∈ band N, observed y T

theorem observed_le {i : ℕ} (hi : i ≤ T) (y : ℕ) :
    observed y T ≤ collatz^[i] y :=
  min'_le _ _ (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)

private theorem arrived_at (h : y ∈ arrivals b N) :
    y ∈ band N ∧ (∀ j : ℕ, b ≤ collatz^[j] y) ∧ ∃ i : ℕ, collatz^[i] y = b := by
  classical
  obtain ⟨hN,h3,ho,hs,⟨i,_,hi⟩,_⟩ := mem_filter.mp h
  exact ⟨mem_band.mpr ⟨h3,mem_range.mp hN,ho⟩, hs, i, hi⟩

private theorem one_mark (S : Finset ℕ) (y N T : ℕ) :
    (∑ b ∈ S, if y ∈ arrivals b N then b else 0) ≤ observed y T := by
  classical
  by_cases h : ∃ b ∈ S, y ∈ arrivals b N
  · obtain ⟨b,hb,hy⟩ := h
    rw [sum_eq_single_of_mem b hb, ite_eq_left hy]
    · obtain ⟨i,_,hi⟩ := mem_image.mp (min'_mem ((range (T+1)).image fun j => collatz^[j] y)
        ⟨y,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩)
      exact ((arrived_at hy).2.1 i).trans_eq hi
    · intro c _ hne
      apply ite_eq_right
      intro hc
      obtain ⟨_,hb',i,hi⟩ := arrived_at hy
      obtain ⟨_,hc',j,hj⟩ := arrived_at hc
      exact hne (le_antisymm ((hc' i).trans_eq hi) ((hb' j).trans_eq hj))
  · have hzero (b : ℕ) (hb : b ∈ S) : (if y ∈ arrivals b N then b else 0) = 0 :=
      ite_eq_right fun hy => h ⟨b,hb,hy⟩
    rw [sum_eq_zero hzero]
    exact Nat.zero_le _

/-- The comparison uses only a finite sum of finite trajectory minima. -/
theorem count_minima (S : Finset ℕ) (hs : ∀ b ∈ S, Bottom b ∧ b ≤ D)
    (hn : 2 ^ (764137 : ℕ) * D ≤ N) (T : ℕ) :
    N * S.card ≤ 2 ^ (425280 : ℕ) * totalMin N T := by
  classical
  let K : ℕ := 2 ^ (425280 : ℕ)
  calc
    N * S.card = ∑ _b ∈ S, N := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ b ∈ S, K * (∑ y ∈ band N, if y ∈ arrivals b N then b else 0) := by
      apply sum_le_sum
      intro b hb
      have sub : arrivals b N ⊆ band N := fun _ h => (arrived_at h).1
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub,
        sum_const, smul_eq_mul, Nat.mul_comm (arrivals b N).card, ← Nat.mul_assoc]
      exact arrival_count (hs b hb).1 ((Nat.mul_le_mul_left _ (hs b hb).2).trans hn)
    _ ≤ K * totalMin N T := by
      rw [← mul_sum, sum_comm]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun y _ => one_mark S y N T)

end Ceiling
namespace Ceiling
open Passage Finset

/-- Representatives of pairwise disjoint nonrepeating odd orbits below B. -/
structure Separate (A : Finset ℕ) (B : ℕ) : Prop where
  odd : ∀ x ∈ A, Odd x
  bound : ∀ x ∈ A, x ≤ B
  unique : ∀ x ∈ A, ∀ y ∈ A, ∀ i j : ℕ,
    collatzAccel^[i] x = collatzAccel^[j] y → x = y ∧ i = j

variable {A F : Finset ℕ} {B N : ℕ}

theorem Separate.marks (h : Separate A B) (hf : ∀ b ∈ F, Bottom b ∧ b ≤ B) (k : ℕ) :
    ∃ S : Finset ℕ, (∀ b ∈ S, Bottom b ∧ b ≤ B * 2 ^ k) ∧
      S.card = F.card + k * A.card := by
  classical
  induction k with
  | zero => exact ⟨F,by simpa using hf,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,hc⟩ := ih
    let M := B * 2 ^ k
    have hB : B ≤ M := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
    have hh (x : ℕ) (hx : x ∈ A) :
        ∃ b, M < b ∧ b ≤ 2 * M ∧ Bottom b ∧ ∃ j : ℕ, collatzAccel^[j] x = b := by
      obtain ⟨b,h1,h2,h3,h4⟩ := thin_minimum (h.odd x hx)
        (fun i j he => (h.unique x hx x hx i j he).2) ((h.bound x hx).trans hB)
      exact ⟨b,h1,by unfold rim at h2; omega,h3,h4⟩
    choose! f hfl hfu hfb hhit using hh
    have hinj : Set.InjOn f ↑A := by
      intro x hx y hy he
      obtain ⟨i,hi⟩ := hhit x hx
      obtain ⟨j,hj⟩ := hhit y hy
      exact (h.unique x hx y hy i j (hi.trans (he.trans hj.symm))).1
    have hd : Disjoint S (A.image f) := by
      refine disjoint_left.mpr fun b hb hb' => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
      exact (hfl x hx).not_ge (hS _ hb).2
    refine ⟨S ∪ A.image f,?_,?_⟩
    · rw [pow_succ, ← Nat.mul_assoc]
      intro b hb
      change Bottom b ∧ b ≤ M * 2
      rcases mem_union.mp hb with hb | hb
      · exact ⟨(hS b hb).1, (hS b hb).2.trans (Nat.le_mul_of_pos_right _ (by decide))⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
        exact ⟨hfb x hx,(hfu x hx).trans_eq (Nat.mul_comm _ _)⟩
    · rw [card_union_of_disjoint hd,card_image_of_injOn hinj,hc,Nat.succ_mul,Nat.add_assoc]

/-- A bound at every finite observation time, including times chosen after
seeing the sample. The members of F may, for example, be cycle minima. -/
theorem cost_of_escape (h : Separate A B) (hf : ∀ b ∈ F, Bottom b ∧ b ≤ B)
    (k : ℕ) (hn : 2 ^ (764137 : ℕ) * (B * 2 ^ k) ≤ N) (T : ℕ) :
    N * (F.card + k * A.card) ≤ 2 ^ (425280 : ℕ) * totalMin N T := by
  obtain ⟨S,hS,hc⟩ := h.marks hf k
  rw [← hc]
  exact count_minima S hS hn T

/-- Arbitrarily long lists of octaves with a single sufficiently small
observed total rule out every nonrepeating positive orbit. -/
theorem repeats_of_small_means
    (h : ∀ B : ℕ, 0 < B → ∃ k N T : ℕ, 2 ^ (764137 : ℕ) * (B * 2 ^ k) ≤ N ∧
      2 ^ (425280 : ℕ) * totalMin N T < N * k) :
    ∀ x : ℕ, 0 < x → ∃ i j : ℕ, i < j ∧ collatz^[i] x = collatz^[j] x := by
  apply ordinary_repeat_of_accel
  intro x hx
  obtain ⟨k,N,T,hn,hsmall⟩ := h x hx.pos
  by_contra! hi
  have hs : Separate {x} x := by
    refine ⟨by simpa using hx,by simp,?_⟩
    intro a ha b hb i j he
    obtain rfl := mem_singleton.mp ha
    obtain rfl := mem_singleton.mp hb
    exact ⟨rfl,le_antisymm (not_lt.mp fun hji => hi j i hji he.symm)
      (not_lt.mp fun hij => hi i j hij he)⟩
  apply hsmall.not_ge
  simpa only [card_empty, card_singleton, zero_add, mul_one] using
    cost_of_escape (F := ∅) hs (by simp) k hn T

end Ceiling
namespace Ceiling
open Finset Passage Gate

/-- A single positive integer bounds a visit of every positive orbit. -/
def FixedBound : Prop := ∃ B : ℕ, ∀ x : ℕ, 0 < x → Lands B x

/-- The lengths T may depend on the sample sizes N. -/
def BoundedMeans : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ N T : ℕ, L ≤ N ∧ totalMin N T ≤ C * N

private theorem unbounded_marks (h : ¬ FixedBound) (k : ℕ) :
    ∃ D : ℕ, ∃ S : Finset ℕ, S.card = k ∧ ∀ b ∈ S, Bottom b ∧ b ≤ D := by
  induction k with
  | zero => exact ⟨0, ∅, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨D,S,hc,hS⟩ := ih
    have hn : ¬∀ x : ℕ, 0 < x → Lands (D+1) x := fun hg => h ⟨D+1,hg⟩
    push Not at hn
    obtain ⟨x,hx,hm⟩ := hn
    obtain ⟨b,_,hb,i,hi⟩ := orbit_point hx
    have hD : D < b := by
      by_contra! he
      exact hm ⟨i,hi.trans_lt (Nat.lt_succ_of_le he)⟩
    have hout : b ∉ S := fun hs => hD.not_ge (hS b hs).2
    refine ⟨b,insert b S,by rw [card_insert_of_notMem hout, hc],?_⟩
    intro c hcs
    rcases mem_insert.mp hcs with rfl | hs
    · exact ⟨hb,le_rfl⟩
    · exact ⟨(hS c hs).1,(hS c hs).2.trans hD.le⟩

theorem fixed_of_average (h : BoundedMeans) : FixedBound := by
  obtain ⟨C,hC⟩ := h
  by_contra he
  let K : ℕ := 2 ^ (425280 : ℕ)
  obtain ⟨D,S,hc,hS⟩ := unbounded_marks he (K*C+1)
  obtain ⟨N,T,hN,hT⟩ := hC (2 ^ (764137 : ℕ) * D + 1)
  have hpos : 0 < N := (Nat.succ_pos _).trans_le hN
  have hl := (count_minima S hS (Nat.le_of_succ_le hN) T).trans (Nat.mul_le_mul_left K hT)
  rw [hc,Nat.mul_comm N, ← Nat.mul_assoc K] at hl
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (K*C)) hpos).not_ge hl

theorem average_of_fixed (h : FixedBound) : BoundedMeans := by
  classical
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun N => ?_⟩
  have hw (x : ℕ) (hx : x ∈ band N) : ∃ i : ℕ, collatz^[i] x < B :=
    hB x (mem_band.mp hx).2.2.pos
  choose! f hf using hw
  let T := (band N).sup f
  refine ⟨N,T,le_rfl,?_⟩
  have sub : band N ⊆ range N := fun _ h => mem_range.mpr (mem_band.mp h).2.1
  calc
    totalMin N T ≤ ∑ _x ∈ band N, B :=
      sum_le_sum fun x hx => (observed_le (le_sup (f := f) hx) x).trans (hf x hx).le
    _ ≤ B * N := by
      rw [sum_const,smul_eq_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ ((card_le_card sub).trans_eq (card_range _))

theorem fixed_iff_average : FixedBound ↔ BoundedMeans :=
  ⟨average_of_fixed,fixed_of_average⟩

end Ceiling
namespace Ceiling
open CollatzPosDens CollatzPosDens.Level.FixedTime Finset Filter Topology
variable {x : ℕ}
theorem two_steps (h : x % 2 ≠ 0) : collatz (collatz x) = tmap x := by
  have e : collatz x = 3*x+1 := by rw [collatz,ite_eq_right h]
  rw [e,collatz,ite_eq_left (by omega),tmap,ite_eq_right h]


variable {B b n M x N : ℕ}

def AtSite (B b n : ℕ) : Prop := ∃ t, FirstAt B b n t

theorem site_step (hb : b ≤ B) (h : B < n) : AtSite B b (collatz n) ↔ AtSite B b n :=
  ⟨fun ⟨t,ht⟩ => ⟨t+1,ht.prepend h⟩, by
    rintro ⟨_|t,ht⟩
    · exact (h.not_ge ((show n = b from ht.1).le.trans hb)).elim
    refine ⟨t, ?_, fun j hj => ?_⟩
    · have he := ht.1
      rwa [Function.iterate_succ_apply] at he
    · simpa only [Function.iterate_succ_apply] using ht.2 (j + 1) (Nat.succ_lt_succ hj)⟩

theorem site_stable (hb : b ≤ B) (x : ℕ) (hx : B + 1 ≤ x) :
    AtSite B b (tmap x) ↔ AtSite B b x := by
  by_cases he : x % 2 = 0
  · rw [show tmap x = collatz x by simp [collatz,tmap,he]]
    exact site_step hb hx
  rw [← two_steps he, site_step hb (show B < collatz x by rw [collatz, ite_eq_right he]; omega)]
  exact site_step hb hx

theorem odd_stays_unit (hn : Odd n) (i : ℕ) : ¬ 3 ∣ collatz^[i+1] n := by
  induction i with
  | zero =>
    change ¬ 3 ∣ collatz n
    rw [collatz_of_odd hn]
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize collatz^[i + 1] n = z at *
    rw [collatz]
    split <;> omega

theorem site_possible (hn : Odd n) (hx : B < n) (hb : b ≤ B) (h : AtSite B b n) :
    B < 2 * b ∧ ¬ 3 ∣ b := by
  obtain ⟨_|i, ht, hg⟩ := h
  · change n = b at ht
    omega
  have hu := odd_stays_unit hn i
  rw [ht] at hu
  have hw := hg i (Nat.lt_succ_self i)
  rw [Function.iterate_succ_apply', collatz] at ht
  split at ht <;> omega

open Classical in
theorem site_mass (hb : b ≤ B) (hB : B < 2 * b) (hu : ¬ 3 ∣ b)
    (hn : 2 ^ (764137 : ℕ) * (22 * b) ≤ N) :
    N ≤ 2 ^ (425280 : ℕ) * (22 * b) * #{x ∈ range N | AtSite B b x} := by
  obtain ⟨A,ha,hc⟩ := R130.fast_landing hb hB hu hn
  apply hc.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨_,hu',_,t,ht,_⟩ := ha y hy
  exact mem_filter.mpr ⟨mem_range.mpr hu',t,ht⟩

def Joins (M x n : ℕ) : Prop :=
  (∀ i : ℕ, M ≤ collatz^[i] n) ∧
    ∃ i j : ℕ, collatz^[i] n = collatz^[j] x

theorem joins_step (hx : M ≤ n) : Joins M x (collatz n) ↔ Joins M x n := by
  constructor
  · rintro ⟨h,i,j,hij⟩
    refine ⟨?_,i+1,j,by rwa [Function.iterate_succ_apply]⟩
    rintro (_|k)
    · exact hx
    rw [Function.iterate_succ_apply]
    exact h k
  · rintro ⟨h,i,j,hij⟩
    refine ⟨fun k => by rw [← Function.iterate_succ_apply]; exact h _, i,j+1,?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      Function.iterate_succ_apply' collatz j, hij]

theorem joins_stable (M x n : ℕ) (h : M ≤ n) :
    Joins M x (tmap n) ↔ Joins M x n := by
  by_cases he : n % 2 = 0
  · rw [show tmap n = collatz n by simp [collatz,tmap,he]]
    exact joins_step h
  rw [← two_steps he, joins_step (show M ≤ collatz n by rw [collatz, ite_eq_right he]; omega)]
  exact joins_step h

open Classical in
theorem join_mass (hx : 0 < x) (hs : ∀ j : ℕ, M ≤ collatz^[j] x)
    (hn : 2 ^ (764137 : ℕ) * rim x ≤ N) :
    N ≤ 2 ^ (425280 : ℕ) * rim x * #{n ∈ range N | Joins M x n} := by
  obtain ⟨b, hl, hu, ⟨j,hj⟩, hc⟩ := common_point hx hs
  apply (hc N ((Nat.mul_le_mul_left _ hu).trans hn)).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
  apply card_le_card
  intro y hy
  obtain ⟨hy', _, _, hmin, ⟨i, _, hit⟩, _⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy', (fun k => hl.trans (hmin k)), i, j, hit.trans hj.symm⟩

end Ceiling
namespace Ceiling
open Finset Filter Topology

open Classical in
/-- One natural density for all progressions, including the full sample. -/
def CommonDensity (F : ℕ → Prop) (p : ℝ) : Prop :=
  ∀ u r : ℕ, 0 < u →
    Tendsto (fun N : ℕ => ((#{i ∈ range N | F (u * i + r)}) : ℝ) / N) atTop (𝓝 p)

open Classical in
private theorem lower {F : ℕ → Prop} {p : ℝ} {B K : ℕ}
    (h : Tendsto (fun N : ℕ => ((#{n ∈ range N | F n}) : ℝ) / N) atTop (𝓝 p))
    (hc : ∀ N, B ≤ N → N ≤ K * #{n ∈ range N | F n}) :
    1 ≤ (K : ℝ) * p := by
  apply ge_of_tendsto (h.const_mul (K : ℝ))
  filter_upwards [eventually_ge_atTop B, eventually_gt_atTop (0 : ℕ)] with N hN hpos
  change 1 ≤ (K : ℝ) * (↑(#{n ∈ range N | F n}) / N)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < N), one_mul]
  exact_mod_cast hc N hN

variable {b B M x : ℕ}

/-- A density version of the orbit-sharing heuristic in Remark 1.4 of
Tao's almost-boundedness paper. The two paths may arrive at different dates. -/
theorem meeting_density (hx : 0 < x) (hs : ∀ j : ℕ, M ≤ collatz^[j] x) :
    ∃ p : ℝ, CommonDensity (Joins M x) p ∧ 0 < p ∧
      1 ≤ ((2 ^ (425280 : ℕ) * rim x : ℕ) : ℝ) * p := by
  classical
  obtain ⟨p,hp,hprog⟩ := Narrow.cutoff_density (joins_stable M x)
  have hl := lower (K := 2 ^ (425280 : ℕ) * rim x)
    (B := 2 ^ (764137 : ℕ) * rim x) hp (fun _ hn => join_mass hx hs hn)
  exact ⟨p,hprog,pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hl) (Nat.cast_nonneg _),hl⟩

private theorem impossible {p : ℝ} (hp : CommonDensity (AtSite B b) p) (hb : b ≤ B)
    (h : ¬(B < 2 * b ∧ ¬ 3 ∣ b)) : p = 0 := by
  classical
  have hn (i : ℕ) : ¬ AtSite B b (2 * i + (B * 2 + 1)) := by
    intro hi
    exact h (site_possible (Nat.odd_iff.mpr (by omega)) (by omega) hb hi)
  have ht := hp 2 (B * 2 + 1) (by decide)
  have he (N : ℕ) : #{i ∈ range N | AtSite B b (2 * i + (B * 2 + 1))} = 0 := by
    simp [hn]
  simp only [he, Nat.cast_zero, zero_div] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The landing distribution may miss a positive mass of starts that
never cross. Among the sites in the interval its support is exact. -/
theorem first_entry_density (hb : b ≤ B) :
    ∃ p : ℝ, CommonDensity (AtSite B b) p ∧
      (0 < p ↔ B < 2 * b ∧ ¬ 3 ∣ b) ∧
      (B < 2 * b → ¬ 3 ∣ b →
        1 ≤ ((2 ^ (425280 : ℕ) * (22 * b) : ℕ) : ℝ) * p) := by
  classical
  obtain ⟨p,hp,hprog⟩ := Narrow.cutoff_density (site_stable hb)
  have hl (hB : B < 2 * b) (hu : ¬ 3 ∣ b) :=
    lower (K := 2 ^ (425280 : ℕ) * (22 * b))
      (B := 2 ^ (764137 : ℕ) * (22 * b)) hp (fun _ hn => site_mass hb hB hu hn)
  refine ⟨p,hprog,⟨?_,?_⟩,hl⟩
  · intro hpos
    by_contra h
    exact hpos.ne' (impossible hprog hb h)
  · rintro ⟨hB, hu⟩
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (hl hB hu)) (Nat.cast_nonneg _)

end Ceiling
namespace Descent
open Finset Filter Topology
open Classical in
/-- First visit to the integers at most B, on every fixed progression. -/
theorem first_landing (B b : ℕ) (hb : b ≤ B) :
    ∃ p : ℝ, (∀ u r : ℕ, 0 < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N | ∃ t : ℕ,
        collatz^[t] (u*i+r) = b ∧ ∀ j < t, B < collatz^[j] (u*i+r)}) : ℝ) / N)
        atTop (𝓝 p)) ∧
      (0 < p ↔ B < 2 * b ∧ ¬3 ∣ b) ∧
      (B < 2 * b → ¬3 ∣ b →
        1 ≤ ((2 ^ (425280 : ℕ) * (22 * b) : ℕ) : ℝ) * p) :=
  Ceiling.first_entry_density hb

open Classical in
/-- Meeting a specified trajectory before falling below M. -/
theorem meet_above (x M : ℕ) (hx : 0 < x) (h : ∀ j : ℕ, M ≤ collatz^[j] x) :
    ∃ p : ℝ, (∀ u r : ℕ, 0 < u →
      Tendsto (fun N : ℕ => ((#{i ∈ range N |
        (∀ j : ℕ, M ≤ collatz^[j] (u*i+r)) ∧
        ∃ j k : ℕ, collatz^[j] (u*i+r) = collatz^[k] x}) : ℝ) / N)
        atTop (𝓝 p)) ∧ 0 < p ∧
      1 ≤ ((2 ^ (425280 : ℕ) * ((3*x+1)/2) : ℕ) : ℝ) * p := by
  obtain ⟨p, hp, hpos, hbound⟩ := Ceiling.meeting_density hx h
  refine ⟨p, ?_, hpos, ?_⟩
  · intro u r hu
    refine (hp u r hu).congr' (Eventually.of_forall fun N => ?_)
    congr 3
    exact filter_congr (fun _ _ => Iff.rfl)
  · unfold Ceiling.rim at hbound
    exact hbound
end Descent
#print axioms Gate.atom
#print axioms Ceiling.count_minima
#print axioms Ceiling.cost_of_escape
#print axioms Descent.first_landing
#print axioms Descent.meet_above
end R130
end
