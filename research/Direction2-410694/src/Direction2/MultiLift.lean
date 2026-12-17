import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-stage finite monotone operator lift (`K = 2, T = 3, g = 113 / 125 = 0.9040`)

Given a `3^16`-periodic lower-bound table `u` verifying `u ≤ F_3(max(u, F_3(u)))` on `3^17`
residues, define `w₁ := max(u, F_3(u))` (`3^17`-periodic). By monotonicity of `layer`, `w₁`
satisfies the single-stage `3`-round invariant `Table`, and `lifted w₁` (`3^18`-periodic)
satisfies `RowTable` and `Capacity` at exponent `113 / 125 = 0.9040` (`H_ratio = 58`).
-/

namespace Direction2

open Real

def q28 : ℕ := 268435456
def top27 : ℕ := 134217727
def mainC : ℕ := 76661558
def extraC : ℕ := 206964215
def shortC : ℕ := 387281165
def hRatio : ℕ := 58

/-- Legal second arm relation (exact definition from `Level.Count.Tree.TreePath`). -/
def Second (x y : ℕ) : Prop :=
  y % 3 = 2 ∧ ∃ z d : ℕ, d ≤ 1 ∧ Odd z ∧ 3 * z + 1 = 2 * x ∧ y = 2 ^ d * z

theorem Second.pos {x y : ℕ} (h : Second x y) : 0 < y := by
  obtain ⟨_, z, d, _, hz, _, hy⟩ := h
  have hz0 : 0 < z := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact (by decide : ¬ Odd 0) hz)
  rw [hy]
  exact Nat.mul_pos (Nat.two_pow_pos d) hz0

/-- Abstract capacity condition (exact structure from `Level.Count.Tree.TreeCut`). -/
structure Capacity (X : ℕ) (w : ℕ → ℝ) (B : ℝ) : Prop where
  root : 1 ≤ w 5
  crossing : ∀ x : ℕ, x % 3 = 2 → X ≤ 4 * x → w x ≤ B
  step : ∀ x : ℕ, x % 3 = 2 → 4 * x < X →
    w x ≤ w (4 * x) ∨ ∃ y q, Second x y ∧ 1 / 220 ≤ q ∧ q < 1 ∧
      w x * q ≤ w (4 * x) ∧ w x * (1 - q) ≤ w y

def shrink (x : ℕ) : ℕ := mainC * x / q28

def advance (x y : ℕ) : ℕ :=
  min (top27 * q28) (min (mainC * x + y) (220 * (mainC * x))) / q28

def step (u : ℕ → ℕ) (v : Bool → ℕ → ℕ) (side : Bool) (h : ℕ) : ℕ :=
  if side then advance (shrink (v false (16 * h + 14))) (shortC * u (2 * h + 1))
  else advance (v true (4 * h)) (extraC * u (4 * h))

def layer (u : ℕ → ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, side, h => u (3 * h + if side then 2 else 0)
  | t + 1, side, h => step u (layer u t) side h

def peak (u : ℕ → ℕ) : ℕ → Bool → ℕ → ℕ
  | 0, side, h => layer u 0 side h
  | t + 1, side, h => max (peak u t side h) (layer u (t + 1) side h)

/-- One-stage `T = 3` unrolling operator `F_3(u)`. -/
def stage1 (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 3 = 0 then layer u 3 false (i / 3)
  else if i % 3 = 1 then shrink (layer u 3 false (4 * (i / 3) + 2))
  else layer u 3 true (i / 3)

/-- Intermediate `K = 2` witness table `w₁ = max(u, F_3(u))`. -/
def w1 (u : ℕ → ℕ) (i : ℕ) : ℕ := max (u i) (stage1 u i)

/-- Single-stage invariant (`T = 3` rounds). -/
def good (u : ℕ → ℕ) (h : ℕ) : Prop :=
  u (3 * h + 0) ≤ layer u 3 false h ∧
  u (3 * h + 2) ≤ layer u 3 true h ∧
  q28 * u (3 * h + 1) ≤ mainC * u (12 * h + 6)

/-- Two-stage (`K = 2, T = 3`) check predicate on base table `u`. -/
def goodK2 (u : ℕ → ℕ) (h : ℕ) : Prop :=
  u (3 * h + 0) ≤ layer (w1 u) 3 false h ∧
  u (3 * h + 2) ≤ layer (w1 u) 3 true h ∧
  q28 * u (3 * h + 1) ≤ mainC * u (12 * h + 6)

structure TableK2 (u : ℕ → ℕ) : Prop where
  bound : ∀ i, u i ≤ top27
  tip : top27 ≤ hRatio * u 1
  rows : ∀ h, goodK2 u h

structure Table (u : ℕ → ℕ) : Prop where
  bound : ∀ i, u i ≤ top27
  tip : top27 ≤ hRatio * u 1
  rows : ∀ h, good u h

def armRow (w : ℕ → ℕ) (h : ℕ) : Prop :=
  q28 * w (3 * h + 0) ≤ mainC * w (12 * h + 2) + extraC * w (4 * h + 0) ∧
  q28 * w (3 * h + 0) ≤ 220 * (mainC * w (12 * h + 2)) ∧
  q28 * w (3 * h + 1) ≤ mainC * w (12 * h + 6) ∧
  q28 * w (3 * h + 2) ≤ mainC * w (12 * h + 10) + shortC * w (2 * h + 1) ∧
  q28 * w (3 * h + 2) ≤ 220 * (mainC * w (12 * h + 10))

structure RowTable (v : ℕ → ℕ) : Prop where
  tip : 0 < v 1
  maximum : ∀ i, v i ≤ hRatio * v 1
  rows : ∀ h, armRow v h

def PrincipalTable : Prop := ∃ v, RowTable v

def raw (v : ℕ → ℕ) (x : ℕ) : ℕ := v (x / 3)

theorem shrink_bound {x : ℕ} (hx : x ≤ top27) : shrink x ≤ top27 := by
  unfold shrink mainC q28 top27 at *
  omega

theorem advance_bound (x y : ℕ) : advance x y ≤ top27 := by
  unfold advance top27 q28
  omega

theorem layer_bound {u : ℕ → ℕ} (hu : ∀ i, u i ≤ top27) (t : ℕ) (s : Bool) (h : ℕ) :
    layer u t s h ≤ top27 := by
  cases t with
  | zero => exact hu _
  | succ t =>
    rw [layer, step]
    split <;> exact advance_bound _ _

theorem shrink_mono {x y : ℕ} (h : x ≤ y) : shrink x ≤ shrink y := by
  unfold shrink
  exact Nat.div_le_div_right (Nat.mul_le_mul_left mainC h)

theorem advance_mono {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    advance x₁ y₁ ≤ advance x₂ y₂ := by
  unfold advance
  apply Nat.div_le_div_right
  apply min_le_min le_rfl
  apply min_le_min
  · exact Nat.add_le_add (Nat.mul_le_mul_left mainC hx) hy
  · exact Nat.mul_le_mul_left 220 (Nat.mul_le_mul_left mainC hx)

theorem step_mono_full {u₁ u₂ : ℕ → ℕ} {v₁ v₂ : Bool → ℕ → ℕ}
    (hu : ∀ i, u₁ i ≤ u₂ i) (hv : ∀ s i, v₁ s i ≤ v₂ s i) (side : Bool) (h : ℕ) :
    step u₁ v₁ side h ≤ step u₂ v₂ side h := by
  cases side
  · simp only [step, Bool.false_eq_true, ite_false]
    exact advance_mono (hv true (4 * h)) (Nat.mul_le_mul_left extraC (hu (4 * h)))
  · simp only [step, ite_true]
    exact advance_mono (shrink_mono (hv false (16 * h + 14)))
      (Nat.mul_le_mul_left shortC (hu (2 * h + 1)))

theorem layer_mono {u₁ u₂ : ℕ → ℕ} (hu : ∀ i, u₁ i ≤ u₂ i) (t : ℕ) (s : Bool) (h : ℕ) :
    layer u₁ t s h ≤ layer u₂ t s h := by
  induction t generalizing s h with
  | zero => exact hu _
  | succ t ih =>
    rw [layer, layer]
    exact step_mono_full hu (fun s' h' => ih s' h') s h

theorem stage1_bound {u : ℕ → ℕ} (hu : ∀ i, u i ≤ top27) (i : ℕ) : stage1 u i ≤ top27 := by
  unfold stage1
  split
  · exact layer_bound hu 3 false _
  · split
    · exact shrink_bound (layer_bound hu 3 false _)
    · exact layer_bound hu 3 true _

theorem w1_bound {u : ℕ → ℕ} (hu : ∀ i, u i ≤ top27) (i : ℕ) : w1 u i ≤ top27 :=
  max_le (hu i) (stage1_bound hu i)

/-- Monotone `K = 2` reduction: `TableK2 u` implies single-stage `Table (w1 u)`. -/
theorem TableK2.toTable {u : ℕ → ℕ} (c : TableK2 u) : Table (w1 u) := by
  refine ⟨w1_bound c.bound, c.tip.trans (Nat.mul_le_mul_left hRatio (le_max_left _ _)), fun h => ?_⟩
  obtain ⟨h0, h2, h1⟩ := c.rows h
  have hmono := layer_mono (fun i => le_max_left (u i) (stage1 u i)) 3
  refine ⟨?_, ?_, ?_⟩
  · have hstage0 : stage1 u (3 * h + 0) = layer u 3 false h := by
      unfold stage1
      simp only [Nat.add_zero]
      rw [ite_eq_left (by omega), show 3 * h / 3 = h by omega]
    rw [w1, hstage0]
    exact max_le h0 (hmono false h)
  · have hstage2 : stage1 u (3 * h + 2) = layer u 3 true h := by
      unfold stage1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show (3 * h + 2) / 3 = h by omega]
    rw [w1, hstage2]
    exact max_le h2 (hmono true h)
  · have hstage1 : stage1 u (3 * h + 1) = shrink (layer u 3 false (4 * h + 2)) := by
      unfold stage1
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3 * h + 1) / 3 = h by omega]
    have hstage12 : stage1 u (12 * h + 6) = layer u 3 false (4 * h + 2) := by
      unfold stage1
      rw [ite_eq_left (by omega), show (12 * h + 6) / 3 = 4 * h + 2 by omega]
    have hshr : q28 * shrink (layer u 3 false (4 * h + 2)) ≤
        mainC * layer u 3 false (4 * h + 2) := by
      unfold shrink
      exact Nat.mul_div_le _ _
    have hl1 : q28 * u (3 * h + 1) ≤ mainC * w1 u (12 * h + 6) :=
      h1.trans (Nat.mul_le_mul_left mainC (le_max_left _ _))
    have hl2 : q28 * stage1 u (3 * h + 1) ≤ mainC * w1 u (12 * h + 6) := by
      rw [hstage1]
      refine hshr.trans (Nat.mul_le_mul_left mainC ?_)
      rw [w1, hstage12]
      exact le_max_right _ _
    rw [w1]
    rcases le_total (u (3 * h + 1)) (stage1 u (3 * h + 1)) with hcmp | hcmp
    · rwa [max_eq_right hcmp]
    · rwa [max_eq_left hcmp]

theorem peak_le {u : ℕ → ℕ} {side : Bool} {i t z : ℕ}
    (h : ∀ k ≤ t, layer u k side i ≤ z) : peak u t side i ≤ z := by
  induction t with
  | zero => exact h _ le_rfl
  | succ t ih =>
    rw [peak]
    exact max_le (ih fun k hk => h k (by omega)) (h _ le_rfl)

theorem layer_le {j t : ℕ} (hj : j ≤ t) (u : ℕ → ℕ) (s : Bool) (i : ℕ) :
    layer u j s i ≤ peak u t s i := by
  induction t with
  | zero => rw [show j = 0 by omega, peak]
  | succ t ih =>
    rw [peak]
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact (ih (by omega)).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem Table.stable {u : ℕ → ℕ} (c : Table u) (side : Bool) (i : ℕ) :
    peak u 2 side i ≤ step u (peak u 2) side i := by
  have up (k : ℕ) (hk : k ≤ 2) : layer u (k + 1) side i ≤ step u (peak u 2) side i := by
    rw [layer]
    exact step_mono_full (fun _ => le_rfl) (layer_le hk u) side i
  apply peak_le
  rintro (_ | k) hk
  · refine le_trans ?_ (up 2 le_rfl)
    cases side
    · exact (c.rows i).1
    · exact (c.rows i).2.1
  · exact up k (by omega)

def lifted (u : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 3 = 0 then peak u 2 false (i / 3)
  else if i % 3 = 1 then shrink (peak u 2 false (4 * (i / 3) + 2))
  else peak u 2 true (i / 3)

theorem lifted_zero (u : ℕ → ℕ) (h : ℕ) :
    lifted u (3 * h) = peak u 2 false h := by
  rw [lifted, ite_eq_left (by omega), show 3 * h / 3 = h by omega]

theorem lifted_one (u : ℕ → ℕ) (h : ℕ) :
    lifted u (3 * h + 1) = shrink (peak u 2 false (4 * h + 2)) := by
  rw [lifted, ite_eq_right (by omega), ite_eq_left (by omega), show (3 * h + 1) / 3 = h by omega]

theorem lifted_two (u : ℕ → ℕ) (h : ℕ) :
    lifted u (3 * h + 2) = peak u 2 true h := by
  rw [lifted, ite_eq_right (by omega), ite_eq_right (by omega), show (3 * h + 2) / 3 = h by omega]

theorem Table.below {u : ℕ → ℕ} (c : Table u) (i : ℕ) : u i ≤ lifted u i := by
  let h := i / 3
  rcases (show i = 3 * h ∨ i = 3 * h + 1 ∨ i = 3 * h + 2 by unfold h; omega) with he | he | he
  · rw [he, lifted_zero]
    exact layer_le (by decide : 0 ≤ 2) u false h
  · rw [he, lifted_one]
    have hs := (c.rows h).2.2
    have hp : u (12 * h + 6) ≤ peak u 2 false (4 * h + 2) := by
      rw [show 12 * h + 6 = 3 * (4 * h + 2) by omega]
      exact layer_le (by decide : 0 ≤ 2) u false (4 * h + 2)
    unfold shrink q28 mainC at *
    omega
  · rw [he, lifted_two]
    exact layer_le (by decide : 0 ≤ 2) u true h

theorem Table.top {u : ℕ → ℕ} (c : Table u) (i : ℕ) : lifted u i ≤ top27 := by
  have hp (s : Bool) (j : ℕ) : peak u 2 s j ≤ top27 :=
    peak_le fun k _ => layer_bound c.bound k s j
  rw [lifted]
  split
  · exact hp _ _
  · split
    · exact shrink_bound (hp _ _)
    · exact hp _ _

private theorem advance_le {z x y : ℕ} (h : z ≤ advance x y) :
    q28 * z ≤ mainC * x + y ∧ q28 * z ≤ 220 * (mainC * x) := by
  unfold advance top27 q28 mainC at *
  omega

theorem Table.expand {u : ℕ → ℕ} (c : Table u) (h : ℕ) : armRow (lifted u) h := by
  have h₀ := c.stable false h
  have h₂ := c.stable true h
  simp only [step, Bool.false_eq_true, ite_false, ite_true] at h₀ h₂
  obtain ⟨l₀, k₀⟩ := advance_le h₀
  obtain ⟨l₂, k₂⟩ := advance_le h₂
  have hm := c.below (4 * h)
  have hn := c.below (2 * h + 1)
  rw [armRow, Nat.add_zero, Nat.add_zero, lifted_zero, lifted_one, lifted_two,
    show 12 * h + 2 = 3 * (4 * h) + 2 by omega, lifted_two,
    show 12 * h + 6 = 3 * (4 * h + 2) by omega, lifted_zero,
    show 12 * h + 10 = 3 * (4 * h + 3) + 1 by omega, lifted_one,
    show 4 * (4 * h + 3) + 2 = 16 * h + 14 by omega]
  refine ⟨?_, k₀, ?_, ?_, k₂⟩
  · exact l₀.trans (Nat.add_le_add_left (Nat.mul_le_mul_left extraC hm) _)
  · unfold shrink q28 mainC
    omega
  · exact l₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_left shortC hn) _)

theorem Table.principal {u : ℕ → ℕ} (c : Table u) : PrincipalTable := by
  have ht := c.tip.trans (Nat.mul_le_mul_left hRatio (c.below 1))
  exact ⟨lifted u, by unfold top27 hRatio at *; omega, fun i => (c.top i).trans ht, c.expand⟩

theorem TableK2.principal {u : ℕ → ℕ} (c : TableK2 u) : PrincipalTable :=
  c.toTable.principal

private theorem mainC_pow : mainC ^ 125 * 4 ^ 113 ≤ q28 ^ 125 * 1 ^ 113 := by decide +kernel
private theorem extraC_pow : extraC ^ 125 * 4 ^ 113 ≤ q28 ^ 125 * 3 ^ 113 := by decide +kernel
private theorem shortC_pow : shortC ^ 125 * 2 ^ 113 ≤ q28 ^ 125 * 3 ^ 113 := by decide +kernel

theorem RowTable.bound {v : ℕ → ℕ} (c : RowTable v) (x : ℕ) :
    raw v x ≤ hRatio * raw v 5 := c.maximum _

theorem RowTable.expand {v : ℕ → ℕ} (c : RowTable v) {x : ℕ} (hx : x % 3 = 2) :
    q28 * raw v x ≤ mainC * raw v (4 * x) ∨
    (q28 * raw v x ≤ 220 * (mainC * raw v (4 * x)) ∧
      ∃ y b f : ℕ, Second x y ∧ 3 * y ≤ f * x ∧ 0 < f ∧ 0 < b ∧
        b ^ 125 * f ^ 113 ≤ q28 ^ 125 * 3 ^ 113 ∧
        q28 * raw v x ≤ mainC * raw v (4 * x) + b * raw v y) := by
  let h := x / 9
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := c.rows h
  rcases (show x = 9 * h + 2 ∨ x = 9 * h + 5 ∨ x = 9 * h + 8 by unfold h; omega) with he | he | he
  · have ha : raw v x = v (3 * h + 0) := by rw [raw, show x / 3 = 3 * h + 0 by omega]
    have hb : raw v (4 * x) = v (12 * h + 2) := by rw [raw, show 4 * x / 3 = 12 * h + 2 by omega]
    rw [ha, hb]
    refine Or.inr ⟨h₁, 12 * h + 2, extraC, 4, ?_, by omega, by decide, by decide, extraC_pow, ?_⟩
    · exact ⟨by omega, 6 * h + 1, 1, by decide, ⟨3 * h, by omega⟩, by omega, by omega⟩
    · rw [raw, show (12 * h + 2) / 3 = 4 * h + 0 by omega]
      exact h₀
  · left
    rw [raw, raw, show x / 3 = 3 * h + 1 by omega, show 4 * x / 3 = 12 * h + 6 by omega]
    exact h₂
  · have ha : raw v x = v (3 * h + 2) := by rw [raw, show x / 3 = 3 * h + 2 by omega]
    have hb : raw v (4 * x) = v (12 * h + 10) := by rw [raw, show 4 * x / 3 = 12 * h + 10 by omega]
    rw [ha, hb]
    refine Or.inr ⟨h₄, 6 * h + 5, shortC, 2, ?_, by omega, by decide, by decide, shortC_pow, ?_⟩
    · exact ⟨by omega, 6 * h + 5, 0, by decide, ⟨3 * h + 2, by omega⟩, by omega, by omega⟩
    · rw [raw, show (6 * h + 5) / 3 = 2 * h + 1 by omega]
      exact h₃

noncomputable def scaleAt (x : ℕ) : ℝ := exp ((113 / 125 : ℝ) * (log 5 - log x))

private theorem scale_pos (x : ℕ) : 0 < scaleAt x := exp_pos _

private theorem q28_pos_real : (0 : ℝ) < q28 := by
  unfold q28
  norm_num

private theorem coefficient {b f g x y : ℕ}
    (hb : 0 < b) (hf : 0 < f) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (h : b ^ 125 * f ^ 113 ≤ q28 ^ 125 * g ^ 113) (hxy : g * y ≤ f * x) :
    (b : ℝ) * scaleAt x ≤ (q28 : ℝ) * scaleAt y := by
  have hq : (0 : ℝ) < q28 := q28_pos_real
  have hc : (b : ℝ) ^ 125 * (f : ℝ) ^ 113 ≤ (q28 : ℝ) ^ 125 * (g : ℝ) ^ 113 := by
    exact_mod_cast h
  have he : (g : ℝ) * y ≤ (f : ℝ) * x := by exact_mod_cast hxy
  have h₁ := log_le_log (by positivity) hc
  have h₂ := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at h₁
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h₂
  push_cast at h₁
  unfold scaleAt
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul hq.ne' (by positivity),
    log_exp, log_exp]
  linarith only [h₁, h₂]

private theorem main_scale {x : ℕ} (hx : 0 < x) :
    (mainC : ℝ) * scaleAt x ≤ (q28 : ℝ) * scaleAt (4 * x) :=
  coefficient (x := x) (y := 4 * x) (g := 1) (f := 4) (b := mainC)
    (by decide) (by decide) (by decide) hx (by omega) mainC_pow (by omega)

noncomputable def densityWeight (v : ℕ → ℕ) (x : ℕ) : ℝ :=
  raw v x * scaleAt x / raw v 5

theorem RowTable.cap {X : ℕ} {v : ℕ → ℕ} (c : RowTable v) (hX : 0 < X) :
    Capacity X (densityWeight v) ((hRatio : ℝ) * 20 / exp ((113 / 125 : ℝ) * log X)) := by
  have ht : (0 : ℝ) < raw v 5 := Nat.cast_pos.mpr c.tip
  constructor
  · simp [densityWeight, scaleAt, ht.ne']
  · intro x _ hx
    have hx' : 0 < x := by omega
    have hh : (raw v x : ℝ) ≤ hRatio * raw v 5 := by exact_mod_cast c.bound x
    have hs : scaleAt x ≤ 20 / exp ((113 / 125 : ℝ) * log X) := by
      have hh' : (X : ℝ) ≤ 4 * x := by exact_mod_cast hx
      have ht' := log_le_log (by positivity) hh'
      rw [log_mul (by positivity) (by positivity)] at ht'
      rw [scaleAt, le_div_iff₀ (exp_pos _), ← exp_add]
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_exp, show (20 : ℝ) = 4 * 5 by norm_num, log_mul (by positivity) (by positivity)]
      linarith only [ht', log_nonneg (show (1 : ℝ) ≤ 4 by norm_num),
        log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)]
    rw [densityWeight, div_le_iff₀ ht]
    refine (mul_le_mul hh hs (scale_pos x).le (by positivity)).trans_eq ?_
    ring
  · intro x hx _
    have hx' : 0 < x := by omega
    have hq28 : (0 : ℝ) < q28 := q28_pos_real
    have hp := mul_le_mul_of_nonneg_right (main_scale hx') (Nat.cast_nonneg (raw v (4 * x)))
    rcases c.expand hx with h | ⟨h₁, y, b, f, s, hy, hf, hb, hbf, h₂⟩
    · left
      have hr : (q28 : ℝ) * raw v x ≤ mainC * raw v (4 * x) := by exact_mod_cast h
      rw [densityWeight, densityWeight]
      apply div_le_div_of_nonneg_right _ ht.le
      apply le_of_mul_le_mul_left _ hq28
      linarith only [hp, mul_le_mul_of_nonneg_right hr (scale_pos x).le]
    have hy' : 0 < y := s.pos
    have hd := mul_le_mul_of_nonneg_right
      (coefficient hb hf (by decide : 0 < 3) hx' hy' hbf hy) (Nat.cast_nonneg (raw v y))
    have hr : (q28 : ℝ) * raw v x ≤ 220 * (mainC * raw v (4 * x)) := by exact_mod_cast h₁
    have hs : (q28 : ℝ) * raw v x ≤ mainC * raw v (4 * x) + b * (raw v y : ℝ) := by
      exact_mod_cast h₂
    have hlo : densityWeight v x ≤ 220 * densityWeight v (4 * x) := by
      rw [densityWeight, densityWeight, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ ht.le
      apply le_of_mul_le_mul_left _ hq28
      linarith only [hp, mul_le_mul_of_nonneg_right hr (scale_pos x).le]
    have hhi : densityWeight v x ≤ densityWeight v (4 * x) + densityWeight v y := by
      rw [densityWeight, densityWeight, densityWeight, ← add_div]
      apply div_le_div_of_nonneg_right _ ht.le
      apply le_of_mul_le_mul_left _ hq28
      linarith only [hp, hd, mul_le_mul_of_nonneg_right hs (scale_pos x).le]
    rcases le_or_gt (densityWeight v x) (densityWeight v (4 * x)) with hu | hu
    · exact Or.inl hu
    have hw : 0 < densityWeight v x := lt_of_le_of_lt
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (scale_pos _).le) ht.le) hu
    let q := densityWeight v (4 * x) / densityWeight v x
    have hq : densityWeight v x * q = densityWeight v (4 * x) := mul_div_cancel₀ _ hw.ne'
    refine Or.inr ⟨y, q, s, ?_, (div_lt_one hw).mpr hu, hq.le, ?_⟩
    · exact (le_div_iff₀ hw).mpr (by linarith only [hlo])
    · rw [mul_sub, mul_one, hq]
      linarith only [hhi]

end Direction2
