import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Real Finset
noncomputable section
namespace R91
def loss (x : ℝ) := 1 - cos (2 * (π * x))
lemma posLoss (x : ℝ) : 0 ≤ loss x := sub_nonneg.mpr (cos_le_one _)
lemma weak (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1/2) : 8*x^2 ≤ loss x := by
  have e := le_sin_mul (x := 2*x) (by linarith) (by linarith)
  rw [show π/2*(2*x) = π*x by ring] at e
  unfold loss
  rw [cos_two_mul_eq_one_sub]
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*x) e 2]

lemma strong (x : ℝ) (a : 0 ≤ x) (b : x ≤ 1/4) : 16*x^2 ≤ loss x := by
  have e := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show π/4 ∈ Set.Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩)
    (show 0 ≤ 1-4*x by linarith) (show 0 ≤ 4*x by linarith) (by ring)
  simp only [smul_eq_mul, sin_zero, mul_zero, zero_add, sin_pi_div_four] at e
  rw [show 4*x*(π/4) = π*x by ring] at e
  unfold loss
  rw [cos_two_mul_eq_one_sub]
  have t := pow_le_pow_left₀ (by positivity) e 2
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at t
  linarith

lemma large (x : ℝ) (a : 1/4 ≤ x) (b : x ≤ 1/2) : 1 ≤ loss x := by
  unfold loss
  have t := cos_nonpos_of_pi_div_two_le_of_le (x := 2*(π*x))
    (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  linarith

lemma four (p x y z : ℝ) (hp : x ≤ 4*p) (hp' : p ≤ 1/2)
    (a : 1/8 ≤ x) (b : x ≤ 1/2)
    (hy : x ≤ 1/4 → y = 1-4*x) (hz : y ≤ 1/8 → z = 4*y) :
    529/500 ≤ loss p + loss x + loss y + loss z := by
  have t : x^2 ≤ loss p := by
    by_cases h : p ≤ 1/4
    · nlinarith [strong p (by linarith) h, pow_le_pow_left₀ (by linarith : 0 ≤ x) hp 2]
    nlinarith [large p (by linarith) hp']
  by_cases h : 1/4 ≤ x
  · nlinarith [large x h b, posLoss y, posLoss z]
  have u := strong x (by linarith) (by linarith)
  have e := hy (by linarith)
  by_cases h₁ : x ≤ 3/16
  · nlinarith [weak y (by linarith) (by linarith), posLoss z, sq_nonneg (x-3/16),
      show y^2 = (1-4*x)^2 by rw [e]]
  have v := strong y (by linarith) (by linarith)
  by_cases h₂ : x ≤ 7/32
  · nlinarith [posLoss z, sq_nonneg (x-7/32), show y^2 = (1-4*x)^2 by rw [e]]
  have w := hz (by linarith)
  by_cases h₃ : x ≤ 15/64
  · nlinarith [large z (by linarith) (by linarith), posLoss y]
  have s := strong z (by linarith) (by linarith)
  rw [w, e] at s
  rw [e] at v
  rw [w, e]
  nlinarith [sq_nonneg (4369*x-1088)]

structure Distances (x : ℕ → ℝ) : Prop where
  half : ∀ i, x i ≤ 1/2
  grow : ∀ i, x (i+1) ≤ 4*x i
  small : ∀ i, x i ≤ 1/8 → x (i+1) = 4*x i
  mid : ∀ i, 1/8 ≤ x i → x i ≤ 1/4 → x (i+1) = 1-4*x i

theorem block (x : ℕ → ℝ) (H : Distances x) (n : ℕ) (s : ℕ)
    (h : 1 ≤ 4^n*x (s+1)) :
    529/500 ≤ ∑ i ∈ range (n+4), loss (x (s+i)) := by
  suffices ∃ k ≤ n, 1/8 ≤ x (s+k+1) by
    obtain ⟨k,hk,ha⟩ := this
    have t := four _ _ _ _ (H.grow (s+k)) (H.half _) ha (H.half _)
      (H.mid _ ha) (H.small _)
    let f := fun i => loss (x (s+i))
    have l : 529/500 ≤ ∑ i ∈ range 4, f (k+i) := by
      simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, f, ← Nat.add_assoc]
      exact t
    have r := sum_range_add f k 4
    apply le_trans (b := ∑ i ∈ range (k+4), f i)
    · rw [r]
      exact le_add_of_nonneg_of_le (sum_nonneg (fun _ _ => posLoss _)) l
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => posLoss _)
  by_contra! bad
  have e : ∀ i ≤ n, x (s+i+1) = 4^i*x (s+1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [← Nat.add_assoc s i 1, H.small _ (bad i (by omega)).le, ih (by omega), pow_succ]
      ring
  linarith [e n le_rfl, bad n le_rfl]

def dist (t : ℝ) := |t - round t|
lemma same (t : ℝ) : loss (dist t) = loss t := by
  unfold loss dist
  rw [← mul_assoc, ← abs_of_pos (show 0 < 2*π by positivity), ← abs_mul,
    Real.cos_abs, mul_sub, mul_comm _ (↑(round t) : ℝ), cos_sub_int_mul_two_pi, mul_assoc]

lemma uniqueLoss {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : 0 ≤ y)
    (hy' : y ≤ 1/2) (e : loss x = loss y) : x = y := by
  unfold loss at e
  have t := Real.injOn_cos (show 2*(π*x) ∈ Set.Icc 0 π from
    ⟨by positivity, by nlinarith [pi_pos]⟩) (show 2*(π*y) ∈ Set.Icc 0 π from
    ⟨by positivity, by nlinarith [pi_pos]⟩) (sub_right_injective e)
  exact mul_left_cancel₀ pi_pos.ne' (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) t)

lemma nextLoss (t : ℝ) : loss (dist (4*t)) = loss (4*dist t) := by
  rw [same]
  have h := same t
  unfold loss at *
  have e : cos (2*(π*dist t)) = cos (2*(π*t)) := by linarith
  rw [show 2*(π*(4*t)) = 2*(2*(2*(π*t))) by ring,
      show 2*(π*(4*dist t)) = 2*(2*(2*(π*dist t))) by ring]
  simp only [cos_two_mul, e]

lemma orbit (θ : ℝ) : Distances (fun i => dist (4^i*θ)) := by
  have sm (t : ℝ) (h : dist t ≤ 1/8) : dist (4*t) = 4*dist t :=
    uniqueLoss (abs_nonneg _) (abs_sub_round _) (mul_nonneg (by norm_num) (abs_nonneg _))
      (by linarith) (nextLoss t)
  constructor
  · exact fun _ => abs_sub_round _
  · intro i
    rw [pow_succ', mul_assoc]
    by_cases h : dist (4^i*θ) ≤ 1/8
    · exact (sm _ h).le
    exact (abs_sub_round _).trans (by linarith)
  · intro i h
    rw [pow_succ', mul_assoc]
    exact sm _ h
  · intro i ha hb
    rw [pow_succ', mul_assoc]
    apply uniqueLoss (abs_nonneg _) (abs_sub_round _) (by linarith) (by linarith)
    change loss (dist (4*(4^i*θ))) = _
    rw [nextLoss]
    unfold loss
    rw [show 2*(π*(1-4*dist (4^i*θ))) = 2*π-2*(π*(4*dist (4^i*θ))) by ring, cos_two_pi_sub]

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 4096 in
lemma growth (h n : ℕ) (a : 793*h ≤ 1000*n) : (3:ℝ)^h ≤ 4^n := by
  suffices (3^h:ℕ) ≤ 4^n by exact_mod_cast this
  have e : (3^h:ℕ)^1000 ≤ (4^n)^1000 := by
    rw [← pow_mul, ← pow_mul, mul_comm h, pow_mul, mul_comm n]
    exact (Nat.pow_le_pow_left (by decide : 3^1000 ≤ 4^793) h).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) a)
  by_contra! bad
  exact (not_lt_of_ge e) (Nat.pow_lt_pow_left bad (by decide))

theorem rationalBlock (θ : ℝ) (h n s : ℕ) (a : 793*h ≤ 1000*n)
    (m : ℤ) (eq : 3^h*(4^(s+1)*θ) = (m:ℝ)) (hm : ¬ (3:ℤ)^h ∣ m) :
    529/500 ≤ ∑ i ∈ range (n+4), loss (4^(s+i)*θ) := by
  let t := 4^(s+1)*θ
  have bound : 1 ≤ |m - (3:ℤ)^h * round t| := by
    have nz : m - (3:ℤ)^h * round t ≠ 0 :=
      sub_ne_zero.mpr (fun e => hm ⟨round t,e⟩)
    exact Int.add_one_le_of_lt (abs_pos.mpr nz)
  have b : (1:ℝ) ≤ |(m:ℝ) - 3^h * (round t:ℝ)| := by exact_mod_cast bound
  rw [← eq, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ)<3^h by positivity)] at b
  have e := block _ (orbit θ) n s
    (b.trans (mul_le_mul_of_nonneg_right (growth h n a) (abs_nonneg _)))
  simpa only [same] using e
end R91

namespace R91
theorem row (θ : ℝ) (h n M : ℕ) (a : 793*h ≤ 1000*n)
    (valid : ∀ s : ℕ, ∃ m : ℤ, 3^h*(4^(s+1)*θ) = (m:ℝ) ∧ ¬ (3:ℤ)^h ∣ m) :
    529/500*((M:ℝ)-(n+4)) ≤ (n+4:ℝ)*∑ i ∈ range M, loss (4^i*θ) := by
  let f := fun i : ℕ => loss (4^i*θ)
  have parts (k : ℕ) : (k:ℝ)*(529/500) ≤ ∑ i ∈ range (k*(n+4)), f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨m,eq,hm⟩ := valid (k*(n+4))
      rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (rationalBlock θ h n _ a m eq hm)
  let k := M/(n+4)
  have b : (k:ℝ)*(529/500) ≤ ∑ i ∈ range M, f i :=
    (parts k).trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_mul_le_self _ _))
      (fun _ _ _ => posLoss _))
  have rem : (M:ℝ) < (k+1:ℝ)*(n+4:ℝ) := by
    exact_mod_cast (show M < (k+1)*(n+4) from
      (Nat.div_lt_iff_lt_mul (by omega : 0 < n+4)).mp (Nat.lt_succ_self k))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ n+4))
  linarith
end R91
