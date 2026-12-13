import Exact93
open R91 Finset ZMod
open scoped FourierTransform
noncomputable section
namespace R93
variable {N T : ℕ} [NeZero N]

theorem blockEnergy (F : Fin T → ZMod N → ℝ) (Z : ZMod N → ℝ)
    (w : Fin T → ZMod N → ℂ) (B : ℝ)
    (cap : ∀ i x, 0 ≤ F i x ∧ F i x ≤ 1001/1000)
    (mass : ∑ i, ∑ x, F i x ≤ N)
    (dec : ∀ i k, ‖w i k‖^2 ≤ B)
    (spec : ∀ k, 𝓕 (fun x => (Z x : ℂ)) k =
      ∑ i, 𝓕 (fun x => (F i x : ℂ)) k * w i k) (hb : 0 ≤ B) :
    avg (fun x => Z x ^ 2) ≤ T*(1001/1000:ℝ)*B := by
  have ck (k : ZMod N) :
      ‖𝓕 (fun x => (Z x : ℂ)) k‖^2 ≤
      (T*B)*∑ i, ‖𝓕 (fun x => (F i x : ℂ)) k‖^2 := by
    rw [spec]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simp only [norm_mul]
    apply (sum_mul_sq_le_sq_mul_sq univ
      (fun i => ‖𝓕 (fun x => (F i x : ℂ)) k‖) (fun i => ‖w i k‖)).trans
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using sum_le_card_nsmul univ (fun i => ‖w i k‖^2) B (fun i _ => dec i k)
  have total := sum_le_sum (s := univ) (fun k _ => ck k)
  rw [energy, ← mul_sum, sum_comm (s := univ (α := ZMod N))] at total
  simp only [energy, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sum] at total
  have small : ∑ i, ∑ x, F i x ^ 2 ≤ (1001/1000:ℝ)*N := by
    apply le_trans _ (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 1001/1000))
    simp_rw [mul_sum]
    exact sum_le_sum (fun i _ => sum_le_sum (fun x _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (cap i x).2 (cap i x).1))
  have hn : 0 < N := NeZero.pos N
  unfold avg
  rw [ZMod.card, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
  apply total.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small
    (by positivity : (0:ℝ) ≤ N)) (by positivity : (0:ℝ) ≤ T*B)).trans
  exact le_of_eq (by ring)
#print axioms blockEnergy

structure Block (a : ℝ) (h : ℕ) where
  u : ℕ
  base : 2^55 ≤ h
  up : u^2 ≤ 793*h/1000+2*u+1
  F : Fin (40*u+1) → X h → ℝ
  Z : X h → ℝ
  w : Fin (40*u+1) → X h → ℂ
  B : ℝ
  cap : ∀ i x, 0 ≤ F i x ∧ F i x ≤ 1001/1000
  mass : ∑ i, ∑ x, F i x ≤ (3:ℝ)^h
  dec : ∀ i k, ‖w i k‖^2 ≤ B
  spec : ∀ k, 𝓕 (fun x => (Z x : ℂ)) k =
      ∑ i, 𝓕 (fun x => (F i x : ℂ)) k * w i k
  hb : 0 ≤ B
  bound : B^5*(↑(max (2^55) (95*h/100)+1-793*h/1000):ℝ)^17 ≤ (535450934240100:ℝ)^17
  restrict : a ≤ 9*avg (fun x => Z x^2)

theorem bandOfBlock {a : ℝ} {h : ℕ} (P : Block a h) (ha : 0 ≤ a) :
    a^10*(157*(h:ℝ))^34 ≤ 324^10*(h:ℝ)^5*(535450934240100000:ℝ)^34 := by
  have m := blockEnergy P.F P.Z P.w P.B P.cap (by push_cast; exact P.mass) P.dec P.spec P.hb
  push_cast at m
  let K : ℝ := 9*(1001/1000*(40*P.u+1))
  have t : a ≤ K * P.B := by
    unfold K
    linarith only [P.restrict,m]
  apply bandReduction h _ P.base P.up a ha
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha t 5) (by positivity))
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left P.bound (show 0 ≤ K^5 by unfold K; positivity)
#print axioms bandOfBlock
end R93
namespace R93
structure Raw {U : Type} [Fintype U] (f : U → ℝ) where
  n : ℕ
  count : n ≤ 494
  height : ℕ → ℕ
  base : 2^55 ≤ height 0
  grow : ∀ i, i+1 < n → (height i:ℝ) ≤ height (i+1)*(95/100)
  l : ℕ → ℕ
  b : ℕ → ℕ
  fibers : ∀ i, U ≃ Fin (l i) × Fin (b i + 1)
  Q : ℕ → U → ℝ
  D : ℕ → U → ℝ
  coarse : ∀ x, Q 0 x ≤ 6767925125
  top : ∀ x, f x ≤ Q n x + D n x
  nested : ∀ i < n, ∀ x, proj (fibers i) (Q (i+1)) x ≤ Q i x + D i x
  adapted : ∀ i j, i < j → j < n → ∀ x y, (fibers j x).1 = (fibers j y).1 →
    diff (fibers i) (Q (i+1)) x = diff (fibers i) (Q (i+1)) y
  blocks : ∀ i, i < n → Block (avg (fun x => diff (fibers i) (Q (i+1)) x ^ 2)) (height i)
  cap : ∀ x, f x ≤ 2^60
  pos : ∀ i ≤ n, ∀ x, 0 ≤ D i x
  clockBad : ∀ i ≤ n, avg (D i) ≤ 9/2^133

def reduce {U : Type} [Fintype U] {f : U → ℝ} (R : Raw f) : Inputs f where
  n := R.n
  count := R.count
  height i := R.height i
  base := by exact_mod_cast R.base
  grow := R.grow
  l := R.l
  b := R.b
  fibers := R.fibers
  Q := R.Q
  D := R.D
  coarse := R.coarse
  top := R.top
  nested := R.nested
  adapted := R.adapted
  spectral i hi := bandOfBlock (R.blocks i hi) (by unfold avg; positivity)
  cap := R.cap
  pos := R.pos
  clockBad := R.clockBad

theorem fromBlocks (h N n : ℕ) (R : Raw (fieldX h N n)) :
    avg (fun x => fieldX h N n x ^ 2) < 84000^2 :=
  moment h N n (peel (reduce R))
#print axioms fromBlocks
end R93
namespace R93
-- Flatten a full modulus into nine low-digit classes; extra digits are uniform.
theorem restriction {U V W : Type} [Fintype U] [Nonempty U] [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] (e : V ≃ Fin 9 × W) (g : V → ℝ)
    (u : U → W) (uni : ∀ p : W → ℝ, avg (fun x => p (u x)) = avg p)
    (r : Fin 9) :
    avg (fun x => g (e.symm (r,u x)) ^ 2) ≤ 9*avg (fun x => g x ^ 2) := by
  rw [uni (fun w => g (e.symm (r,w))^2), prod e]
  let p := fun i => avg (fun w => g (e.symm (i,w))^2)
  change p r ≤ 9*avg p
  have t : ∀ i ∈ univ, 0 ≤ p i := by intro i _; unfold p avg; positivity
  unfold avg
  rw [Fintype.card_fin, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
  exact single_le_sum t (mem_univ _)
#print axioms restriction
end R93
