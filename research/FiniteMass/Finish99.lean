import Parse99
import Route99
open R91 R93 R96 R98 Finset
noncomputable section
namespace R99

lemma distCenter (p : Param) (k : ℕ) :
    ∑ x, ‖(3:ℂ)^(k+2)*dist p (k+1) x-1‖^2 =
      (3:ℝ)^(k+2) * ∑ i ∈ range (k+2), fullBand p (k+1-i) := by
  have t := partialEnergy p (5*3^212) (17*3^212) 18 (k+1) (3^215)
    (by decide) (by decide) (by decide)
  have a := mass p (5*3^212) (17*3^212) 18 (k+1) (3^215)
    (by decide) (by decide) (by decide)
  have e : 3*(17*3^212)=17*3^213 := by decide
  rw [e] at a t
  unfold dist
  rw [centered _ a,t,add_sub_cancel_right]
  exact congrArg ((3:ℝ)^(k+2) * ·) (sum_range_reflect (fullBand p) (k+2)).symm

lemma distinct (k : ℕ) : Function.Injective (fun i : Fin (3^k) => endCode k i.val) := by
  intro i j e
  apply Fin.ext
  have a := (endEq k i.val j.val).mp e
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using a

lemma restricted (p : Param) (k : ℕ) (r : Fin (3^k) → ℝ)
    (hr : ∀ i, (r i:ℂ) = (3:ℂ)^(k+2)*dist p (k+1) (endCode k i.val)) :
    avg (fun i => (r i-1)^2) ≤ 9 * ∑ i ∈ range (k+2), fullBand p (k+1-i) := by
  let f := fun x => ‖(3:ℂ)^(k+2)*dist p (k+1) x-1‖^2
  have a (i : Fin (3^k)) : (r i-1)^2 = f (endCode k i.val) := by
    unfold f
    rw [← hr i,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have t : ∑ i : Fin (3^k), f (endCode k i.val) ≤ ∑ x, f x := by
    rw [← sum_image (f:=f) (distinct k).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  unfold avg
  simp_rw [a]
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  refine t.trans ?_
  unfold f
  rw [distCenter,pow_add (3:ℝ) k 2]
  exact le_of_eq (by ring)

lemma lowDigit (h k : ℕ) (v : X (h+k)) (i : Fin (3^k)) :
    (splitD h k v).1 = i ↔ v.val%3^k=i.val := by
  rw [splitVal h k v,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (splitD h k v).1.isLt,Fin.ext_iff]

def Compare (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k))) :=
  ∀ b x, ∃ (r : Fin 9) (z : ℕ),
    avg (fun i => (rho D h k (K b) x i-1)^2) ≤
      9 * ∑ i ∈ range (k+2), fullBand (entry b r z) (k+1-i)

theorem compare (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k)))
    (a : ∀ b, Linked D (h+k) k b (K b)) : Compare D h k K := by
  intro b x
  obtain ⟨r,z,t⟩ := a b x
  refine ⟨r,z,restricted _ _ _ ?_⟩
  intro i
  unfold rho
  simp_rw [lowDigit]
  rw [Complex.ofReal_mul,t]
  change (↑(Fintype.card (Fin (3^k)):ℝ):ℂ)*_ = _
  rw [Fintype.card_fin]
  push_cast
  rw [pow_add (3:ℂ) k 2]
  ring

theorem comparison : R98.Remaining :=
  compare _ high 408 _ (routePoint _ _ (Nat.le_add_left _ _))

theorem path99 : PathBound high 408 := path98 comparison
theorem low99 : Low (high+408+22) high 408 (route (high+408)) (actual high 408) :=
  R97.low97 path99
theorem boost99 : Guarantee (high+408+22) high 408 (route (high+408)) :=
  boost98 comparison
theorem done99 : Goal high 408 := done98 comparison
#print axioms comparison
#print axioms path99
#print axioms low99
#print axioms boost99
#print axioms done99
