import Exceptions
open Finset R91
noncomputable section
namespace R93
variable {A B C I : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [Fintype C] [Nonempty C] [Fintype I] [Nonempty I]

def avg {U : Type} [Fintype U] (f : U → ℝ) := (∑ x, f x) / Fintype.card U

lemma constAvg (a : ℝ) : avg (fun _ : A => a) = a := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

lemma linear (f g : A → ℝ) (a b c : ℝ) :
    avg (fun x => a*f x + b*g x + c) = a*avg f + b*avg g + c := by
  have h := constAvg (A := A) c
  unfold avg at *
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, add_div, h, add_div,
    mul_div_assoc, mul_div_assoc]

lemma mono {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

omit [Nonempty A] [Nonempty B] in
lemma swap (f : A → B → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

omit [Nonempty A] [Nonempty B] [Nonempty C] in
lemma prod (e : A ≃ B × C) (f : A → ℝ) :
    avg f = avg (fun b => avg (fun c => f (e.symm (b,c)))) := by
  unfold avg
  rw [← e.symm.sum_comp f, Fintype.sum_prod_type, Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul, ← sum_div, ← div_mul_eq_div_div]; ring

omit [Nonempty A] in
lemma perm (e : Equiv.Perm A) (f : A → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp]

lemma jensen (f : A → ℝ) : avg f ^ 2 ≤ avg (fun x => f x ^ 2) := by
  have h := mono (f := fun _ : A => 0) (g := fun x => 1*f x^2 + (-2*avg f)*f x + avg f^2)
    (fun x => by nlinarith [sq_nonneg (f x - avg f)])
  rw [constAvg, linear (fun x => f x^2) f] at h
  linarith

structure Kernel (U V : Type) [Fintype U] [Fintype V] where
  run : (V → ℝ) → U → ℝ
  uniform : ∀ f, avg (run f) = avg f
  square : ∀ f x, run f x ^ 2 ≤ run (fun y => f y ^ 2) x
  sub : ∀ f g x, run (fun y => f y - g y) x = run f x - run g x
  path : U → V → Prop
  attainable : ∀ f x a, a < run f x → ∃ y, path x y ∧ a < f y

def sample (w : I → A → B) (h : ∀ i f, avg (fun x => f (w i x)) = avg f) : Kernel A B where
  run f x := avg (fun i => f (w i x))
  uniform f := by rw [swap (fun x i => f (w i x))]; simp_rw [h]; exact constAvg _
  square f x := jensen _
  sub f g x := by simp only [avg, sum_sub_distrib, sub_div]
  path x y := ∃ i, w i x = y
  attainable f x a t := by
    by_contra! bad
    have b := mono (f := fun i => f (w i x)) (g := fun _ => a) (fun i => bad _ ⟨i,rfl⟩)
    rw [constAvg] at b
    exact t.not_ge b

def combine (K : Kernel A B) (L : Kernel B C) : Kernel A C where
  run f := K.run (L.run f)
  uniform f := by rw [K.uniform,L.uniform]
  square f x := by
    apply le_trans (K.square _ x)
    have m : ∀ u v : B → ℝ, (∀ b, u b ≤ v b) → K.run u x ≤ K.run v x := by
      intro u v huv
      by_contra! bad
      have r : 0 < K.run (fun y => u y - v y) x := by rw [K.sub]; linarith
      obtain ⟨y,_,hy⟩ := K.attainable _ _ _ r
      exact (sub_nonpos.mpr (huv y)).not_gt hy
    exact m _ _ (L.square f)
  sub f g x := by
    rw [show L.run (fun y => f y - g y) = (fun z => L.run f z - L.run g z) from funext (L.sub f g), K.sub]
  path x z := ∃ y, K.path x y ∧ L.path y z
  attainable f x a h := by
    obtain ⟨y,py,hy⟩ := K.attainable _ _ _ h
    obtain ⟨z,pz,hz⟩ := L.attainable _ _ _ hy
    exact ⟨z,⟨y,py,pz⟩,hz⟩

def splitD (h k : ℕ) : X (h+k) ≃ Fin (3^k) × X h :=
  (ZMod.finEquiv _).symm.toEquiv.trans
    ((finCongr (pow_add 3 h k)).trans (finProdFinEquiv.symm.trans
      ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv _).toEquiv))))

def affine (h a : ℕ) (b : ℕ) : Equiv.Perm (X h) :=
  (Units.mulLeft (ZMod.unitOfCoprime (2^a)
    ((show Nat.Coprime 2 3 by decide).pow _ _))).trans (Equiv.addRight (b : X h))

def layer (h k : ℕ) (e : I → Fin (3^k) → Equiv.Perm (X h)) : Kernel (X (h+k)) (X h) :=
  sample (fun i x => e i (splitD h k x).1 (splitD h k x).2) (by
    intro i f
    rw [prod (splitD h k)]
    simp only [Equiv.apply_symm_apply]
    simp_rw [perm]
    exact constAvg _)
end R93
