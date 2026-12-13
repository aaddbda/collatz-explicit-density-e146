import FiniteAvg
open Finset R91
noncomputable section
namespace R93
variable {U L H : Type} [Fintype U] [Fintype H] [Fintype L]
def proj (e : U ≃ L × H) (f : U → ℝ) (u : U) :=
  avg (fun h => f (e.symm ((e u).1,h)))

def diff (e : U ≃ L × H) (f : U → ℝ) (u : U) := f u - proj e f u

lemma centered [Nonempty H] (e : U ≃ L × H) (f : U → ℝ) : avg (diff e f) = 0 := by
  rw [prod e]
  simp only [diff, proj, Equiv.apply_symm_apply]
  have t (g : H → ℝ) : avg (fun h => g h - avg g) = 0 := by
    have u := constAvg (A := H) (avg g)
    unfold avg at *
    rw [sum_sub_distrib, sub_div, u, sub_self]
  have v (l : L) := t (fun h => f (e.symm (l,h)))
  simp_rw [v]
  simp [avg]

lemma energyDiff [Nonempty L] [Nonempty H] (e : U ≃ L × H) (f : U → ℝ) :
    avg (fun x => diff e f x ^ 2) ≤ avg (fun x => f x ^ 2) := by
  rw [prod e, prod e (fun x => f x ^ 2)]
  apply mono
  intro l
  simp only [diff, proj, Equiv.apply_symm_apply]
  let g := fun h => f (e.symm (l,h))
  change avg (fun h => (g h - avg g)^2) ≤ avg (fun h => g h^2)
  have t := linear (fun h => g h^2) g 1 (-2*avg g) (avg g^2)
  rw [show (fun h => (g h - avg g)^2) = (fun h => 1*g h^2+(-2*avg g)*g h+avg g^2)
    from funext (fun _ => by ring), t]
  nlinarith [sq_nonneg (avg g)]

def tailF {D : ℕ} (K : Kernel (X D) U) (e : U ≃ L × H) (f : U → ℝ) (x : X D) : ℂ :=
  ↑(K.run f x - K.run (proj e f) x)

lemma avgCast (D : ℕ) (v : X D → ℝ) : mean D (fun x => (v x : ℂ)) = (avg v : ℂ) := by
  unfold mean avg
  rw [ZMod.card]
  push_cast
  rfl

theorem transfer [Nonempty L] [Nonempty H] {D : ℕ} (K : Kernel (X D) U) (e : U ≃ L × H) (f : U → ℝ) :
    mean D (tailF K e f) = 0 ∧
    variance D (tailF K e f) ≤ avg (fun y => f y^2) := by
  have t : tailF K e f = (fun x => (K.run (diff e f) x : ℂ)) := by
    funext x
    unfold tailF diff
    rw [K.sub]
  rw [t]
  have m : mean D (fun x => (K.run (diff e f) x : ℂ)) = 0 := by
    rw [avgCast, K.uniform, centered, Complex.ofReal_zero]
  refine ⟨m,?_⟩
  unfold variance energyMean
  simp only [m, sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have b := mono (K.square (diff e f))
  rw [K.uniform] at b
  have z := b.trans (energyDiff e f)
  unfold avg at z
  rw [ZMod.card] at z
  push_cast at z
  exact z
#print axioms transfer
end R93
