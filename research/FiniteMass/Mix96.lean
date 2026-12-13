import Local96
open CollatzPosDens Finset R91 R93 R95
noncomputable section
namespace R96
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

def Mix (K : Kernel U V) := ∀ (k : ℕ) (a : I k → ℝ) (f : I k → V → ℝ) (x : U),
  K.run (fun v => ∑ i, a i * f i v) x = ∑ i, a i * K.run (f i) x

lemma samples {A : Type} [Fintype A] [Nonempty A] [Nonempty U] [Nonempty V]
    (w : A → U → V) (h : ∀ i f, avg (fun x => f (w i x)) = avg f) :
    Mix (sample w h) := by
  intro k a f x
  simp only [sample,avg]
  rw [sum_comm,sum_div]
  simp only [← mul_sum,mul_div_assoc]

lemma composed [Nonempty U] [Nonempty V] [Nonempty W] {K : Kernel U V} {L : Kernel V W}
    (a : Mix K) (b : Mix L) : Mix (combine K L) := by
  intro k c f x
  simp only [combine,funext (b k c f)]
  exact a k c (fun i => L.run (f i)) x

lemma along (h m n : ℕ) : Mix (repeatK h m n) := by
  induction n with
  | zero => rw [repeatK]; apply samples
  | succ n ih =>
    rw [repeatK]
    apply composed _ ih
    unfold rotateK layer
    apply samples

lemma anchorMix (h m : ℕ) : Mix (anchorK h m) := by unfold anchorK layer; apply samples
lemma rotMix {q : ℕ} [NeZero q] (P : Turn q) (h e t m : ℕ) : Mix (rotateK P h e t m) := by
  unfold rotateK layer; apply samples

lemma routing (h : ℕ) (b : Branch) : Mix (route h b) := by
  unfold route
  apply composed
  · exact anchorMix _ _
  apply composed
  · exact rotMix _ _ _ _ _
  exact composed (along _ _ _) (rotMix _ _ _ _ _)

#print axioms routing
