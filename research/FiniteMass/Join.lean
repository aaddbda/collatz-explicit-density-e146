import Bridge
import Weights
open Finset ZMod
noncomputable section
namespace R91

lemma flatten (f : ℕ → ℝ) (u : Equiv.Perm (Fin 9)) (n : ℕ) :
    (∑ i ∈ range n, ∑ r : Fin 9, f (9*i+(u r).val)) = ∑ i ∈ range (9*n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => f (9*n+i))]
    exact Equiv.sum_comp u (fun i => f (9*n+i.val))

lemma long (D h : ℕ) (d : 1000000 ≤ D) (a : D < 2*h) : 32*D < 3^h := by
  have b : ∀ k : ℕ, 10 ≤ k → 64*k < 3^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have := b h (by omega)
  omega

variable {N : ℕ} [NeZero N]
def F (c : Fin 9 → ℕ → ZMod N) (k : ZMod N) (i j : ℕ) :=
  ∑ r, (1-(stdAddChar ((c r i-c r j)*k)).re)

def Restrict (L : ℕ) (c : Fin 9 → ℕ → ZMod N) (r : Fin 9) (i : Fin L) := c r i.val

def Phase (c : Fin 9 → ℕ → ZMod N) (k : ZMod N) (D L : ℕ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ h ≤ D ∧ ∃ u : Equiv.Perm (Fin 9),
    ∀ m ∈ good L h, ∃ θ : ℝ,
    (∀ i : ℕ, i < L-m → ∀ r : Fin 9,
      1-(stdAddChar ((c r i-c r (i+m))*k)).re = loss (4^(9*i+(u r).val)*θ)) ∧
    ∀ s : ℕ, ∃ z : ℤ, 3^h*(4^(s+1)*θ) = (z:ℝ) ∧ ¬ (3:ℤ)^h ∣ z

theorem joined (D L : ℕ) (hd : 1000000 ≤ D) (el : L = 32*D)
    (c : Fin 9 → ℕ → ZMod N) (e : ZMod N ≃ ZMod N)
    (f : ZMod N → ℂ) (hf : ∑ x, f x = 0)
    (ph : ∀ k : ZMod N, k ≠ 0 → Phase c k D L) :
    (∑ r, ∑ x, ‖pull (Restrict L c) e f r x‖^2) / 9 ≤
      (1-53/(40*(D:ℝ))) * ∑ x, ‖f x‖^2 := by
  apply pullBound _ _ _ hf (by omega)
  intro k hk
  obtain ⟨h,hh,hh',u,rows⟩ := ph k hk
  have eq : (∑ r, ∑ i : Fin L, ∑ j : Fin L,
      (1-(stdAddChar ((Restrict L c r i-Restrict L c r j)*k)).re)) =
      ∑ i ∈ range L, ∑ j ∈ range L, F c k i j := by
    rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [sum_comm, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [eq]
  let n := (793*h+999)/1000
  apply aggregate D L n h (by omega) el (by unfold n; omega) (good L h)
    (filter_subset _ _) (weights L D h n hd el hh hh' (by unfold n; omega)
      (by rw [el]; exact long D h hd))
  · intro i j
    apply sum_nonneg
    intro r _
    apply sub_nonneg.mpr
    exact (Complex.re_le_norm _).trans (by simp [stdAddChar_apply])
  · intro i j
    apply sum_congr rfl
    intro r _
    rw [← neg_sub (c r j), neg_mul, AddChar.map_neg_eq_conj, Complex.conj_re]
  · intro i
    simp [F]
  · intro m hm
    obtain ⟨θ,t,v⟩ := rows m hm
    refine ⟨θ, ?_, v⟩
    rw [← flatten (fun i => loss (4^i*θ)) u]
    exact sum_congr rfl (fun i hi => sum_congr rfl (fun r _ => t i (mem_range.mp hi) r))
end R91
