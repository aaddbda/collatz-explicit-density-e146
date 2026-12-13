import Join
import Mathlib.NumberTheory.Multiplicity
open Finset ZMod
noncomputable section
namespace R91
lemma lte (m h : ℕ) (hm : ¬ 3^h ∣ m) :
    ∃ w : ℕ, 4^(9*m) = 1+27*w ∧ ¬ 3^h ∣ w := by
  have t := Nat.emultiplicity_pow_sub_pow (p:=3) (by decide) (by decide)
    (x:=4^9) (y:=1) (by decide) (by decide) m
  rw [← pow_mul, one_pow, emultiplicity_eq_of_dvd_of_not_dvd
    (k:=3) (by decide : 3^3 ∣ 4^9-1) (by decide)] at t
  have d : 3^3 ∣ 4^(9*m)-1 := by
    rw [pow_dvd_iff_le_emultiplicity, t]
    exact le_self_add
  obtain ⟨w,hw⟩ := d
  refine ⟨w, by have : 0 < 4^(9*m) := by positivity
                omega, ?_⟩
  intro v
  have bad : 3^(3+h) ∣ 4^(9*m)-1 := by
    rw [hw, pow_add]
    exact mul_dvd_mul_left _ v
  rw [pow_dvd_iff_le_emultiplicity, t, Nat.cast_add, ENat.add_le_add_iff_left (by simp)] at bad
  exact hm (pow_dvd_iff_le_emultiplicity.mpr bad)

lemma reduced (D : ℕ) (k : ZMod (3^D)) (hk : k ≠ 0) :
    ∃ h a : ℕ, 0 < h ∧ h ≤ D ∧ ¬3 ∣ a ∧ k.val*3^h = a*3^D := by
  obtain ⟨b,a,ha,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show k.val ≠ 0 by simpa using hk) 3 (by decide)
  have hb : b < D := by
    by_contra! bad
    have v : 3^D ∣ k.val := e.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 bad) _
    exact (k.val_lt).not_ge (Nat.le_of_dvd (by simpa using hk) v)
  refine ⟨D-b,a,by omega,by omega,ha,?_⟩
  rw [e, mul_comm (3^b), mul_assoc, ← pow_add, Nat.add_sub_of_le hb.le]

lemma charLoss (D h : ℕ) (k : ZMod (3^D)) (a : ℕ) (e : k.val*3^h = a*3^D)
    (b : ℕ) : 1-(stdAddChar ((b : ZMod (3^D))*k)).re = loss (b*a/(3:ℝ)^h) := by
  have r : (k.val:ℝ)*3^h = (a:ℝ)*3^D := by exact_mod_cast e
  have z : (k.val:ℂ)*3^h = (a:ℂ)*3^D := by exact_mod_cast r
  rw [show (b : ZMod (3^D))*k = ((↑(b*k.val):ℤ):ZMod (3^D)) by simp, stdAddChar_coe]
  unfold loss
  rw [← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 3
  field_simp
  linear_combination (b:ℂ) * z

theorem actualPhase (D L : ℕ) (c : Fin 9 → ℕ → ℤ) (u : Equiv.Perm (Fin 9))
    (A : Fin 9 → ℤ)
    (offset : ∀ r j, 27*c r j = A r - 4^(9*j+(u r).val+1))
    (k : ZMod (3^D)) (hk : k ≠ 0) :
    Phase (fun r j => (c r j : ZMod (3^D))) k D L := by
  obtain ⟨h,a,hp,hd,ha,e⟩ := reduced D k hk
  refine ⟨h,hp,hd,u,?_⟩
  intro m hm
  obtain ⟨w,hw,hw'⟩ := lte m h (mem_filter.mp hm).2
  refine ⟨4*w*a/(3:ℝ)^h,?_,?_⟩
  · intro i _ r
    let b := 9*i+(u r).val
    have v : c r i - c r (i+m) = ((4^(b+1)*w:ℕ):ℤ) := by
      apply mul_left_cancel₀ (show (27:ℤ) ≠ 0 by decide)
      rw [mul_sub, offset, offset, show 9*(i+m)+(u r).val+1 = b+1+9*m by unfold b; omega,
        pow_add (4:ℤ) (b+1), show (4:ℤ)^(9*m) = 1+27*w by exact_mod_cast hw]
      push_cast
      unfold b
      ring
    rw [← Int.cast_sub, v, Int.cast_natCast, charLoss D h k a e]
    push_cast
    rw [pow_succ]
    unfold b
    congr 1
    ring
  · intro s
    refine ⟨↑(4^(s+1)*(4*w*a):ℕ),?_,?_⟩
    · push_cast
      field_simp
    · suffices ¬ 3^h ∣ (4^(s+1)*(4*w*a):ℕ) by exact_mod_cast this
      intro dv
      have cp : Nat.Coprime 3 4 := by decide
      have ca : Nat.Coprime 3 a := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ha
      have t := (cp.pow h (s+1)).dvd_of_dvd_mul_left dv
      rw [mul_comm _ a] at t
      have t' := (ca.pow_left h).dvd_of_dvd_mul_left t
      exact hw' ((cp.pow_left h).dvd_of_dvd_mul_left t')
end R91
