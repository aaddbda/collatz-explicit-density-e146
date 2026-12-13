import Operator
open ZMod
namespace R91
noncomputable def b (r : Fin 9) (j : ℕ) := 2*(9*j+(perm r).val+1)

lemma bRange (L : ℕ) (r : Fin 9) (j : Fin L) :
    0 < b r j.val ∧ b r j.val < E L := by
  unfold b E
  omega

lemma walk (L : ℕ) (r : Fin 9) (j : Fin L) (z : ℤ) :
    ∃ y : ℤ, 3*y = 2^(E L-b r j.val)*(1+3*(9*z+r.val))-1 ∧
      3*(1+3*(2^E L*z+c L r j.val)) = 2^b r j.val*y-1 := by
  let x := 1+3*(9*z+r.val)
  let m := 2^(E L-b r j.val)*x-1
  have t : (2:ℤ)^b r j.val * m = 3*(3*(1+3*(2^E L*z+c L r j.val))+1) := by
    unfold m x
    rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (bRange L r j).2.le]
    have eq := offset L r j.val
    unfold A at eq
    unfold b
    rw [pow_mul, show (2:ℤ)^2 = 4 by norm_num]
    linear_combination -eq
  have d : (3:ℤ) ∣ m := by
    have p : Prime (3:ℤ) := by norm_num; decide
    exact (p.dvd_or_dvd (show (3:ℤ) ∣ 2^b r j.val * m from ⟨_,t⟩)).resolve_left
      (fun q => (by decide : ¬(3:ℤ) ∣ 2) (p.dvd_of_dvd_pow q))
  obtain ⟨y,hy⟩ := d
  refine ⟨y,hy.symm,?_⟩
  rw [hy] at t
  linarith
lemma valFin {n : ℕ} [NeZero n] (v : Fin n) : ((ZMod.finEquiv n) v).val = v.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl


lemma splitVal (D : ℕ) (u : X (D+2)) :
    u.val = (split D u).1.val + 9*(split D u).2.val := by
  have e := finProdFinEquiv_apply_val (m:=3^D) (n:=9)
    (finProdFinEquiv.symm (finCongr (show 3^(D+2) = 3^D*9 by rw [pow_add]; rfl)
      ((ZMod.finEquiv _).symm u)))
  rw [Equiv.apply_symm_apply] at e
  let p := finProdFinEquiv.symm (finCongr (show 3^(D+2) = 3^D*9 by rw [pow_add]; rfl) ((ZMod.finEquiv _).symm u))
  change ((ZMod.finEquiv _).symm u).val = p.2.val + 9*p.1.val at e
  change u.val = p.2.val + 9*((ZMod.finEquiv _) p.1).val
  rw [valFin, ← e, ← valFin, RingEquiv.apply_symm_apply]

lemma scaleSpec (D L : ℕ) (z : X D) :
    scale D L z = (2:X D)^E L*z := by
  change ((↑(2^E L:ℕ)):X D)*z = _
  push_cast
  rfl

theorem termWalk (D : ℕ) (u : X (D+2)) (j : Fin (32*D)) :
    let r := (split D u).1
    let z := (split D u).2
    let L := 32*D
    ∃ y v : ℤ, 3*y = 2^(E L-b r j.val)*(1+3*u.val)-1 ∧
      3*(1+3*v) = 2^b r j.val*y-1 ∧
      (v : X D) = scale D L z + (c L r j.val : X D) := by
  let r := (split D u).1
  let z := (split D u).2
  obtain ⟨y,hy,hv⟩ := walk (32*D) r j z.val
  refine ⟨y,_,?_,hv,?_⟩
  · rw [splitVal D u, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_comm (↑r.val : ℤ)]
    exact hy
  · rw [scaleSpec]
    push_cast
    simp [z, r]
#print axioms termWalk
#print axioms bRange
end R91
