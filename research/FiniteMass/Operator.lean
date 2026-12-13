import Phase
open Finset ZMod
noncomputable section
namespace R91
def digit (r : Fin 9) : Fin 9 := ![5,0,1,8,3,4,2,6,7] r
def perm : Equiv.Perm (Fin 9) := Equiv.ofBijective digit
  (Finite.injective_iff_bijective.mp (by
    unfold Function.Injective
    decide))

def E (L : ℕ) := 18*L+2
def A (L : ℕ) (r : Fin 9) : ℤ := 2^E L*(1+3*r.val)-12
def c (L : ℕ) (r : Fin 9) (j : ℕ) : ℤ :=
  (A L r - 4^(9*j+(perm r).val+1))/27

theorem offset (L : ℕ) (r : Fin 9) (j : ℕ) :
    27*c L r j = A L r - 4^(9*j+(perm r).val+1) := by
  unfold c
  apply Int.mul_ediv_cancel'
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp
  unfold A E
  push_cast
  rw [pow_add, pow_mul, pow_add (4:ZMod 27) _ 1, pow_add (4:ZMod 27) (9*j), pow_mul,
    show (2:ZMod 27)^18 = 1 by decide, show (4:ZMod 27)^9 = 1 by decide, one_pow, one_pow]
  change  (1:ZMod 27) * 2^2 * (1+3*r.val)-12- (1 * 4^(digit r).val *4^1) = 0
  revert r
  decide

abbrev X (D : ℕ) := ZMod (3^D)
def scale (D L : ℕ) : Equiv.Perm (X D) :=
  Units.mulLeft (unitOfCoprime (2^E L) ((show Nat.Coprime 2 3 by decide).pow _ _))

def split (D : ℕ) : X (D+2) ≃ Fin 9 × X D :=
  (ZMod.finEquiv _).symm.toEquiv.trans
    ((finCongr (show 3^(D+2) = 3^D*9 by rw [pow_add]; rfl)).trans
      (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv _).toEquiv))))

def T (D : ℕ) (f : X D → ℂ) (x : X (D+2)) : ℂ :=
  pull (Restrict (32*D) (fun r j => (c (32*D) r j : X D))) (scale D (32*D)) f
    (split D x).1 (split D x).2

def energyMean (D : ℕ) (f : X D → ℂ) := (∑ x, ‖f x‖^2)/(3:ℝ)^D

lemma Tcenter (D : ℕ) (f : X D → ℂ) (hf : ∑ x, f x = 0) :
    ∑ x, T D f x = 0 := by
  rw [← (split D).symm.sum_comp (T D f), Fintype.sum_prod_type]
  simp only [T, Equiv.apply_symm_apply]
  exact sum_eq_zero (fun r _ => pullCentered _ _ _ hf r)

theorem Tbound (D : ℕ) (hd : 1000000 ≤ D) (f : X D → ℂ) (hf : ∑ x, f x = 0) :
    energyMean (D+2) (T D f) ≤ (1-53/(40*(D:ℝ))) * energyMean D f := by
  unfold energyMean
  rw [← (split D).symm.sum_comp (fun x => ‖T D f x‖^2), Fintype.sum_prod_type]
  simp only [T, Equiv.apply_symm_apply]
  rw [pow_add, mul_comm ((3:ℝ)^D), div_mul_eq_div_div, show (3:ℝ)^2 = 9 by norm_num, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact joined D _ hd rfl _ _ f hf (actualPhase D _ _ perm (A _) (offset _))
end R91
