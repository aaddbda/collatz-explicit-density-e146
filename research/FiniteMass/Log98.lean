import Power98
open ZMod
noncomputable section
namespace R98
structure Param where
  d : ℕ
  A : ℕ
  B : ℕ
  y : ℕ
  eq : A = B + 3^d*(1+3*y)
  unit : ¬ 3 ∣ A*B

namespace Param
variable (p : Param)
def offset (v : ℕ) := p.y + p.A * u p.d v
def W (v : ℕ) := 1+3*p.offset v
lemma exactW (v : ℕ) : p.A*4^(3^p.d*v) = p.B+3^p.d*p.W v := by
  rw [(form p.d v).1]
  unfold W offset
  rw [p.eq]
  ring

def F (s : ℕ) (x : G s) := (existsLog s (p.offset x.val)).choose

lemma logNat (s v : ℕ) : exp4 s (p.F s v) = (p.W v : G (s+1)) := by
  have h : (p.offset ((v:G s).val) : G s) = p.offset v := by
    unfold offset
    rw [val_natCast]
    push_cast
    rw [periodic]
  unfold F
  rw [(existsLog s _).choose_spec, lift3 _ _ _ h,W]
  push_cast
  rfl

lemma inc (v j : ℕ) : p.W (v+j) = p.W v + 3*p.A*4^(3^p.d*v)*u p.d j := by
  unfold W offset
  rw [plus]
  ring

lemma determinant (v j t : ℕ) :
    p.W (v+j)*p.W (v+t) = p.W (v+t+j)*p.W v +
      9*p.A*p.B*4^(3^p.d*v)*u p.d j*u p.d t := by
  have h := p.exactW v
  rw [p.inc (v+t) j,p.inc v j,p.inc v t,mul_add (3^p.d) v t,pow_add 4,(form p.d t).1]
  rw [show 3^(p.d+1)=3^p.d*3 by ring]
  generalize 4^(3^p.d*v) = a at *
  generalize 3^p.d = b at *
  generalize p.W v = w at *
  -- Keep the relation A*a = B+b*w as a polynomial identity.
  zify at h ⊢
  linear_combination 9*p.A*a*(u p.d j)*(u p.d t)*h

end Param

def top (s : ℕ) : G (s+1) := 3^s
lemma kill (s : ℕ) : top s * 3 = 0 := by
  unfold top
  rw [← pow_succ]
  exact_mod_cast ZMod.natCast_self (3^(s+1))
lemma topU (s d n : ℕ) : top s * (u d n : G (s+1)) = top s * n := by
  obtain ⟨y,h⟩ := (form d n).2
  rw [h]
  push_cast
  rw [mul_add,← mul_assoc,kill,zero_mul,add_zero]
lemma keep (s n : ℕ) : top s * (1+3*(n:G (s+1))) = top s := by
  rw [mul_add,← mul_assoc,kill,zero_mul,add_zero,mul_one]
lemma topW (p : Param) (s v : ℕ) : top s * (p.W v:G (s+1)) = top s := by
  unfold Param.W
  push_cast
  exact keep s _
lemma topPow (s n : ℕ) : top s * (4:G (s+1))^n = top s := by
  rw [← expNat,principal,keep]

lemma topExp (k n : ℕ) : exp4 (k+1) (↑(3^k*n:ℕ)) = 1+top (k+1)*n := by
  rw [principal,scale]
  push_cast
  rw [← mul_assoc,← pow_succ',← show top (k+1) = (3:G (k+1+1))^(k+1) from rfl,topU]
