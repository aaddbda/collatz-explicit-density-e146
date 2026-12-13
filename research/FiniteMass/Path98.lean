import Diff98
import Route
open R93 R97 ZMod
noncomputable section
namespace R98

def first (b : Branch) (w : ℕ) : Param :=
  match b with
  | .first2 => ⟨2,16*(4+27*w),28,1+16*w,by ring,by omega⟩
  | .first4 => ⟨2,32*(4+27*w),38,3+32*w,by ring,by omega⟩

def later : Param := ⟨1,16,4,1,rfl,by decide⟩
def seed (r : Fin 9) (z i : ℕ) := anchorLow r i + 2^anchorExp r i*z
def entry (b : Branch) (r : Fin 9) (z : ℕ) := first b (seed r z 0)

lemma anchorStep (r : Fin 9) (z i : ℕ) :
    4+27*seed r z i = (4+27*seed r z 0)*4^(9*i) := by
  unfold seed
  rw [← anchor,← anchor,show anchorExp r i = anchorExp r 0+2*(9*i) by unfold anchorExp; ring,
    pow_add,pow_mul 2 2,show (2:ℕ)^2=4 by decide]
  ring

lemma firstValue (b : Branch) (r : Fin 9) (z i : ℕ) :
    (entry b r z).W i = 1+3*(fstT b + 2^fstE b*seed r z i) := by
  have h := (entry b r z).exactW i
  have a := anchorStep r z i
  cases b <;> simp only [entry,first,fstT,fstE] at h ⊢
  · norm_num at h ⊢
    linarith only [h,a]
  · norm_num at h ⊢
    linarith only [h,a]

lemma laterValue (y v : ℕ) (e : 1+3*y = 4^(1+3*v)) : later.W v = 4*y := by
  have h := later.exactW v
  change 16*4^(3*v) = 4+3*later.W v at h
  rw [pow_add,pow_one] at e
  linarith

theorem concreteFirst (b : Branch) (r : Fin 9) (z k : ℕ) :
    let p := entry b r z
    Curved (p.F (k+1)) (↑(3^k:ℕ)) (↑p.A) ∧
    ∀ i : ℕ, exp4 (k+1) (p.F (k+1) i) =
      (↑(1+3*(fstT b + 2^fstE b*seed r z i):ℕ) : G (k+2)) := by
  refine ⟨Param.curved _ _, fun i => ?_⟩
  rw [Param.logNat,firstValue]

theorem concreteLater (k : ℕ) :
    Curved (later.F (k+1)) (↑(3^k:ℕ)) (↑later.A) ∧
    ∀ y v : ℕ, ((↑(1+3*y:ℕ)):G (k+3)) = 4^(1+3*v) →
      exp4 (k+1) (later.F (k+1) v) = (↑(4*y:ℕ) : G (k+2)) := by
  refine ⟨later.curved _,fun y v e => ?_⟩
  rw [Param.logNat]
  have h := later.exactW v
  change 16*4^(3*v) = 4+3*later.W v at h
  have m : (3:G (k+3))*↑(later.W v) = 3*↑(4*y:ℕ) := by
    have t := congrArg (Nat.cast : ℕ → G (k+3)) h
    push_cast at t e ⊢
    rw [pow_add 4,pow_one] at e
    linear_combination -t - 4*e
  rw [← Nat.cast_ofNat (R:=G (k+3)) (n:=3),← Nat.cast_mul,← Nat.cast_mul,natCast_eq_natCast_iff] at m
  rw [natCast_eq_natCast_iff]
  have a := Nat.ModEq.cancel_left_div_gcd (by positivity) m
  rw [Nat.gcd_eq_right (show 3 ∣ 3^(k+3) by exact dvd_pow_self 3 (by omega)),pow_succ 3 (k+2),Nat.mul_div_cancel _ (by decide)] at a
  exact a
#print axioms concreteFirst
#print axioms concreteLater
