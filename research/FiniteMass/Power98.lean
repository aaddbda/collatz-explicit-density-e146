import Fourier97
open ZMod
noncomputable section
namespace R98
abbrev G (s : ℕ) := ZMod (3^s)

lemma powForm (d n : ℕ) : ∃ y : ℕ, 4^(3^d*n) = 1+3^(d+1)*(n+3*y) := by
  induction d with
  | zero =>
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨y,h⟩ := ih
      refine ⟨n+4*y,?_⟩
      simp only [pow_zero,one_mul] at h ⊢
      rw [pow_succ,h]
      ring
  | succ d ih =>
    obtain ⟨y,h⟩ := ih
    let a := n+3*y
    refine ⟨y+3^d*a^2+3^(2*d)*a^3,?_⟩
    rw [show 3^(d+1)*(n:ℕ) = 3^d*n*3 by ring,pow_mul,h]
    unfold a
    ring

def u (d n : ℕ) := (4^(3^d*n)-1)/3^(d+1)
lemma form (d n : ℕ) : 4^(3^d*n) = 1+3^(d+1)*u d n ∧ ∃ y, u d n = n+3*y := by
  obtain ⟨y,h⟩ := powForm d n
  have a : u d n = n+3*y := by
    unfold u
    rw [h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by positivity)]
  exact ⟨by rw [a,h],y,a⟩

lemma scale (d k n : ℕ) : u d (3^k*n) = 3^k*u (d+k) n := by
  apply Nat.mul_left_cancel (show 0 < 3^(d+1) by positivity)
  apply Nat.add_left_cancel (n := 1)
  rw [← (form d _).1, ← mul_assoc (3^(d+1)),← pow_add,show d+1+k=d+k+1 by omega,
    ← (form (d+k) _).1,pow_add,mul_assoc]

lemma plus (d v j : ℕ) : u d (v+j) = u d v + 4^(3^d*v)*u d j := by
  apply Nat.mul_left_cancel (show 0 < 3^(d+1) by positivity)
  apply Nat.add_left_cancel (n := 1)
  rw [← (form d _).1,mul_add (3^d),pow_add,(form d j).1,(form d v).1]
  ring

lemma periodic (s d n : ℕ) : (u d (n%3^s) : G s) = (u d n : G s) := by
  conv_rhs => arg 1; arg 2; rw [← Nat.mod_add_div n (3^s)]
  rw [plus,scale]
  push_cast
  have z : (3:G s)^s = 0 := by exact_mod_cast (ZMod.natCast_self (3^s))
  rw [z,zero_mul,mul_zero,add_zero]

def exp4 (s : ℕ) (x : G s) : G (s+1) := 4^x.val
lemma expNat (s n : ℕ) : exp4 s n = (4:G (s+1))^n := by
  have z : (3:G (s+1))^(s+1) = 0 := by exact_mod_cast (ZMod.natCast_self (3^(s+1)))
  have h : (4:G (s+1))^(3^s) = 1 := by
    have e := (form s 1).1
    rw [mul_one] at e
    exact_mod_cast (show (4:G (s+1))^(3^s) = 1 by
      rw [← Nat.cast_ofNat (R := G (s+1)) (n:=4),← Nat.cast_pow,e]
      push_cast
      simp [z])
  unfold exp4
  rw [ZMod.val_natCast]
  conv_rhs => arg 2; rw [← Nat.mod_add_div n (3^s)]
  rw [pow_add (4:G (s+1)),pow_mul (4:G (s+1)),h,one_pow,mul_one]

lemma expAdd (s : ℕ) (x y : G s) : exp4 s (x+y) = exp4 s x * exp4 s y := by
  simpa only [Nat.cast_add,natCast_zmod_val,exp4,pow_add] using expNat s (x.val+y.val)

lemma expInj (s : ℕ) : Function.Injective (exp4 s) := by
  intro x y h
  let z := x-y
  have e : exp4 s z = 1 := by
    have t := expAdd s z y
    rw [show z+y=x by unfold z; ring,h] at t
    have a : IsUnit (exp4 s y) := by
      unfold exp4
      apply IsUnit.pow
      exact_mod_cast (ZMod.isUnit_iff_coprime 4 (3^(s+1))).mpr ((show Nat.Coprime 4 3 by decide).pow_right _)
    exact a.mul_right_cancel (by rw [one_mul,t.symm])
  by_contra ne
  obtain ⟨k,n,hn,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show z.val ≠ 0 by simpa [z,sub_eq_zero] using ne) 3 (by decide)
  have lt : k < s := by
    by_contra! le
    have nz : z.val ≠ 0 := by simpa [z,sub_eq_zero] using ne
    exact z.val_lt.not_ge (Nat.le_of_dvd (by omega) (eq.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 le) _))
  obtain ⟨y,p⟩ := powForm k n
  unfold exp4 at e
  rw [eq] at e
  have r : (↑(4^(3^k*n):ℕ) : G (s+1)) = 1 := by push_cast; exact e
  rw [p,Nat.cast_add,Nat.cast_one,add_eq_left,ZMod.natCast_eq_zero_iff] at r
  have a := dvd_trans (pow_dvd_pow 3 (show k+1+1 ≤ s+1 by omega)) r
  rw [pow_succ _ (k+1)] at a
  have := Nat.dvd_of_mul_dvd_mul_left (by positivity) a
  omega

def digit (s : ℕ) (x : G s) : G s := u 0 x.val
lemma principal (s n : ℕ) : exp4 s n = 1+3*(u 0 n : G (s+1)) := by
  rw [expNat]
  have h := (form 0 n).1
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at h
  simpa using congrArg (Nat.cast : ℕ → G (s+1)) h

lemma lift3 (s m n : ℕ) (h : (m:G s) = n) :
    3*(m:G (s+1)) = 3*(n:G (s+1)) := by
  rw [← Nat.cast_ofNat (R:=G (s+1)) (n:=3),← Nat.cast_mul,← Nat.cast_mul,natCast_eq_natCast_iff]
  rw [natCast_eq_natCast_iff] at h
  simpa only [pow_succ',Nat.mul_comm 3 (3^s)] using h.mul_left' 3

lemma existsLog (s m : ℕ) : ∃ x : G s, exp4 s x = 1+3*(m:G (s+1)) := by
  have e (x : G s) : exp4 s x = 1+3*(u 0 x.val:G (s+1)) := by
    simpa only [natCast_zmod_val] using principal s x.val
  have inj : Function.Injective (digit s) := by
    intro x y h
    apply expInj s
    rw [e x,e y,lift3 s _ _ (show (u 0 x.val:G s) = u 0 y.val from h)]
  obtain ⟨x,h⟩ := Finite.surjective_of_injective inj m
  exact ⟨x,by rw [e x,lift3 s (u 0 x.val) m h]⟩
