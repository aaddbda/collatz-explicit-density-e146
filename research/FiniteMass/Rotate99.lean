import Block99
open R91 R93 R98 ZMod Finset
noncomputable section
namespace R99
variable {s q : ℕ}

def code (s y : ℕ) := (existsLog s y).choose
lemma codeSpec (s y : ℕ) : exp4 s (code s y) = ↑(1+3*y:ℕ) := by
  push_cast
  exact (existsLog s y).choose_spec
lemma codeEq (s y z : ℕ) : code s y = code s z ↔ y ≡ z [MOD 3^s] := by
  rw [← (expInj s).eq_iff,codeSpec,codeSpec,natCast_eq_natCast_iff]
  constructor
  · intro h
    have a := Nat.ModEq.cancel_left_div_gcd (by positivity) (Nat.ModEq.add_left_cancel' 1 h)
    rw [Nat.gcd_eq_right (dvd_pow_self 3 (by omega)),pow_succ 3 s,Nat.mul_div_cancel _ (by decide)] at a
    exact a
  · intro h
    rw [pow_succ' 3 s]
    exact (h.mul_left' 3).add_left 1

lemma congrSmall (n y : ℕ) (h : 2 ≤ n) (x : G n)
    (e : exp4 n x = (y:G (n+1))) : 4^x.val % 9 = y%9 := by
  have t : (↑(4^x.val:ℕ):G (n+1)) = y := by push_cast; exact e
  exact ((natCast_eq_natCast_iff _ _ _).mp t).of_dvd (show 3^2 ∣ 3^(n+1) from pow_dvd_pow _ (by omega))

lemma rem4 (n : ℕ) : 4^n%9=4 ↔ n%3=1 := by
  have h : (↑(4^n:ℕ) : G 2) = 4 ↔ (n:G 1) = 1 := by
    rw [← (expInj 1).eq_iff,expNat]
    push_cast
    rfl
  exact (show 4^n%9=4 ↔ (↑(4^n:ℕ) : G 2) = 4 from (natCast_eq_natCast_iff (4^n) 4 9).symm).trans
    (h.trans (natCast_eq_natCast_iff n 1 3))

def Matches (q : ℕ) (H : G s → ℂ) (g : ℕ → ℂ) :=
  ∀ (x : G s) (y : ℕ), exp4 s x = ↑y →
    (H x ≠ 0 → y%(3*q)=4) ∧
    ∀ o : ℕ, y=4+3*q*o → H x = q*g o

lemma mid (k : ℕ) (f : G (k+1) → ℂ) :
    Matches 3 (gate f) (fun o => f (code (k+1) (1+4*o))) := by
  intro x y h
  have e := congrSmall _ _ (by omega) x h
  constructor
  · intro a
    have l : x.val%3=1 := by by_contra b; simp [gate,b] at a
    exact e.symm.trans ((rem4 _).mpr l)
  · rintro o rfl
    have l : x.val%3=1 := (rem4 _).mp (e.trans (by omega))
    let v := x.val/3
    have a : ((↑(1+3*(1+3*o):ℕ)):G (k+3)) = 4^(1+3*v) := by
      rw [show 1+3*(1+3*o)=4+3*3*o by ring,← h,show 1+3*v=x.val by unfold v; omega]
      rfl
    have b := (concreteLater k).2 _ _ a
    have c : later.F (k+1) (↑v) = code (k+1) (1+4*o) := by
      apply expInj
      rw [b,codeSpec,show 4*(1+3*o)=1+3*(1+4*o) by ring]
    rw [gate,ite_eq_left l,c,Nat.cast_ofNat]

def endCode (k i : ℕ) := code (k+2) (1+9*i)
lemma endEq (k i j : ℕ) : endCode k i = endCode k j ↔ i ≡ j [MOD 3^k] := by
  rw [endCode,endCode,codeEq]
  constructor
  · intro h
    have a := Nat.ModEq.cancel_left_div_gcd (by positivity) (Nat.ModEq.add_left_cancel' 1 h)
    rw [Nat.gcd_eq_right (show 9 ∣ 3^(k+2) from pow_dvd_pow 3 (by omega : 2≤k+2)),pow_add,show 3^2=9 by decide,Nat.mul_div_cancel _ (by decide)] at a
    exact a
  · intro h
    rw [pow_add,mul_comm]
    exact (h.mul_left' 9).add_left 1

lemma terminal (k i : ℕ) :
    Matches 9 (fun x => 9*point x (endCode k i)) (fun o => if o ≡ i [MOD 3^k] then 1 else 0) := by
  intro x y h
  constructor
  · intro a
    have t : x = endCode k i := by by_contra ne; simp [point,ne] at a
    rw [t,endCode,codeSpec,natCast_eq_natCast_iff] at h
    have u : (1+3*(1+9*i))%27=y%27 := h.of_dvd (show 3^3 ∣ 3^(k+2+1) by exact pow_dvd_pow 3 (by omega))
    omega
  · rintro o rfl
    have t : x = endCode k o := by
      apply expInj
      rw [h,endCode,codeSpec,show 4+3*9*o=1+3*(1+9*o) by ring]
    simp only [t,point,endEq,Nat.cast_ofNat]

lemma avgPair (n m : ℕ) (f : ℕ → ℕ → ℝ) :
    (↑(avg (fun w : Fin n × Fin m => f w.1.val w.2.val)):ℂ) =
    (∑ a ∈ range n, ∑ d ∈ range m, (f a d:ℂ))/((n:ℂ)*m) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  simp_rw [Fin.sum_univ_eq_sum_range]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ range m, (f a d:ℂ))]

lemma rotate [NeZero q] (P : Turn q) (h e t m : ℕ) (f : X h → ℝ)
    (H : G s → ℂ) (hm : Matches q H (fun o => f o)) (x : X (h+P.k)) :
    ((rotateK P h e t m).run f x : ℂ) =
    shift (q*(m+1)) H (code s (t+2^e*x.val)) := by
  let r := (splitD h P.k x).1.val
  let z := (splitD h P.k x).2
  let y := t+2^e*r
  let Y := t+2^e*x.val
  let B := fun a => out P y a + 2^(2*j P y a + e)*z.val
  have xv : x.val=r+q*z.val := by
    simpa only [P.width] using splitVal h P.k x
  have sel (a : ℕ) : ∑ b : Fin q, H (code s Y+↑(a+b.val:ℕ)) = q*(f (B a):ℂ) := by
    let b := (pick q y a P.allowed).choose
    have u (w : Fin q) : exp4 s (code s Y+↑(a+w.val:ℕ)) = ↑(4^(a+w.val)*(1+3*Y):ℕ) := by
      rw [expAdd,codeSpec,expNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    rw [sum_eq_single b]
    · apply (hm _ _ (u b)).2
      unfold Y
      rw [xv]
      exact rotatedHigh P e r t a z.val
    · intro w _ ne
      by_contra p
      have l := (hm _ _ (u w)).1 p
      unfold Y at l
      rw [xv,actualDigit P r z.val t e a w] at l
      exact ne (Fin.ext (Nat.add_left_cancel l))
    · simp
  rw [blocked q (m+1) (NeZero.pos q) (fun a => f (B a)) _ _ sel]
  let F := fun a d => f (B (q*a+d))
  change (↑(avg (fun w : Fin (m+1) × Fin (q*(m+1)) =>
    f (affine h (2*j P y (q*w.1.val+w.2.val)+e) (out P y (q*w.1.val+w.2.val)) z))):ℂ) = _
  simp_rw [affineVal,add_comm (2^_*z.val) (out _ _ _)]
  have a := avgPair (m+1) (q*(m+1)) F
  rw [Nat.cast_mul] at a
  exact a
