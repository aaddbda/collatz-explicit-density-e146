import Log98
open ZMod R97
noncomputable section
namespace R98
namespace Param
variable (p : Param)

lemma slope (k : ℕ) (x : G (k+1)) :
    diff (p.F (k+1)) (↑(3^k:ℕ)) x = (p.A:G (k+1))*↑(3^k:ℕ) := by
  let s := k+1
  obtain ⟨v,rfl⟩ := (show ∃ v : ℕ, (v:G (k+1)) = x from ⟨x.val,natCast_zmod_val _⟩)
  unfold diff
  rw [sub_eq_iff_eq_add, mul_comm (p.A:G (k+1)),← Nat.cast_mul,← Nat.cast_add]
  apply expInj
  rw [expAdd,topExp,p.logNat,p.logNat,p.inc,add_mul,one_mul]
  have a : u p.d (3^k) = 3^k*u (p.d+k) 1 := by simpa using scale p.d k 1
  rw [a,Nat.cast_add]
  congr 1
  push_cast
  change _ = top s * (p.A:G (s+1)) * (p.W v:G (s+1))
  calc
    _ = top s * (u (p.d+k) 1:G (s+1)) * 4^(3^p.d*v) * p.A := by unfold top s; ring
    _ = _ := by rw [topU,Nat.cast_one,mul_one,topPow,mul_right_comm (top s) _ (p.W v:G (s+1)),topW]

lemma mixed (s a b n : ℕ) (hs : s=a+b+2) (x : G s) :
    diff (diff (p.F s) (↑(3^a*n:ℕ))) (↑(3^b:ℕ)) x =
      -(↑(3^(a+b+1)*(p.A*p.B*n):ℕ) : G s) := by
  subst s
  let s := a+b+2
  let j := 3^a*n
  let t := 3^b
  let c := 3^(a+b+1)*(p.A*p.B*n)
  let v := x.val
  have hx : x = (v:G s) := (natCast_zmod_val _).symm
  rw [hx]
  unfold diff
  change p.F s (↑v+↑t+↑j) - p.F s (↑v+↑t) - (p.F s (↑v+↑j) - p.F s ↑v) = -(c:G s)
  suffices e : p.F s (↑v+↑j)+p.F s (↑v+↑t) =
      ↑c+(p.F s (↑v+↑t+↑j)+p.F s ↑v) by linear_combination -e
  apply expInj
  rw [expAdd,expAdd,expAdd,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,
      p.logNat,p.logNat,p.logNat,p.logNat]
  have ec : exp4 s ↑c = 1+top s*↑(p.A*p.B*n) := topExp (a+b+1) _
  rw [ec,← Nat.cast_mul,p.determinant,Nat.cast_add,Nat.cast_mul (p.W _),add_mul,one_mul]
  congr 1
  have ut : u p.d t = 3^b*u (p.d+b) 1 := by simpa [t] using scale p.d b 1
  rw [ut,show u p.d j = _ from scale p.d a n]
  push_cast
  calc
    _ = top s * (u (p.d+a) n:G (s+1)) * ↑(u (p.d+b) 1) * 4^(3^p.d*v) * (↑p.A*↑p.B) := by
      unfold top s
      ring
    _ = _ := by
      rw [topU,mul_right_comm (top s),topU,Nat.cast_one,mul_one,mul_right_comm (top s),topPow,
        ← mul_assoc (top s * _) (↑(p.W (v+t+j)):G (s+1)) _,mul_right_comm (top s) _ (↑(p.W _) : G (s+1)),topW,
        mul_right_comm (top s) _ (↑(p.W _) : G (s+1)),topW]
      ring

lemma splitDigit (k : ℕ) (j : G (k+1))
    (hj : j ∉ ({0,↑(3^k:ℕ),(↑(3^k:ℕ):G (k+1))+(↑(3^k:ℕ):G (k+1))} : Finset (G (k+1)))) :
    ∃ a b n : ℕ, k=a+b+1 ∧ ¬ 3 ∣ n ∧ j=↑(3^a*n:ℕ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
  have nz : j.val ≠ 0 := by simpa using hj.1
  obtain ⟨a,n,hn,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz 3 (by decide)
  have lt : a < k := by
    by_contra! le
    obtain ⟨u,h⟩ : 3^k ∣ j.val := e.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 le) _
    have l := j.val_lt
    have l : 3^k*u < 3^k*3 := h ▸ (lt_of_lt_of_eq l (pow_succ _ _))
    have hu := Nat.lt_of_mul_lt_mul_left l
    have je : j=(↑(3^k:ℕ):G (k+1))*↑u := by rw [← Nat.cast_mul,← h,natCast_zmod_val]
    interval_cases u
    · exact hj.1 (by simpa using je)
    · exact hj.2.1 (by simpa using je)
    · exact hj.2.2 (by simpa only [Nat.cast_ofNat,mul_two] using je)
  exact ⟨a,k-a-1,n,by omega,hn,by rw [← e,natCast_zmod_val]⟩

theorem curved (k : ℕ) :
    Curved (p.F (k+1)) (↑(3^k:ℕ)) (↑p.A) := by
  refine ⟨p.slope k,?_⟩
  intro j hj
  obtain ⟨a,b,n,hk,hn,rfl⟩ := splitDigit k j hj
  subst k
  refine ⟨↑(3^b:ℕ),-↑(3^(a+b+1)*(p.A*p.B*n):ℕ),?_,p.mixed _ a b n rfl⟩
  rw [neg_ne_zero,Ne,natCast_eq_zero_iff,pow_succ 3 (a+b+1)]
  intro h
  have u := Nat.dvd_of_mul_dvd_mul_left (by positivity) h
  exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp u).elim p.unit hn

theorem start (k m : ℕ) (b : G (k+1)) (hb : IsUnit b)
    (hm : 3*m ≤ 3^(k+1)) (pos : 0 < m) :
    ‖triangleAvg m (fun x => stdAddChar (b*p.F (k+1) x))‖ ≤
      Real.sqrt (3/((3^(k+1):ℕ):ℝ)) * (((3^(k+1):ℕ):ℝ)/(3*(m:ℝ))) := by
  apply firstBound _ _ _ _ (p.curved k) _ _ hb m hm pos
  · rw [Ne,natCast_eq_zero_iff]
    intro h
    exact (Nat.le_of_dvd (by positivity) h).not_gt (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) (Nat.lt_succ_self k))
  · push_cast
    rw [← pow_succ']
    exact_mod_cast ZMod.natCast_self (3^(k+1))
#print axioms mixed
#print axioms curved
#print axioms start
