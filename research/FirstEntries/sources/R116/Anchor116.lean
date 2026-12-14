module
public import Visits116
@[expose] public section
namespace R116
open Finset CollatzLocal.Five CollatzLocal.Narrow FourRoute CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1200000
variable {u v t d a : ℕ}

lemma chooseFirst (t b : ℕ) (ht : t%3 ≠ 0) :
    ∃ a : ℕ, b ≤ a ∧ a ≤ b+5 ∧ (2^a*t)%9=4 := by
  have z : (2^b*t)%3≠0 := by
    have nd : ¬ 3 ∣ t := by simpa [Nat.dvd_iff_mod_eq_zero] using ht
    have ne : ¬ 3 ∣ 2^b := by
      exact fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    exact fun eq => (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero eq)).elim ne nd
  have aux (y : ℕ) (h : y%3 ≠ 0) : ∃ r : ℕ, r ≤ 5 ∧ (2^r*y)%9=4 := by
    by_cases a : y%9=4
    · exact ⟨0,by decide,by simpa using a⟩
    by_cases c : y%9=2
    · exact ⟨1,by decide,by norm_num; omega⟩
    by_cases e : y%9=1
    · exact ⟨2,by decide,by norm_num; omega⟩
    by_cases f : y%9=5
    · exact ⟨3,by decide,by norm_num; omega⟩
    by_cases g : y%9=7
    · exact ⟨4,by decide,by norm_num; omega⟩
    exact ⟨5,by decide,by norm_num; omega⟩
  obtain ⟨r,hr,e⟩ := aux _ z
  exact ⟨r+b,by omega,by omega,by rw [pow_add,mul_assoc]; exact e⟩

private theorem repeat_at {x p : ℕ} (h : tmap^[p] x = x) (k : ℕ) :
    tmap^[p*k] x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply,h,ih]

private theorem merge {x y : ℕ} (hx : TPeriodic x) (hy : TPeriodic y)
    (e : tmap^[a] x = tmap^[a] y) : x = y := by
  obtain ⟨p,hp,h⟩ := hx
  obtain ⟨q,hq,g⟩ := hy
  have le : a ≤ p*(q*a) :=
    (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_mul_of_pos_left _ hp)
  have z := congrArg (tmap^[p*(q*a)-a]) e
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel le,
    repeat_at h, Nat.mul_left_comm p q, repeat_at g] at z
  exact z

theorem anchor (hu : 0 < u) (h3 : ¬3 ∣ u) :
    ∃ v d a, Trace u v d a ∧ d ≤ 1 ∧ a ≤ 6 ∧ ¬TPeriodic v ∧ ¬3 ∣ v := by
  obtain ⟨a,ha,ub,h⟩ := chooseFirst u 1 (by simpa [Nat.dvd_iff_mod_eq_zero] using h3)
  have he : 2 ∣ 2^a*u := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a ≠ 0)) _
  let y := (2^a*u-1)/3
  have hy : Odd y := by rw [Nat.odd_iff]; unfold y; omega
  have hx : Trace u (2^a*u) 0 a := by simpa using (Trace.refl hu).doubles a
  have ht : Trace u y 1 a := by
    simpa using (Trace.refl hu).letter ha hy (by unfold y; omega)
  by_cases hp : TPeriodic (2^a*u)
  · refine ⟨y,1,a,ht,le_rfl,ub,fun hz => ?_,by unfold y; omega⟩
    have eq := merge hp hz ((trace_leads hx).trans (trace_leads ht).symm)
    unfold y at eq
    omega
  exact ⟨_,0,a,hx,by decide,ub,hp,by omega⟩

theorem sharp {r E : ℕ} (h : Trace u v r E) : 3^r*v ≤ 2^E*u := by
  induction h with
  | refl => simp
  | @doubles v r E p k ih =>
    rw [mul_left_comm, Nat.add_comm E, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ ih
  | @letter v r E k t p hd ht he ih =>
    rw [pow_succ,mul_assoc,Nat.add_comm E,pow_add,mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [mul_left_comm (2^k), ← he]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem combine {i j k l : ℕ} (h : 2^i ≤ 3^j) (g : 2^k ≤ 3^l) (n : ℕ) :
    2^(i*n+k) ≤ 3^(j*n+l) := by
  rw [pow_add,pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h n) g

theorem denom : (2:ℕ)^9183391 ≤ 3^5794075 :=
  combine (by decide +kernel : (2:ℕ)^1054 ≤ 3^665)
    (by decide +kernel : (2:ℕ)^943 ≤ 3^595) 8712

private theorem align (i j k l u : ℕ) (h : i+j=k+l) :
    2^i*(2^j*u) = 2^k*(2^l*u) := by rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,h]

theorem cap (p : Trace u v d a) (ha : a ≤ 6)
    (q : Trace v t 5794075 3752337273) : t ≤ 2^3743153888*u := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^9183391)
  calc
    _ ≤ 3^5794075*t := Nat.mul_le_mul_right _ denom
    _ ≤ 2^3752337273*v := sharp q
    _ ≤ 2^3752337273*(2^6*u) := Nat.mul_le_mul_left _ (p.bounds.2.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ha)))
    _ = _ := align _ _ _ _ _ (by decide)

#print axioms anchor
#print axioms cap
end R116
end
