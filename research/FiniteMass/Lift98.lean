import Path98
open ZMod AddChar Finset R97
noncomputable section
namespace R98
variable {s : ℕ}

def freq (p : G s → ℂ) (l : G s) := ∑ x, stdAddChar (l*x)*p x
def down (l : G (s+1)) : G s := l.val
def child (v : G s) : G (s+1) := 1+3*(v.val:G (s+1))
def turn (p : G (s+1) → ℂ) (F : G s → G s) (b : G s) :=
  3 * ∑ v, stdAddChar (b*F v)*p (child v)

lemma compat (l : G (s+1)) (v : G s) :
    stdAddChar (down l*v) = stdAddChar (l*(3*(v.val:G (s+1)))) := by
  have a : down l*v = ↑(l.val*v.val:ℕ) := by rw [Nat.cast_mul,natCast_zmod_val]; rfl
  have b : l*(3*(v.val:G (s+1))) = ↑(3*(l.val*v.val):ℕ) := by
    push_cast
    rw [natCast_zmod_val]; ring
  rw [a,b,stdAddChar_apply,stdAddChar_apply,toCircle_natCast,toCircle_natCast]
  push_cast
  congr 1
  rw [pow_succ (3:ℂ) s]
  field_simp

lemma invFreq (p : G s → ℂ) (y : G s) :
    ∑ l, stdAddChar (-(l*y))*freq p l = (3:ℂ)^s*p y := by
  simp only [freq,mul_sum,← mul_assoc,← map_add_eq_mul]
  rw [sum_comm,sum_eq_single y]
  · simp [ZMod.card]
  · intro x _ ne
    rw [← sum_mul]
    have a (l : G s) : -(l*y)+l*x = l*(x-y)+0 := by ring
    simp_rw [a]
    rw [orth _ _ (sub_ne_zero.mpr ne),zero_mul]
  · simp

theorem liftFreq (p : G (s+1) → ℂ) (F : G s → G s) (b : G s) :
    turn p F b = ∑ l : G (s+1), coeff F b (down l)*stdAddChar (-l)*freq p l := by
  simp only [turn,coeff,wave,div_mul_eq_mul_div, sum_mul,← sum_div]
  rw [sum_comm, sum_div, mul_sum]
  apply sum_congr rfl
  intro v _
  have e (l : G (s+1)) :
      stdAddChar (b*F v-down l*v)*stdAddChar (-l)*freq p l =
      stdAddChar (b*F v)*(stdAddChar (-(l*child v))*freq p l) := by
    rw [sub_eq_add_neg,map_add_eq_mul,map_neg_eq_conj,compat,← map_neg_eq_conj,
      mul_assoc (stdAddChar (b*F v)),← map_add_eq_mul, mul_assoc]
    congr 3
    unfold child
    ring
  simp_rw [e]
  rw [← mul_sum,invFreq]
  push_cast
  rw [pow_succ (3:ℂ) s]
  field_simp
#print axioms liftFreq

lemma topNe (k : ℕ) : top k ≠ 0 := by
  have t : (↑(3^k:ℕ):G (k+1)) ≠ 0 := by
    rw [Ne,natCast_eq_zero_iff]
    intro h
    exact (Nat.le_of_dvd (by positivity) h).not_gt
      (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) (Nat.lt_succ_self k))
  simpa [top] using t

lemma unitOf (x : G (s+1)) (h : x*top s ≠ 0) : IsUnit x := by
  suffices a : IsUnit (x.val:G (s+1)) by simpa only [natCast_zmod_val] using a
  rw [isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
  rintro ⟨w,e⟩
  apply h
  have b : x = 3*(w:G (s+1)) := by simpa using congrArg (Nat.cast : ℕ → G (s+1)) e
  rw [b,mul_comm (3*_ : G (s+1)),← mul_assoc,kill,zero_mul]

lemma support {k : ℕ} (c : G (k+1)) (l : G (k+2))
    (h : (c-down l)*top k = 0) : ((c.val:G (k+2))-l)*top (k+1) = 0 := by
  have a : (↑(c.val*3^k:ℕ):G (k+1)) = ↑(l.val*3^k:ℕ) := by
    rw [sub_mul,sub_eq_zero] at h
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,natCast_zmod_val] using
      (show c*3^k = (l.val:G (k+1))*3^k from h)
  have e := lift3 _ _ _ a
  push_cast at e
  rw [natCast_zmod_val] at e
  unfold top
  rw [pow_succ (3:G (k+2)) k]
  linear_combination e

lemma unitA (q : Param) (k : ℕ) : IsUnit (q.A:G (k+1)) := by
  rw [isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
  exact fun h => q.unit (dvd_mul_of_dvd_left h _)

lemma normCoeff (q : Param) (k : ℕ) (b l : G (k+1)) (hb : IsUnit b) :
    ‖coeff (q.F (k+1)) b l‖ =
      if (b*(q.A:G (k+1))-l)*top k = 0 then Real.sqrt (3/(3:ℝ)^(k+1)) else 0 := by
  have a := q.curved k
  rw [Nat.cast_pow, Nat.cast_ofNat] at a
  have hr2 : top k + top k ≠ 0 := by
    intro e
    apply topNe k
    linear_combination kill k - e
  have t := flat _ _ _ b l a (topNe k) hr2 hb
  rw [coeff,norm_div,Complex.norm_natCast]
  have h := congrArg Real.sqrt t
  rw [Real.sqrt_sq (norm_nonneg _)] at h
  rw [h]
  push_cast
  unfold top
  split
  · rw [Real.sqrt_mul (by norm_num),Real.sqrt_div (by norm_num)]
    have p : 0 < Real.sqrt ((3:ℝ)^(k+1)) := by positivity
    field_simp
    exact Real.sq_sqrt (by positivity)
  · simp

def Damp (p : G s → ℂ) (m : ℕ) (D : ℝ) :=
  ∀ l : G s, IsUnit l → ‖freq p l‖ ≤ D*‖tri m l‖

theorem stepBound (k : ℕ) (q : Param) (p : G (k+2) → ℂ) (b : G (k+1))
    (hb : IsUnit b) (m : ℕ) (hm : 3*m ≤ 3^(k+2)) (pos : 0 < m)
    (D : ℝ) (hd : 0 ≤ D) (h : Damp p m D) :
    ‖turn p (q.F (k+1)) b‖ ≤ D * Real.sqrt (3/(3:ℝ)^(k+1)) * (3^(k+1)/m) := by
  let c : G (k+1) := b*q.A
  let C : G (k+2) := c.val
  let H := Real.sqrt (3/(3:ℝ)^(k+1))
  have u : IsUnit c := hb.mul (unitA q k)
  have hp : 0 < (m:ℝ) := by positivity
  rw [liftFreq]
  refine le_trans (norm_sum_le _ _) ?_
  trans ∑ l : G (k+2), (D*H/(m:ℝ)^2) *
    (if (C-l)*top (k+1)=0 then ‖boxSum m l‖^2 else 0)
  · apply sum_le_sum
    intro l _
    rw [norm_mul,norm_mul,AddChar.norm_apply,mul_one,normCoeff _ _ _ _ hb]
    split
    next e =>
      have w : (C-l)*top (k+1)=0 := support c l e
      have ul : IsUnit l := by
        apply unitOf
        intro a
        have z : (c.val:G (k+2))*top (k+1) = 0 := by
          rw [sub_mul,sub_eq_zero] at w
          exact w.trans a
        have uu : IsUnit (c.val:G (k+2)) := by
          have uc : IsUnit (c.val:G (k+1)) := by simpa only [natCast_zmod_val] using u
          rw [isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega)] at uc ⊢
          exact uc
        exact topNe _ (uu.mul_right_eq_zero.mp z)
      rw [ite_eq_left w]
      refine le_trans (mul_le_mul_of_nonneg_left (h l ul) (Real.sqrt_nonneg _)) ?_
      rw [tri,norm_pow,norm_div,Complex.norm_natCast,div_pow]
      unfold H
      exact le_of_eq (by ring)
    next =>
      rw [zero_mul]
      unfold H
      split <;> positivity
  · rw [← mul_sum]
    have a := boxEnergy (top (k+1)) C (by rw [mul_comm,kill]) (topNe _) m hm
    push_cast at a
    rw [show (∑ l : G (k+2), if (C-l)*top (k+1) = 0 then ‖boxSum m l‖^2 else 0) =
      (m:ℝ)*3^(k+1) by rw [pow_succ (3:ℝ) (k+1)] at a; linarith only [a]]
    unfold H
    exact le_of_eq (by field_simp)
#print axioms stepBound
