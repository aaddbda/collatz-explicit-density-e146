import Chain98
open ZMod AddChar Finset R97
open scoped ComplexConjugate Classical
noncomputable section
namespace R98

lemma intervalEnergy (N m : ℕ) [NeZero N] (hm : m ≤ N) :
    ∑ l : ZMod N, ‖boxSum m l‖^2 = (m:ℝ)*N := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,boxSum,map_sum,sum_mul_sum,
    ← map_neg_eq_conj,← map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  rw [sum_comm]
  trans ∑ _i ∈ range m, (N:ℂ)
  · apply sum_congr rfl
    intro i hi
    rw [sum_comm,sum_eq_single i]
    · simp [ZMod.card]
    · intro j hj ne
      have neq : (i:ZMod N) ≠ j := by
        intro h
        have e := congrArg ZMod.val h
        rw [val_natCast_of_lt ((mem_range.mp hi).trans_le hm),
          val_natCast_of_lt ((mem_range.mp hj).trans_le hm)] at e
        exact ne e.symm
      simpa using orth _ 0 (sub_ne_zero.mpr neq)
    · simp [hi]
  · simp

def band {s : ℕ} (p : G s → ℂ) :=
  ∑ l : G s, if IsUnit l then ‖freq p l‖^2 else (0:ℝ)

lemma bandBound (k m : ℕ) (p : G (k+1) → ℂ) (hm : 3*m ≤ 3^(k+1))
    (pos : 0<m) (D : ℝ) (h : Damp p m D) :
    band p ≤ 2*3^k/m*D^2 := by
  let f := fun l : G (k+1) => if (0-l)*top k = 0 then ‖boxSum m l‖^2 else 0
  have ht (l : G (k+1)) : ‖tri m l‖ ≤ 1 := by
    have b : ‖boxSum m l‖ ≤ m := by
      unfold boxSum
      exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])
    rw [tri,norm_pow,norm_div,Complex.norm_natCast]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity : (0:ℝ)<m)).mpr b)
  have u (l : G (k+1)) :
      (if IsUnit l then ‖freq p l‖^2 else (0:ℝ)) ≤
        D^2 / (m:ℝ)^2 * (‖boxSum m l‖^2-f l) := by
    unfold f
    split
    next hl =>
      have ne : (0-l)*top k ≠ 0 := by
        rw [zero_sub,neg_mul,neg_ne_zero]
        exact fun e => topNe _ (hl.mul_right_eq_zero.mp e)
      rw [ite_eq_right ne,sub_zero]
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (h l hl) 2) ?_
      rw [mul_pow]
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) (ht l) (by decide : (2:ℕ) ≠ 0)) (sq_nonneg D)) ?_
      rw [tri,norm_pow,norm_div,Complex.norm_natCast,div_pow]
      exact le_of_eq (by ring)
    next => split <;> simp; positivity
  refine le_trans (sum_le_sum (s:=univ) (fun l _ => u l)) ?_
  rw [← mul_sum,sum_sub_distrib,intervalEnergy _ _ (by omega)]
  have e : 3*∑ l, f l = (m:ℝ)*↑(3^(k+1):ℕ) :=
    boxEnergy (top k) 0 (by rw [mul_comm,kill]) (topNe _) m hm
  rw [show ∑ l, f l = (m:ℝ)*↑(3^(k+1):ℕ)/3 by linarith only [e]]
  push_cast
  rw [pow_succ (3:ℝ) k]
  exact le_of_eq (by field_simp; ring)

lemma factorSq (I J n k : ℕ) (hi : 0<I) (hj : 0<J) :
    factor I J n k ^2 =
    (3:ℝ)^((n+1)*k + n*(n+1)/2 + 2*n) / ((I:ℝ)*J^n)^2 := by
  induction n generalizing k with
  | zero =>
    rw [factor,mul_pow,Real.sq_sqrt (by positivity)]
    simp only [zero_add,one_mul,Nat.zero_div,add_zero,mul_zero,pow_zero,mul_one]
    rw [pow_succ (3:ℝ) k]
    field_simp
  | succ n ih =>
    rw [factor,mul_pow,mul_pow,Real.sq_sqrt (by positivity),ih]
    have e : (n+1+1)*k+(n+1)*(n+1+1)/2+2*(n+1) =
        ((n+1)*(k+1)+n*(n+1)/2+2*n)+(k+1)+1 := by
      rw [show (n+1)*(n+1+1)=n*(n+1)+2*(n+1) by ring]
      simp only [Nat.mul_add,Nat.add_mul,mul_one,one_mul]
      omega
    rw [e,pow_succ (3:ℝ) (_+(k+1)),pow_add (3:ℝ) _ (k+1),pow_succ (J:ℝ) n]
    field_simp

def fullBand (p : Param) (k : ℕ) :=
  band (law p (5*3^212) (17*3^213) 18 k (3^215))

theorem nineteen (p : Param) (k : ℕ) (hk : 215 ≤ k) :
    fullBand p k ≤ 2*3^k/3^215 *
      (3^(19*k+207) / (((5:ℝ)*3^212)*(17*3^213)^18)^2) := by
  have a : 3^216 ≤ (3:ℕ)^(k+1) := pow_le_pow_right₀ (by decide) (by omega)
  have h := chain p (5*3^212) (17*3^213) 18 k (3^215) (by decide) (by decide)
    (le_trans (by decide) a) (le_trans (by decide) a)
  have u := bandBound _ _ _ (le_trans (by decide) a) (by decide) _ h
  rw [factorSq _ _ _ _ (by decide) (by decide)] at u
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.add_assoc] at u
  exact u
#print axioms nineteen
