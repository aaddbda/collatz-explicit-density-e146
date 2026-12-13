import Lift98
open ZMod AddChar Finset R97
noncomputable section
namespace R98
variable {s : ℕ}

def point (z x : G s) : ℂ := if z = x then 1 else 0
def smooth (m : ℕ) (z x : G s) : ℂ :=
  triangleAvg m (fun i => point (z+i) x)

lemma avgSum {ι : Type} [Fintype ι] (m : ℕ) (f : ι → G s → ℂ) :
    ∑ x, triangleAvg m (f x) = triangleAvg m (fun i => ∑ x, f x i) := by
  unfold triangleAvg
  rw [← sum_div,sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

lemma avgMul (m : ℕ) (c : ℂ) (f : G s → ℂ) :
    c*triangleAvg m f = triangleAvg m (fun i => c*f i) := by
  simp only [triangleAvg,mul_sum,← mul_div_assoc]

lemma smoothFreq (m : ℕ) (z l : G s) :
    freq (smooth m z) l = stdAddChar (l*z) * tri m l := by
  simp only [freq,smooth,avgMul]
  rw [avgSum]
  simp only [point,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  unfold triangleAvg
  rw [tri,div_pow,← mul_div_assoc,pow_two (boxSum m l),boxSum,sum_mul_sum]
  simp only [mul_sum,mul_add,map_add_eq_mul]

def initial (p : Param) (i m : ℕ) (x : G s) :=
  triangleAvg i (fun v => smooth m (p.F s v) x)
def nextLaw (p : G (s+1) → ℂ) (m : ℕ) (x : G s) :=
  3 * ∑ v, p (child v)*smooth m (later.F s v) x

lemma initialFreq (p : Param) (i m : ℕ) (l : G s) :
    freq (initial p i m) l =
    triangleAvg i (fun v => stdAddChar (l*p.F s v))*tri m l := by
  simp only [freq,initial,avgMul]
  rw [avgSum]
  change triangleAvg i (fun v => freq (smooth m (p.F s v)) l) = _
  simp_rw [smoothFreq]
  simp only [triangleAvg,sum_mul,div_mul_eq_mul_div]

lemma nextFreq (p : G (s+1) → ℂ) (m : ℕ) (l : G s) :
    freq (nextLaw p m) l = turn p (later.F s) l * tri m l := by
  unfold freq nextLaw turn
  simp_rw [mul_left_comm (stdAddChar _) (3:ℂ),mul_sum]
  simp only [← mul_sum (a:=(3:ℂ))]
  rw [mul_assoc (3:ℂ),sum_mul]
  conv_lhs => rhs; rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro v _
  simp_rw [mul_left_comm (stdAddChar _) (p _),← mul_sum]
  change p (child v) * freq (smooth m (later.F s v)) l = _
  rw [smoothFreq]
  ring

def law (p : Param) (I J : ℕ) : (n k m : ℕ) → G (k+1) → ℂ
  | 0,_k,m => initial p I m
  | n+1,k,m => nextLaw (law p I J n (k+1) J) m

def factor (I J : ℕ) : ℕ → ℕ → ℝ
  | 0,k => Real.sqrt (3/3^(k+1)) * (3^(k+1)/(3*I))
  | n+1,k => factor I J n (k+1) * Real.sqrt (3/3^(k+1)) * (3^(k+1)/J)

lemma factorPos (I J n k : ℕ) : 0 ≤ factor I J n k := by
  induction n generalizing k with
  | zero => rw [factor]; positivity
  | succ n ih => rw [factor]; have := ih (k+1); positivity

theorem chain (p : Param) (I J n k m : ℕ) (hi : 0<I) (hj : 0<J)
    (a : 3*I ≤ 3^(k+1)) (b : J ≤ 3^(k+1)) :
    Damp (law p I J n k m) m (factor I J n k) := by
  induction n generalizing k m with
  | zero =>
    intro l hl
    rw [law,factor,initialFreq,norm_mul]
    have t := p.start k I l hl a hi
    push_cast at t
    exact mul_le_mul_of_nonneg_right t (norm_nonneg _)
  | succ n ih =>
    intro l hl
    rw [law,factor,nextFreq,norm_mul]
    have d : 3^(k+1) ≤ (3:ℕ)^(k+2) := pow_le_pow_right₀ (by decide) (by omega)
    have t := ih (k+1) J (a.trans d) (b.trans d)
    have h : 3*J ≤ 3^(k+2) := by rw [pow_succ' 3 (k+1)]; exact Nat.mul_le_mul_left 3 b
    exact mul_le_mul_of_nonneg_right (stepBound k later _ l hl J h hj _ (factorPos _ _ _ _) t) (norm_nonneg _)
#print axioms chain
