import Digits99
open R98 R97 ZMod Finset
noncomputable section
namespace R99
variable {s : ℕ}
def obs (p f : G s → ℂ) := ∑ x, p x * f x
def shift (m : ℕ) (f : G s → ℂ) (z : G s) := triangleAvg m (fun i => f (z+i))

lemma smoothObs (m : ℕ) (f : G s → ℂ) (z : G s) :
    obs (smooth m z) f = shift m f z := by
  unfold obs smooth
  simp_rw [mul_comm _ (f _),avgMul]
  rw [avgSum]
  simp [point,shift]

lemma startObs (p : Param) (i m : ℕ) (f : G s → ℂ) :
    obs (initial p i m) f = triangleAvg i (fun v => shift m f (p.F s v)) := by
  unfold obs initial
  simp_rw [mul_comm _ (f _),avgMul]
  rw [avgSum]
  simp_rw [mul_comm (f _)]
  exact congrArg (triangleAvg i) (funext fun v => smoothObs m f (p.F s v))

lemma nextObs (p : G (s+1) → ℂ) (m : ℕ) (f : G s → ℂ) :
    obs (nextLaw p m) f = obs p (gate (shift m f)) := by
  have e : obs p (gate (shift m f)) = 3*∑ v, p (child v)*shift m f (later.F s v) := by
    unfold obs
    simp_rw [asSum,mul_left_comm (p _) (3:ℂ)]
    rw [← mul_sum]
    conv_lhs => rhs; arg 2; ext; rw [mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  rw [e]
  unfold obs nextLaw
  simp_rw [mul_assoc (3:ℂ),sum_mul]
  rw [← mul_sum,sum_comm]
  simp_rw [mul_assoc,← mul_sum]
  simp_rw [← smoothObs]
  rfl

lemma shiftRed (m : ℕ) (f : G s → ℂ) (z : G (s+1)) :
    shift m (fun y => f (red s y)) z = shift m f (red s z) := by
  simp only [shift,triangleAvg,map_add,map_natCast]

theorem project (p : Param) (I J n k m : ℕ) (f : G (k+1) → ℂ) :
    obs (law p I J n (k+1) m) (fun x => f (red _ x)) =
    obs (law p I J n k m) f := by
  induction n generalizing k m with
  | zero =>
    rw [law,law,startObs,startObs]
    simp only [triangleAvg,shiftRed,compatF,map_add,map_natCast]
  | succ n ih =>
    rw [law,law,nextObs,nextObs,← ih (k+1) J (gate (shift m f))]
    congr 1
    rw [show shift m (fun y => f (red _ y)) = fun z => shift m f (red _ z) from funext (shiftRed _ _)]
    exact funext (gateRed _)
#print axioms project
