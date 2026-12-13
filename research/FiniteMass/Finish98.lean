import Band98
import Slack97
open R97 Finset
noncomputable section
namespace R98

lemma constants (k i : ℕ) (h : k+i=409) :
    2*3^k/3^215 * (3^(19*k+207) / (((5:ℝ)*3^212)*(17*3^213)^18)^2) = cap i := by
  unfold cap
  rw [div_pow,one_pow]
  field_simp
  rw [mul_right_comm _ (25:ℝ),← pow_mul,← pow_add,← pow_add,show k+(19*k+207)+20*i=8387 by omega]
  norm_num only [show (5:ℝ)^2 = 25 by norm_num]

theorem layerCap (p : Param) (i : ℕ) (hi : i<195) : fullBand p (409-i) ≤ cap i :=
  (nineteen p _ (by omega : 215 ≤ 409-i)).trans_eq (constants _ _ (by omega))

theorem deepEnergy (p : Param) :
    (∑ i ∈ range 195, fullBand p (409-i)) ≤ 6/100000000 :=
  (sum_le_sum (fun i hi => layerCap p i (mem_range.mp hi))).trans (capSum 195)
#print axioms deepEnergy

open ZMod AddChar
lemma exactZero (k m : ℕ) (h : 3^(k+1) ∣ m) (l : G (k+1)) (hl : IsUnit l) :
    tri m l = 0 := by
  have z : (m:G (k+1)) = 0 := (natCast_eq_zero_iff _ _).mpr h
  let : Nontrivial (G (k+1)) := ⟨top k,0,topNe k⟩
  have u : stdAddChar l ≠ 1 := fun e => hl.ne_zero
    (injective_stdAddChar (by simpa using e : stdAddChar l = stdAddChar 0))
  have a : boxSum m l * (stdAddChar l-1) = 0 := by
    unfold boxSum
    rw [sum_mul]
    let f := fun i : ℕ => stdAddChar (l*(i:G (k+1)))
    have e (i : ℕ) : stdAddChar (l*(i:G (k+1))) * (stdAddChar l-1) = f (i+1)-f i := by
      unfold f
      rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,map_add_eq_mul,mul_sub,mul_one]
    simp_rw [e]
    rw [sum_range_sub f]
    simp [f,z]
  rw [tri,(mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr u),zero_div,zero_pow (by decide : 2 ≠ 0)]

lemma shallow (p : Param) (k : ℕ) (h : k<215) : fullBand p k = 0 := by
  unfold fullBand band
  apply sum_eq_zero
  intro l _
  split
  next hl =>
    rw [law,nextFreq,exactZero k _ (pow_dvd_pow 3 h) l hl,mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  next => rfl

theorem allEnergy (p : Param) :
    (∑ i ∈ range 410, fullBand p (409-i)) ≤ 6/100000000 := by
  have eq : ∑ i ∈ range 195, fullBand p (409-i) = ∑ i ∈ range 410, fullBand p (409-i) := by
    apply sum_subset (range_mono (by decide : 195 ≤ 410))
    intro i hi ni
    simp only [mem_range] at hi ni
    exact shallow p _ (by omega)
  rw [← eq]
  exact deepEnergy p
#print axioms allEnergy

open R91 R93 R96
-- This interface isolates the still-required comparison with the R93 kernel.
def Comparison (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k))) :=
  ∀ b x, ∃ (r : Fin 9) (z : ℕ),
    avg (fun i => (rho D h k (K b) x i-1)^2) ≤
      9 * ∑ i ∈ range 410, fullBand (entry b r z) (409-i)

theorem energyOfComparison (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k)))
    (e : Comparison D h k K) : Energy D h k K := by
  intro b x
  obtain ⟨r,z,a⟩ := e b x
  exact a.trans (by linarith only [allEnergy (entry b r z)])

def Remaining := Comparison (high+408+22) high 408 (route (high+408))

theorem path98 (h : Remaining) : PathBound high 408 :=
  energyOfComparison _ _ _ _ h

theorem boost98 (h : Remaining) :
    Guarantee (high+408+22) high 408 (route (high+408)) := boost97 (path98 h)

theorem done98 (h : Remaining) : Goal high 408 := done97 (path98 h)
#print axioms path98
#print axioms boost98
#print axioms done98
