import Main
import Walk
namespace R91
set_option exponentiation.threshold 5000 in
lemma multiplier (D n : ℕ) (h : 0 < D)
    (e : D^53*2^4000 < (D+2*n)^53) :
    ((D:ℝ)/(D+2*n)) ^ (53/80:ℝ) < 1/2^50 := by
  have t : ((D:ℝ)/(D+2*n)) ^ (53:ℕ) < ((1:ℝ)/2^50) ^ (80:ℕ) := by
    rw [div_pow, div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact_mod_cast e
  by_contra! bad
  have b := pow_le_pow_left₀ (by positivity) bad 80
  rw [← Real.rpow_mul_natCast (by positivity),
    show (53/80:ℝ)*(↑(80:ℕ)) = ↑(53:ℕ) by norm_num, Real.rpow_natCast] at b
  exact t.not_ge b

def D₀ : ℕ := 3518810501581751276887196958
def steps : ℕ := (2^167-D₀)/2
lemma endDepth : D₀ + 2*steps = 2^167 := by decide
set_option exponentiation.threshold 5000 in
set_option maxRecDepth 8192 in
lemma certificate : D₀^53*2^4000 < (D₀+2*steps)^53 := by decide

lemma varianceNonneg (D : ℕ) (f : X D → ℂ) : 0 ≤ variance D f := by
  unfold variance energyMean
  positivity

theorem atR90 (f : X D₀ → ℂ) :
    variance (D₀+2*steps) (chain D₀ f steps) ≤ 1/2^50 * variance D₀ f := by
  apply (varianceChain D₀ (by decide) f steps).trans
  apply mul_le_mul_of_nonneg_right (multiplier D₀ steps (by decide) certificate).le
  exact varianceNonneg D₀ f
#print axioms atR90
end R91
