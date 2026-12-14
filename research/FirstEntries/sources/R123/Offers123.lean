module
public import Mid123
public import Sweep122
/- Adapted from Rahil Banthia, collatz-density-local 11411b5 (Apache-2.0).
   Isolated clock threshold experiment. Source selection in mid.py. -/
@[expose] public section
namespace CollatzLocal.Narrow
open Finset Five FourRoute CollatzPosDens.Level.FixedTime
variable {N t : ℕ}
theorem at_level123 (ht : 0 < t) (h : 2 ^ 322073 * t ≤ N) :
    322071 ≤ clockLevel N t := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hh : (2 : ℝ) ^ (322073 : ℕ) * t ≤ N := by exact_mod_cast h
  rw [show 322073 = (322071 : ℕ) + 2 by decide, pow_add] at hh
  have hb : (2 : ℝ) ^ (322071 : ℕ) ≤ N / (9 / 4 : ℝ) / t := by
    rw [le_div_iff₀ ht0, le_div_iff₀ (by norm_num)]
    have hpos : 0 ≤ (2 : ℝ) ^ (322071 : ℕ) * t := by positivity
    linarith only [hh,hpos]
  have hh' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hb
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hh'
  push_cast at hh'
  exact hh'

/-- Successful classes supply a terminal family at every later binary scale. -/
def EarlyOffers (y : ℕ) : Prop :=
  ∀ N t : ℕ, 1024 ≤ t → t % 3 ^ 2400 = y → 322071 ≤ clockLevel N t → VisitPack N t

open CollatzPosDens Active
set_option exponentiation.threshold 2500
set_option maxRecDepth 6144
private theorem low_mod_aux {a b : ℕ} (h : a ≤ b) (t : ℕ) :
    t % 3 ^ b % 3 ^ a = t % 3 ^ a :=
  Nat.mod_mod_of_dvd t (pow_dvd_pow 3 h)

attribute [local irreducible] upperFine restrictNative fine

theorem offer123 (hf : BothForecasts) (A : Finset BWord) (α : BWord → ℝ) (x : ℕ)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (_ : 1 ≤ x) (_ : x < 3 ^ 2400) (ha : x % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine x)) : EarlyOffers x := by
  intro N t ht he hL
  subst x
  rw [upper_mod] at hs
  rw [low_mod_aux (by decide : 41 ≤ 2400)] at ha
  have ht' : 1 ≤ t := le_trans (by decide) ht
  obtain ⟨hm, hl⟩ := hf hA hα ht' ha hs
  rcases lt_or_ge (clockLevel N t) 149999998 with hu | hu
  · exact visit123 ht' hL hu hA hα hm
  exact late_pack ht' hl hu


namespace Relax
open LiftReplay
theorem Profile.earlyOffers (h : Profile) : ForecastGoal EarlyOffers := by
  apply offer123
  intro A α t hA hα ht ha hs
  exact forecast_apply_of_init h.initiate hA hα ht ha hs
end Relax
end CollatzLocal.Narrow
namespace R123
open CollatzLocal.Narrow
open CollatzLocal.Narrow.FinishGain
open CollatzLocal.Narrow.PowerLocal CollatzPosDens CollatzLocal.Narrow.LiftReplay
theorem common123 (h₀ : Span 0 60) (h₁ : Bridge.Eight)
    (h₂ : PowerPath.Family 128 270 300 190 44) (h₃ : Bridge.OuterCase)
    (ha : ArcCover) (hd : DelayRows 525) :
    ∃ F : Finset ℕ, Deficit F 2400 9591 446091 128985219 ∧
      ∀ y ∈ F, EarlyOffers y := by
  have hp := (h₀.short.join (Bridge.strideEight h₁ h₂ h₃)).early
  have h := Relax.profile hp
  obtain ⟨G,F,hg,hG,loss,good⟩ := select600_of_profiles h.primitive ha hd h.earlyOffers
  exact ⟨F, R122.Sweep.nine (Optimized.mixed398 hg hG loss), fun y hy => (good y hy).2⟩

theorem receivers123 :
    ∃ F : Finset ℕ, Deficit F 2400 9591 446091 128985219 ∧
      ∀ y ∈ F, EarlyOffers y :=
  common123 PowerLocal.lower TwinClaim.eight PowerPath.longFamily
    (@PowerGuard.outer39) Trace.arc_cover Delayed.rows

#print axioms receivers123
end R123
end
