module
public import Level.Count.AllSizes
public import Main116
/- Adapted from Rahil Banthia, collatz-density-local 11411b5,
   JoinedCount.assemble and AllSizes. Stop at the common receiver set,
   before introducing the tree specific to target one. -/
@[expose] public section
namespace CollatzLocal.Narrow.FinishGain
open PowerLocal CollatzPosDens LiftReplay

theorem common116 (h₀ : Span 0 60) (h₁ : Bridge.Eight)
    (h₂ : PowerPath.Family 128 270 300 190 44) (h₃ : Bridge.OuterCase)
    (ha : ArcCover) (hd : DelayRows 525) :
    ∃ F : Finset ℕ, bad F 2400 2402 313304 1 * 2^398 ≤ 3^4801 ∧
      ∀ y ∈ F, Offers y := by
  have hp := (h₀.short.join (Bridge.strideEight h₁ h₂ h₃)).early
  have h := Relax.profile hp
  obtain ⟨G,F,hg,hG,loss,good⟩ := select600_of_profiles h.primitive ha hd h.offers
  exact ⟨F, Optimized.count398 hg hG loss (Or.inl rfl), fun y hy => (good y hy).2⟩

end CollatzLocal.Narrow.FinishGain

namespace CollatzLocal.Narrow
theorem receivers116 :
    ∃ F : Finset ℕ, bad F 2400 2402 313304 1 * 2^398 ≤ 3^4801 ∧
      ∀ y ∈ F, Offers y :=
  FinishGain.common116 PowerLocal.lower TwinClaim.eight PowerPath.longFamily
    (@PowerGuard.outer39) Trace.arc_cover Delayed.rows
end CollatzLocal.Narrow

namespace R116
open Finset CollatzPosDens.Level.FixedTime
open scoped Classical

/-- Uniform in the target coprime to three. Both deadlines hold for the same starts. -/
theorem fixedTarget {u N : ℕ} (h3 : ¬3 ∣ u) (hN : 2^3743553810*u ≤ N) :
    N ≤ 2^3742996211*u*
      #{n ∈ range N | N < 3*n ∧ Odd n ∧
        ReachWithin collatz u n ⌊(10.42818 : ℝ)*Real.log n⌋₊ ∧
        ReachWithin collatzAccel (oddPart u) n ⌊(3.47606 : ℝ)*Real.log n⌋₊} := by
  obtain ⟨F,loss,offers⟩ := CollatzLocal.Narrow.receivers116
  exact fromProfile loss offers h3 hN

private theorem floorAll {a b u N z : ℕ} (hu : 0 < u) (h : a ≤ b)
    (count : 2^b*u ≤ N → N ≤ 2^a*u*z) : N / (2^b*u) ≤ z := by
  by_cases c : 2^b*u ≤ N
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^b*u from by positivity)
    exact (Nat.mul_div_le N _).trans ((count c).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))))
  · rw [Nat.div_eq_of_lt (lt_of_not_ge c)]
    exact Nat.zero_le _

theorem allN {u : ℕ} (h3 : ¬3 ∣ u) (N : ℕ) :
    N / (2^3743553810*u) ≤ (band u N).card :=
  floorAll (a := 3742996211) (Nat.pos_of_ne_zero (fun e => h3 (e ▸ dvd_zero _)))
    (by decide) (fun h => fixedTarget h3 h)

#print axioms allN
#print axioms fixedTarget
end R116
end
