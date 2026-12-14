module
public import Sweep127
@[expose] public section
namespace R127
open CollatzLocal.Narrow
open CollatzLocal.Narrow.FinishGain
open CollatzLocal.Narrow.PowerLocal CollatzPosDens CollatzLocal.Narrow.LiftReplay
theorem common127 (h₀ : Span 0 60) (h₁ : Bridge.Eight)
    (h₂ : PowerPath.Family 128 270 300 190 44) (h₃ : Bridge.OuterCase)
    (ha : ArcCover) (hd : DelayRows 525) :
    ∃ F : Finset ℕ, Deficit F 2400 9591 436682 127891454 ∧
      ∀ y ∈ F, EarlyOffers y := by
  have hp := (h₀.short.join (Bridge.strideEight h₁ h₂ h₃)).early
  have h := Relax.profile hp
  obtain ⟨G,F,hg,hG,loss,good⟩ := select600_of_profiles h.primitive ha hd h.earlyOffers
  exact ⟨F, R127.route (Optimized.mixed127 hg hG loss), fun y hy => (good y hy).2⟩

theorem receivers127 :
    ∃ F : Finset ℕ, Deficit F 2400 9591 436682 127891454 ∧
      ∀ y ∈ F, EarlyOffers y :=
  common127 PowerLocal.lower TwinClaim.eight PowerPath.longFamily
    (@PowerGuard.outer39) Trace.arc_cover Delayed.rows

#print axioms receivers127
end R127
end
