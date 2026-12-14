module
public import Relative118
/- Adapted from Banthia, collatz-density-local 11411b5, Apache-2.0.
   New ninth sweep after FinishGain.terminal, repriced Thin. -/
@[expose] public section
namespace R122.Sweep
open CollatzLocal.Narrow Finset
set_option maxHeartbeats 2000000
theorem cube : CubeGain 277 8 6 1 := checked_cube (by decide +kernel)

theorem nine {G : Finset ℕ} (h : Deficit G 2400 2402 313304 26083328) :
    Deficit G 2400 9591 446091 128985219 := by
  have prev := FinishGain.terminal (sweepLaw G) h
  have hv : Lower 11991 52 0 19199 116208922 0 12776297 :=
    lower_last (D:=368) cube (by decide +kernel)
  exact sweep_step (b:=52) (p:=0) (T:=19199) (v:=12776297)
    (sweepLaw G) long_polygon prev hv (by decide)

end R122.Sweep
namespace R122
open CollatzLocal.Narrow
open CollatzLocal.Narrow.FinishGain
open CollatzLocal.Narrow.PowerLocal CollatzPosDens CollatzLocal.Narrow.LiftReplay
theorem common122 (h₀ : Span 0 60) (h₁ : Bridge.Eight)
    (h₂ : PowerPath.Family 128 270 300 190 44) (h₃ : Bridge.OuterCase)
    (ha : ArcCover) (hd : DelayRows 525) :
    ∃ F : Finset ℕ, Deficit F 2400 9591 446091 128985219 ∧
      ∀ y ∈ F, Offers y := by
  have hp := (h₀.short.join (Bridge.strideEight h₁ h₂ h₃)).early
  have h := Relax.profile hp
  obtain ⟨G,F,hg,hG,loss,good⟩ := select600_of_profiles h.primitive ha hd h.offers
  exact ⟨F, R122.Sweep.nine (Optimized.mixed398 hg hG loss), fun y hy => (good y hy).2⟩

theorem receivers122 :
    ∃ F : Finset ℕ, Deficit F 2400 9591 446091 128985219 ∧
      ∀ y ∈ F, Offers y :=
  common122 PowerLocal.lower TwinClaim.eight PowerPath.longFamily
    (@PowerGuard.outer39) Trace.arc_cover Delayed.rows

#print axioms receivers122
end R122
end
