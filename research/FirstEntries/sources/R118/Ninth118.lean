module
public import Relative118
/- Adapted from Banthia, collatz-density-local 11411b5, Apache-2.0.
   New ninth sweep after FinishGain.terminal, repriced Thin. -/
@[expose] public section
namespace R118.Ninth
open CollatzLocal.Narrow Finset
set_option maxHeartbeats 2000000
theorem cube : CubeGain 279 8 6 1 := checked_cube (by decide +kernel)

theorem nine {G : Finset ℕ} (h : Deficit G 2400 2402 313304 26083328) :
    Deficit G 2400 9591 446195 129010648 := by
  have prev := FinishGain.terminal (sweepLaw G) h
  have hv : Lower 11991 52 0 19303 116208922 0 12801726 :=
    lower_last (D:=370) cube (by decide +kernel)
  exact sweep_step (b:=52) (p:=0) (T:=19303) (v:=12801726)
    (sweepLaw G) long_polygon prev hv (by decide)

end R118.Ninth
namespace CollatzLocal.Narrow.FinishGain
open PowerLocal CollatzPosDens LiftReplay

theorem common118 (h₀ : Span 0 60) (h₁ : Bridge.Eight)
    (h₂ : PowerPath.Family 128 270 300 190 44) (h₃ : Bridge.OuterCase)
    (ha : ArcCover) (hd : DelayRows 525) :
    ∃ F : Finset ℕ, Deficit F 2400 9591 446195 129010648 ∧
      ∀ y ∈ F, Offers y := by
  have hp := (h₀.short.join (Bridge.strideEight h₁ h₂ h₃)).early
  have h := Relax.profile hp
  obtain ⟨G,F,hg,hG,loss,good⟩ := select600_of_profiles h.primitive ha hd h.offers
  exact ⟨F, R118.Ninth.nine (Optimized.mixed398 hg hG loss), fun y hy => (good y hy).2⟩

end CollatzLocal.Narrow.FinishGain

namespace CollatzLocal.Narrow
theorem receivers118 :
    ∃ F : Finset ℕ, Deficit F 2400 9591 446195 129010648 ∧
      ∀ y ∈ F, Offers y :=
  FinishGain.common118 PowerLocal.lower TwinClaim.eight PowerPath.longFamily
    (@PowerGuard.outer39) Trace.arc_cover Delayed.rows
end CollatzLocal.Narrow

namespace R118.Ninth
open CollatzLocal.Narrow Finset
private theorem thin_price {a b d e m l D : ℕ} (hd : 0 < d) (he : 0 < e)
    (heq : 65536 = d * e)
    (h : a ^ 65536 * 2 ^ D ≤ b ^ 65536)
    (ht : (2 * b) ^ d ≤ 3 ^ d * 2 ^ m) (hl : m * e ≤ l * 65536 + D) :
    2 * a ≤ 3 * 2 ^ l := by
  rw [heq] at h hl
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos hd he).ne').mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  calc
    _ = 2 ^ (d * e) * (a ^ (d * e) * 2 ^ D) := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ (d * e) * b ^ (d * e) := Nat.mul_le_mul_left _ h
    _ = ((2 * b) ^ d) ^ e := by rw [← mul_pow, pow_mul]
    _ ≤ (3 ^ d * 2 ^ m) ^ e := Nat.pow_le_pow_left ht _
    _ = 3 ^ (d * e) * 2 ^ (m * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 3 ^ (d * e) * 2 ^ (l * (d * e) + D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)
    _ = _ := by rw [mul_pow (3 : ℕ), ← pow_mul (2 : ℕ), mul_assoc, pow_add]

private theorem class_price :
    (2 * (3 : ℕ) ^ 11990) ^ 16 ≤ 3 ^ 16 * 2 ^ 304050 := by decide +kernel

private theorem half_cell {F : Finset ℕ} {q R C D L : ℕ}
    (h : Deficit F q R C D) (ht : q + R = 11991)
    (hl : 304050 * 4096 ≤ L * 65536 + D)
    (i : ℕ) (hi : i = 1 ∨ i = 2) :
    2 * bad F q R C i ≤ 3 * 2 ^ L := by
  have hi' := h i hi
  rw [show q + R - 1 = 11990 by omega] at hi'
  exact thin_price (d := 16) (e := 4096) (m := 304050) (b := 3 ^ 11990)
    (by decide) (by decide) (by decide) hi' class_price hl

private theorem four_parts {a b x y t : ℕ}
    (ha : 4 * t ≤ a) (hx : 2 * x ≤ 3 * t) (hy : 2 * y ≤ 3 * t)
    (hh : a ≤ b + x + y) : t ≤ b := by omega

open Classical in
theorem quarter_survives {A F : Finset ℕ} {q R C D L : ℕ} (hq : 0 < q)
    (h : Deficit F q R C D) (ht : q + R = 11991)
    (hl : 304050 * 4096 ≤ L * 65536 + D)
    (hp : 2 ^ (2 + L) ≤ A.card)
    (hm : ∀ x ∈ A, x < 3 ^ 11991 ∧ ¬ 3 ∣ x) :
    2 ^ L ≤ #{x ∈ A | Routed F q R C x} := by
  rw [pow_add] at hp
  exact four_parts (show 4 * 2 ^ L ≤ A.card from hp)
    (half_cell h ht hl 1 (.inl rfl)) (half_cell h ht hl 2 (.inr rfl))
    (discard_bound (F := F) (R := R) (C := C) hq (by rw [ht]; exact hm))


open Classical in
theorem threshold :
    ∃ F : Finset ℕ, (∀ y ∈ F, Offers y) ∧
    ∀ A : Finset ℕ, 2^17037 ≤ A.card →
      (∀ x ∈ A, x < 3^11991 ∧ ¬3 ∣ x) →
      2^17035 ≤ #{x ∈ A | Routed F 2400 9591 446195 x} := by
  obtain ⟨F,h,f⟩ := receivers118
  exact ⟨F,f,fun _ ha hu => quarter_survives (by decide) h (by decide) (by decide) ha hu⟩

#print axioms threshold
end R118.Ninth
end
