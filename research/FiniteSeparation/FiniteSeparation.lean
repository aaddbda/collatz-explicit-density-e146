import Separation

/-!
A finite necessary condition for two boundaries with common distinct centers.
Uses Survival.Boundary from GettysburgResearch/collatz, PR 252.
The two pairs of dates may differ.
-/
namespace FiniteSeparation
open Survival
variable {h u v : Int} {N i j b c k l d f : Nat}

private theorem scaled_gap (t : Boundary h N u v i j b c) :
    100 * (u-v).natAbs ≤ 2^(N-2*j) * 3^b * (4^(j-i) + 9^(j-i)) := by
  have hij := t.ij
  have hj := t.hj
  have a : 100 * u.natAbs ≤ 2^(N-2*j) * 3^b * 4^(j-i) := by
    apply Nat.le_trans t.left.small
    rw [show N-2*i = (N-2*j) + 2*(j-i) by omega, Nat.pow_add, Nat.pow_mul,
        Nat.mul_right_comm, show (2:Nat)^2 = 4 by decide]
    exact Nat.le_refl _
  have z : 100 * v.natAbs ≤ 2^(N-2*j) * 3^b * 9^(j-i) := by
    apply Nat.le_trans t.right.small
    have q := Nat.pow_le_pow_right (by decide : 0 < 3) t.growth
    rw [Nat.pow_add, Nat.pow_mul] at q
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ q
  rw [Nat.mul_add]
  exact Nat.le_trans (Nat.mul_le_mul_left 100 (Int.natAbs_sub_le u v))
    (by rw [Nat.mul_add]; exact Nat.add_le_add a z)

private theorem peakDiv {p x y : Nat} {z : Int}
    (a : (p : Int)^x ∣ z) (b : (p : Int)^y ∣ z) :
    p^(max x y) ∣ z.natAbs := by
  rcases Nat.le_total x y with hxy | hyx
  · rw [Nat.max_eq_right hxy]
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr b
  · rw [Nat.max_eq_left hyx]
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr a

theorem shifted (ne : u ≠ v)
    (t : Boundary h N u v i j b c) (r : Boundary h N u v k l d f) :
    100 * 4^(j-l) * 3^(d-b) ≤ 4^(j-i) + 9^(j-i) := by
  have lb : 2^(max (N-2*j) (N-2*l)) * 3^(max b d) ≤ (u-v).natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega : u-v ≠ 0))
    apply ((show Nat.Coprime 2 3 from by decide).pow _ _).mul_dvd_of_dvd_of_dvd
    · exact peakDiv (p := 2) t.two r.two
    · exact peakDiv (p := 3) t.three r.three
  have hj := t.hj
  have hl := r.hj
  rw [show max (N-2*j) (N-2*l) = N-2*j + 2*(j-l) by omega,
      show max b d = b + (d-b) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_mul] at lb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(N-2*j) * 3^b from Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  apply Nat.le_trans _ (scaled_gap t)
  apply Nat.le_trans _ (Nat.mul_le_mul_left 100 lb)
  change 2^(N-2*j)*3^b*(100 * (2^2)^(j-l) * 3^(d-b)) ≤ _
  exact Nat.le_of_eq (by ac_rfl)

theorem shifted_delta {base delta : Nat} (ne : u ≠ v)
    (t : Boundary h N u v i j b c) (r : Boundary h N u v k l (base+delta) f)
    (step : b ≤ base + 2*(i-k)) :
    100 * 4^(j-l) * 3^(delta - 2*((j-l)+(l-k)-(j-i))) ≤ 4^(j-i) + 9^(j-i) := by
  apply Nat.le_trans _ (shifted ne t r)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide : 0 < 3)
  have := t.ij
  have := r.ij
  omega

theorem gap_three {base delta : Nat} (ne : u ≠ v)
    (t : Boundary h N u v i j b c) (r : Boundary h N u v k l (base+delta) f)
    (step : b ≤ base + 2*(i-k)) (e : j-i ≤ 3) (e' : l-k ≤ 3) :
    delta ≤ 2 := by
  have q := shifted_delta ne t r step
  have hi := t.ij
  have hk := r.ij
  have r4 := Nat.pow_le_pow_right (by decide : 0 < 4) e
  have r9 := Nat.pow_le_pow_right (by decide : 0 < 9) e
  have top := Nat.le_trans q (Nat.add_le_add r4 r9)
  have bot := Nat.le_mul_of_pos_right (100*4^(j-l)) (show 0 < 3^(delta - 2*((j-l)+(l-k)-(j-i))) from Nat.pow_pos (by decide))
  have sj : j-l ≤ 1 := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 4) (show 2 ≤ j-l by omega)
    omega
  have ej : j-i = 3 := by
    apply Classical.byContradiction
    intro h
    have x := Nat.pow_le_pow_right (by decide : 0 < 4) (show j-i ≤ 2 by omega)
    have y := Nat.pow_le_pow_right (by decide : 0 < 9) (show j-i ≤ 2 by omega)
    have z := Nat.pow_pos (n := j-l) (by decide : 0 < 4)
    omega
  apply Classical.byContradiction
  intro h
  by_cases z : j-l = 0
  · have := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 3 ≤ delta - 2*((j-l)+(l-k)-(j-i)) by omega)
    rw [z] at top
    rw [z] at this
    omega
  · have s : j-l = 1 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 1 ≤ delta - 2*((j-l)+(l-k)-(j-i)) by omega)
    rw [s] at top
    rw [s] at this
    omega

#print axioms shifted_delta
#print axioms gap_three
end FiniteSeparation
