module
public import Sweep118
@[expose] public section
namespace R118.First
open R118.Safe
open Finset CollatzLocal.Five CollatzLocal.Narrow FourRoute CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1200000
variable {u v t d a : ℕ}

/- Adapted from Banthia, HeightReserve, Apache-2.0. Two synchronized choices. -/
private theorem repeat_at {x p : ℕ} (h : tmap^[p] x = x) (k : ℕ) :
    tmap^[p*k] x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply,h,ih]

private theorem merge {x y : ℕ} (hx : TPeriodic x) (hy : TPeriodic y)
    (e : tmap^[a] x = tmap^[a] y) : x = y := by
  obtain ⟨p,hp,h⟩ := hx
  obtain ⟨q,hq,g⟩ := hy
  have le : a ≤ p*(q*a) :=
    (Nat.le_mul_of_pos_left _ hq).trans (Nat.le_mul_of_pos_left _ hp)
  have z := congrArg (tmap^[p*(q*a)-a]) e
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel le,
    repeat_at h, Nat.mul_left_comm p q, repeat_at g] at z
  exact z

private theorem unit_window (v : ℕ) (hv : ¬ 3 ∣ v) :
    ∃ j ≤ 3, v * 2 ^ j % 9 = 4 ∨ v * 2 ^ j % 9 = 7 := by
  have h : ∀ a : Fin 9, ¬ 3 ∣ a.val →
      ∃ j : Fin 4, a.val * 2 ^ j.val % 9 = 4 ∨ a.val * 2 ^ j.val % 9 = 7 := by
    decide +kernel
  obtain ⟨j, hj⟩ := h ⟨v % 9, Nat.mod_lt _ (by decide)⟩ (show ¬ 3 ∣ v % 9 by omega)
  refine ⟨j.val, Nat.le_of_lt_succ j.isLt, ?_⟩
  have hm : v * 2 ^ j.val % 9 = (v % 9) * 2 ^ j.val % 9 := by
    rw [Nat.mul_mod (v % 9), Nat.mod_mod, Nat.mul_mod v]
  rw [hm]
  exact hj


theorem anchor {B : ℕ} (hu : 0 < u) (h3 : ¬3 ∣ u) (hB : u ≤ B) :
    ∃ v d a, Trace u v d a ∧ d ≤ 1 ∧ v ≤ 64*B ∧ ¬TPeriodic v ∧ ¬3 ∣ v ∧
      6*(B+1) < v ∧ Guard B v d := by
  have ex : ∃ i : ℕ, B < 2^i*u :=
    ⟨B, Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hu)⟩
  have e := Nat.find_spec ex
  generalize he : Nat.find ex = i at e
  cases i with
  | zero => simp at e; omega
  | succ k =>
    let w := 2^k*u
    have lo : B < 2*w := by rw [pow_succ',mul_assoc] at e; exact e
    have up : w ≤ B := le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))
    have wp : 0 < w := by omega
    have nd : ¬3 ∣ w := fun h => (by decide : ¬3 ∣ 2)
      (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_right h3))
    have p : Trace u w 0 k := by simpa using (Trace.refl hu).doubles k
    have f : Trace u (64*w) 0 (k+6) := p.doubles 6
    by_cases hp : TPeriodic (64*w)
    · obtain ⟨j,hj,m⟩ := unit_window (8*w) (by omega)
      let z := 8*w*2^j
      let y := z/3
      have hz : z = 2^(3+j)*w := by unfold z; rw [pow_add,mul_right_comm]; rfl
      have zl : 8*w ≤ z := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
      have ey : 3*y+1 = z := by unfold y z; omega
      have ho : Odd y := by
        have ev : 2 ∣ z := by unfold z; exact dvd_mul_of_dvd_left (by omega) _
        rw [Nat.odd_iff]; omega
      have q : Trace u y 1 (k+(3+j)) := p.letter (by omega) ho (ey.trans hz)
      let v := 2^(3-j)*y
      have r : Trace u v 1 (k+6) := by
        rw [show k+6=k+(3+j)+(3-j) by omega]
        exact q.doubles _
      have eq : 3*v+2^(3-j) = 64*w := by
        unfold v
        rw [mul_left_comm, ← Nat.mul_succ,Nat.succ_eq_add_one,ey,hz,←mul_assoc,←pow_add,
          show 3-j+(3+j)=6 by omega]
        rfl
      have ub : 2^(3-j) ≤ 8 := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)
      have pv := Nat.two_pow_pos (3-j)
      have vn : ¬3 ∣ v := fun h => (by decide : ¬3 ∣ 2)
        (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_right
          (by unfold y z; omega)))
      refine ⟨v,1,k+6,r,le_rfl,by omega,fun h => ?_,vn,by omega,?_⟩
      · have bad := merge hp h ((trace_leads f).trans (trace_leads r).symm)
        omega
      · have dbl : Trace y v 0 (3-j) := by simpa using (Trace.refl ho.pos).doubles (3-j)
        intro i hi
        rw [show i=0 by omega, Function.iterate_zero_apply]
        have hh : oddPart v = oddPart y := dbl.oddPart_accel
        rw [hh,oddPart_of_odd ho]
        omega
    exact ⟨_,0,_,f,by decide,by omega,hp,by omega,by omega,fun _ h => by omega⟩

#print axioms anchor
end R118.First
end
