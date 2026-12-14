module
public import Leaves119
public import Entry118
public import Ninth118
@[expose] public section
namespace R119
open FourRoute R118.Safe CollatzLocal.Narrow Finset
set_option maxHeartbeats 1200000
variable {v x j e B : ℕ} {w : List ℕ} {r : ℝ}

/-- A single endpoint estimate transfers to every ancestor. -/
theorem Path.safe (p : Path v w x j e r) (h : 2*(B:ℝ)*r < x) :
    Guard B x j := by
  induction p with
  | root => exact fun _ hi => by omega
  | @main w x j e r p ih =>
    push_cast at h
    have q : Trace x (4*x) 0 2 := (Trace.refl p.trace.1.pos).doubles 2
    exact R118.Safe.join q (ih (by linarith)) (fun _ hi => by omega)
  | @one w x j e r z p ho a m ih =>
    have ha : 3*(z:ℝ)+1=2*x := by exact_mod_cast a
    have k := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (2*r/3))
      (by positivity : 0 ≤ 2*(B:ℝ))
    have hh : 2*(B:ℝ)*r < x := by linarith
    have u := mul_le_mul_of_nonneg_left p.interval.1 (by positivity : 0 ≤ 2*(B:ℝ))
    have l : 2*B < x := by exact_mod_cast (show 2*(B:ℝ)<x by linarith)
    have q : Trace x z 1 1 := (Trace.refl p.trace.1.pos).letter (d:=1) (by decide) ho a
    exact R118.Safe.join q (ih hh) (small_guard q l).1
  | @two w x j e r z p ho a m ih =>
    push_cast at h
    have ha : 3*(z:ℝ)+1=2*x := by exact_mod_cast a
    have hh : 2*(B:ℝ)*r < x := by linarith
    have u := mul_le_mul_of_nonneg_left p.interval.1 (by positivity : 0 ≤ 2*(B:ℝ))
    have l : 2*B < x := by exact_mod_cast (show 2*(B:ℝ)<x by linarith)
    have q : Trace x (2*z) 1 2 :=
      ((Trace.refl p.trace.1.pos).letter (d:=1) (by decide) ho a).doubles 1
    exact R118.Safe.join q (ih hh) (small_guard q l).1

def Cross (a : Node v) : Prop :=
  a.j ≤ 690000 ∧ a.r ≤ ((3^11991:ℕ):ℝ) ∧ ((3^11991:ℕ):ℝ) ≤ 4*a.r ∧
    a.r ≤ (2:ℝ)^16000*slope a.j a.e

theorem height {a : Node v} (bp : 0<B)
    (hv : 6*(2^16024*B) < v) (d : a.j ≤ 690000) (lo : a.r ≤ (2:ℝ)^16000*slope a.j a.e) :
    2*(B:ℝ)*a.r < a.x := by
  have jp : (a.j:ℝ) ≤ 690000 := by exact_mod_cast d
  have br : (1:ℝ) ≤ B := by exact_mod_cast bp
  have sr : 0 < slope a.j a.e := by unfold slope; positivity
  have vr : 6*((2:ℝ)^16024*B) < v := by exact_mod_cast hv
  rw [show 16024=16000+24 by decide,pow_add] at vr
  have l : 2*(B:ℝ)+a.j ≤ (6*2^24:ℝ)*B := by linarith
  have k := mul_le_mul l lo (zero_le_one.trans a.path.interval.1) (by positivity)
  have u := mul_lt_mul_of_pos_left vr sr
  have eq : (6*2^24:ℝ)*B*(2^16000*slope a.j a.e) =
      slope a.j a.e * (6*(2^16000*2^24*B)) := by ring
  rw [eq] at k
  linarith only [k.trans_lt u,a.path.interval.2.2.2]

theorem crossing {a : Node v} (bp : 0<B)
    (hv : 6*(2^16024*B) < v) (hu : v ≤ 2^16031*B) (h : Cross a) :
    Guard B a.x a.j ∧ 2^9591*B < a.x ∧ a.x ≤ 3^11991*(2^16031*B) := by
  have l := height bp hv h.1 h.2.2.2
  refine ⟨a.path.safe l,?_,?_⟩
  · have pow : (2:ℝ)^9592 ≤ ((3^11991:ℕ):ℝ) := by
      exact_mod_cast (by decide +kernel : (2:ℕ)^9592 ≤ 3^11991)
    rw [show 9592=9591+1 by decide,pow_succ] at pow
    have k := mul_le_mul_of_nonneg_left (pow.trans h.2.2.1) (Nat.cast_nonneg B)
    exact_mod_cast (show (2:ℝ)^9591*B < a.x by linarith only [k,l])
  · have k := a.path.interval.2.2.1.trans (mul_le_mul_of_nonneg_right
      (a.path.interval.2.1.trans h.2.1) (Nat.cast_nonneg v))
    exact le_trans (by exact_mod_cast k : a.x ≤ 3^11991*v) (Nat.mul_le_mul_left _ hu)

#print axioms crossing
end R119
end
