module
public import Build130
public import Tree122
import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace R130
open Finset Real CollatzLocal.Narrow R119
open scoped Classical
set_option maxHeartbeats 2000000

/-- The spread at any fixed odd depth is controlled by the live floor,
    independently of the modulus, the depth and the common root. -/
theorem slope_window {j e f h : ℕ} {M : ℝ}
    (lo : M ≤ 4 * ((2:ℝ)^h * R119.slope j e))
    (hi : R119.slope j f ≤ M) : f ≤ e + h + 2 := by
  have step := hi.trans lo
  rw [R119.slope, R119.slope, ←mul_div_assoc, ←mul_div_assoc,
    div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 3^j)] at step
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
  rw [pow_add,pow_add,mul_comm _ ((2:ℝ)^2),mul_comm ((2:ℝ)^e),show (2:ℝ)^2=4 by norm_num]
  exact step

theorem spread {v : ℕ} {a b : Node v} (ha : R130.Cross a) (hb : R130.Cross b)
    (hj : a.j=b.j) : b.e ≤ a.e + 1555 + 2 := by
  apply slope_window (j:=a.j) (M:=((3^11991:ℕ):ℝ))
  · exact ha.2.2.1.trans (mul_le_mul_of_nonneg_left ha.2.2.2 (by norm_num))
  rw [hj]
  exact b.path.interval.2.1.trans hb.2.1

/-- Equal compressed labels of successes recover the full clock. -/
theorem recover {v : ℕ} {a b : Node v} (ha : R130.Cross a) (hb : R130.Cross b)
    (hj : a.j=b.j) (he : a.e % 1558=b.e % 1558) : a.e=b.e := by
  have l := spread ha hb hj
  have r := spread hb ha hj.symm
  omega

def Rich (v : ℕ) : Prop :=
  ∃ (j e : ℕ) (A : Finset (Node v)), j ≤ 690000 ∧ 2^17071 ≤ A.card ∧
    ∀ a ∈ A, a.j=j ∧ a.e=e ∧ R130.Cross a

theorem rich {v : ℕ} (hv : v%3=2) (high : 6*(2^1571*1)<v) : R130.Rich v := by
  obtain ⟨W,c,hw⟩ := Weights.uniform
  let a : Node v := ⟨_,_,_,_,_,Path.root hv⟩
  have on : On a := by
    refine ⟨Nat.zero_le _, (by change (1:ℝ) ≤ M; linarith only [mp]), Or.inl ?_⟩
    change (1:ℝ) ≤ 2^1555*R119.slope 0 0
    rw [R119.slope,pow_zero,pow_zero,div_one,mul_one]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨A,hA,p⟩ := grow c hw high (2^21) a 1 on (Nat.le_add_left _ _) zero_lt_one
    (by change (1:ℝ) ≤ (219/220:ℝ)^0; simp) (at_one hw _)
  have h := fun x hx => (hA x hx).1
  have size : A.card ≤ X := (leaf_count (fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩)).trans
    (show 2^61*3^11991 ≤ (2:ℕ)^19067 from by decide +kernel)
  have lc := low_budget (A:=A.filter fun x => Low x floorS)
    (fun x hx => ⟨(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
  have s : (A.card:ℝ)/X ≤ 1 := (div_le_one (by exact_mod_cast xp : (0:ℝ)<X)).mpr
    (by exact_mod_cast size)
  let H := A.filter R130.Cross
  let T : Finset (ℕ × ℕ) := range 690001 ×ˢ range 1558
  let f := fun x : Node v => (x.j,x.e % 1558)
  have map : ∀ x ∈ H, f x ∈ T := by
    intro x hx
    have hx' : R130.Cross x := (mem_filter.mp hx).2
    have d := hx'.1
    simp only [T,f,mem_product,mem_range]
    clear * - d
    exact ⟨by omega, Nat.mod_lt x.e (by decide : 0 < 1558)⟩
  have paid : budget X 690000 1 ≤ 1+20000*(291/1000) + (20000/(2:ℝ)^17106)*H.card := by
    apply p.trans
    unfold Pay H
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [s,lc]
  have gap : 1+20000*(291/1000) + (20000/(2:ℝ)^17106)*↑((2:ℕ)^17071*T.card) <
      budget X 690000 1 := by
    have eq : (2:ℕ)^17071*T.card*2^35=2^17106*(690001*1558) := by
      unfold T
      rw [card_product,card_range,card_range,mul_right_comm,←pow_add]
    have e : (20000/(2:ℝ)^17106)*↑((2:ℕ)^17071*T.card) =
        20000*(690001*1558)/2^35 := by
      have cast_bound (n m : ℕ) (h : n*2^35=2^m*(690001*1558)) :
          (n:ℝ)*2^35=2^m*(690001*1558) := by exact_mod_cast h
      have ee : (↑((2:ℕ)^17071*T.card):ℝ)*2^35=2^17106*(690001*1558) := cast_bound _ _ eq
      rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
      rw [mul_assoc,ee]
      ring
    rw [e,budget,X,Nat.cast_pow,Nat.cast_ofNat,mul_one,mul_one,log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  clear_value T
  obtain ⟨⟨j,e⟩,_,U,k,g⟩ := R122.synchronize (k:=2^17071) (P:=1+20000*(291/1000)) (c:=20000/(2:ℝ)^17106) (V:=budget X 690000 1) H T f (by exact map) (by positivity) paid gap
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.two_pow_pos 17071).trans_le k)
  have good {y} (hy : y ∈ U) : y.j=j ∧ y.e % 1558=e ∧ R130.Cross y := by
    obtain ⟨m,eq⟩ := g y hy
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq,(mem_filter.mp m).2⟩
  obtain ⟨jx,ex,cx⟩ := good hx
  refine ⟨j,x.e,U,jx ▸ cx.1,k,?_⟩
  intro y hy
  obtain ⟨jy,ey,cy⟩ := good hy
  exact ⟨jy,recover cy cx (jy.trans jx.symm) (ey.trans ex.symm),cy⟩

#print axioms recover
#print axioms R130.rich
end R130
end
