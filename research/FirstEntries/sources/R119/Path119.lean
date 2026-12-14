module
public import Price119
@[expose] public section
namespace R119
open FourRoute CollatzLocal.Narrow
set_option maxHeartbeats 900000
noncomputable def slope (j e : ℕ) : ℝ := 2^e / 3^j

/-- The last arm is stored first. R is the slope divided by its running minimum. -/
inductive Path (v : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℝ → Prop
  | root (hv : v%3=2) : Path v [] v 0 0 1
  | main {w x j e r} (p : Path v w x j e r) :
      Path v (0::w) (4*x) j (e+2) (4*r)
  | one {w x j e r z} (p : Path v w x j e r) (h : Odd z)
      (a : 3*z+1=2*x) (m : z%3=2) :
      Path v (1::w) z (j+1) (e+1) (max 1 (2*r/3))
  | two {w x j e r z} (p : Path v w x j e r) (h : Odd z)
      (a : 3*z+1=2*x) (m : 2*z%3=2) :
      Path v (2::w) (2*z) (j+1) (e+2) (4*r/3)

variable {v x y j e k f : ℕ} {r s : ℝ} {w u : List ℕ}

theorem Path.branch (p : Path v w x j e r) (b : Second x y) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 ∧
      Path v (d::w) y (j+1) (e+d) (max 1 ((2:ℝ)^d*r/3)) := by
  obtain ⟨m,z,d,hd,h,a,rfl⟩ := b
  interval_cases d
  · norm_num at m ⊢
    exact ⟨1,by decide,by decide,by simpa using p.one h a m⟩
  · have hr : 1 ≤ r := by
      clear a
      induction p with
      | root => exact le_rfl
      | main _ ih => linarith
      | one => exact le_max_left _ _
      | two _ _ _ _ ih => linarith
    norm_num at m ⊢
    exact ⟨2,by decide,by decide,by norm_num [max_eq_right (by linarith : 1 ≤ 4*r/3)]; exact p.two h a m⟩

theorem Path.trace (p : Path v w x j e r) : Trace v x j e ∧ x%3=2 := by
  induction p with
  | root h => exact ⟨.refl (by omega),h⟩
  | main _ ih => exact ⟨ih.1.doubles 2,by have := ih.2; omega⟩
  | one _ h a m ih => exact ⟨ih.1.letter (by decide) h a,m⟩
  | two _ h a m ih => exact ⟨(ih.1.letter (d:=1) (by decide) h a).doubles 1,m⟩

/-- Equality of terminal integer and halving clock recovers every arm. -/
theorem Path.decode (p : Path v w x j e r) (q : Path v u y k f s)
    (hx : x=y) (he : e=f) : w=u ∧ j=k ∧ r=s := by
  induction p generalizing u y k f s with
  | root => cases q <;> simp <;> omega
  | main p ih | one p _ _ _ ih | two p _ _ _ ih =>
    cases q <;> (try simp only [Nat.odd_iff] at *) <;>
      first | omega | (have eq := ih (by assumption) (by omega) (by omega); obtain ⟨rfl,rfl,rfl⟩ := eq; exact ⟨rfl,rfl,rfl⟩)

theorem Path.interval (p : Path v w x j e r) :
    1 ≤ r ∧ slope j e ≤ r ∧ (x:ℝ) ≤ slope j e * v ∧
      slope j e * v ≤ (x:ℝ) + j*r := by
  unfold slope
  induction p with
  | root => simp
  | main p ih =>
    obtain ⟨a,b,c,d⟩ := ih
    rw [pow_add,mul_div_right_comm]
    push_cast
    refine ⟨by linarith,?_,?_,?_⟩ <;> linarith
  | @one w x j e r z p h a m ih =>
    have ha : 3*(z:ℝ)+1=2*x := by exact_mod_cast a
    have hb : 2*r/3 ≤ max 1 (2*r/3) := le_max_right _ _
    have hc : 1 ≤ max 1 (2*r/3) := le_max_left _ _
    obtain ⟨a,b,c,d⟩ := ih
    rw [pow_succ,pow_succ,← div_mul_div_comm]
    push_cast
    refine ⟨hc,?_,?_,?_⟩ <;> linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg j)]
  | @two w x j e r z p h a m ih =>
    have ha : 3*(z:ℝ)+1=2*x := by exact_mod_cast a
    obtain ⟨a,b,c,d⟩ := ih
    rw [pow_add,pow_succ (3:ℝ) j,← div_mul_div_comm]
    push_cast
    refine ⟨by linarith,?_,?_,?_⟩ <;> linarith

#print axioms Path.decode
#print axioms Path.interval
end R119
end
