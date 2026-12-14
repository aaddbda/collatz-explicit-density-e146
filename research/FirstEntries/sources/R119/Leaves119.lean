module
public import Count119
@[expose] public section
namespace R119
open Finset
set_option maxHeartbeats 900000
variable {v D : ℕ} {A : Finset (Node v)}

theorem double_slope {j e f : ℕ} (he : e<f) :
    2*slope j e ≤ slope j f := by
  rw [slope,slope,←mul_div_assoc,←pow_succ']
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he) (by positivity)

def Low (a : Node v) (c : ℝ) : Prop :=
  a.r=1 ∧ c ≤ 2*slope a.j a.e ∧ slope a.j a.e < c

theorem low_count {c : ℝ} (h : ∀ a ∈ A, a.j ≤ D ∧ Low a c) :
    A.card ≤ (D+1)*(D+1) := by
  let f := fun a : Node v => (a.j,a.x%(D+1))
  have hmap : Set.MapsTo f (A : Set _) (↑(range (D+1) ×ˢ range (D+1))) := by
    intro a ha
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h a ha).1),
      mem_range.mpr (Nat.mod_lt _ (by omega))⟩
  have hin : Set.InjOn f (A : Set _) := by
    intro a ha b hb eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨d,ra,la,ua⟩ := h a ha
    obtain ⟨_,rb,lb,ub⟩ := h b hb
    rw [eq.1] at la ua
    have he : a.e=b.e := by
      rcases lt_trichotomy a.e b.e with l|l|l
      · exact (ub.not_ge (la.trans (double_slope l))).elim
      · exact l
      exact (ua.not_ge (lb.trans (double_slope l))).elim
    apply reduce (M:=1) eq.1 he d (by simpa using ra.le) (by simpa using rb.le) (by decide)
    simpa using eq.2
  simpa using card_le_card_of_injOn f hmap hin

theorem Path.steps {x j e w r} (p : Path v w x j e r) : j ≤ e := by
  induction p <;> omega

theorem low_depth {a : Node v} {k : ℕ} (h : slope a.j a.e < (1:ℝ)/2^k) :
    k < a.j := by
  by_contra! le
  rw [slope,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have g : (3:ℝ)^a.j ≤ 2^a.j * 2^a.j := by
    rw [←mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact h.not_ge (g.trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) a.path.steps)
    (pow_le_pow_right₀ (by norm_num) le) (by positivity) (by positivity)))

theorem limit {a : Node v} {m : ℕ} (h : a.r ≤ ((3^m : ℕ):ℝ)) :
    a.e ≤ 2*(m+a.j) := by
  have hs := a.path.interval.2.1.trans h
  rw [slope,div_le_iff₀ (by positivity)] at hs
  push_cast at hs
  rw [←pow_add] at hs
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
  rw [pow_mul]
  exact hs.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem leaf_count (h : ∀ a ∈ A, a.j ≤ 690000 ∧ a.r ≤ ((3^11991 : ℕ):ℝ)) :
    A.card ≤ 2^61 * 3^11991 := by
  have t := total (A:=A) (D:=690000) (2^21) (M:=3^11991) (by positivity)
    (fun a ha => ⟨(h a ha).1, by
      have l := limit (h a ha).2
      have d := (h a ha).1
      clear * - d l
      omega,(h a ha).2⟩)
  have bound (z : ℕ) : (690000+1)*2^21*((690000+1)*z) ≤ 2^61*z := by
    rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  exact t.trans (bound _)

#print axioms low_count
#print axioms low_depth
#print axioms leaf_count
end R119
end
