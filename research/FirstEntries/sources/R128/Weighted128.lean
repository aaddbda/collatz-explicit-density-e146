module
public import Leaves119
@[expose] public section
namespace R128
open Finset R119
noncomputable section

/-- Equal odd depth fixes the clock at a low stop, but not the endpoint. -/
theorem low_layer {v j : ℕ} {c : ℝ} {A : Finset (Node v)}
    (h : ∀ a ∈ A, Low a c) : (A.filter (fun a => a.j = j)).card ≤ j+1 := by
  let f := fun a : Node v => a.x % (j+1)
  have hm : Set.MapsTo f (↑(A.filter (fun a => a.j = j))) (↑(range (j+1))) :=
    fun a _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  have hi : Set.InjOn f (↑(A.filter (fun a => a.j = j))) := by
    intro a ha b hb eq
    obtain ⟨ma,ja⟩ := mem_filter.mp ha
    obtain ⟨mb,jb⟩ := mem_filter.mp hb
    obtain ⟨ra,la,ua⟩ := h a ma
    obtain ⟨rb,lb,ub⟩ := h b mb
    have hj := ja.trans jb.symm
    rw [hj] at la ua
    have he : a.e=b.e := by
      rcases lt_trichotomy a.e b.e with l|l|l
      · exact (ub.not_ge (la.trans (double_slope l))).elim
      · exact l
      exact (ua.not_ge (lb.trans (double_slope l))).elim
    apply R119.reduce (M:=1) hj he ja.le (by simpa using ra.le) (by simpa using rb.le) (by decide)
    simpa [f] using eq
  simpa using card_le_card_of_injOn f hm hi

def tail (q b : ℝ) (j : ℕ) := b * (j+b) * q^j

theorem tail_step {q b : ℝ} (hb : b*(1-q)=1) (j : ℕ) :
    tail q b j - tail q b (j+1) = (j+1:ℝ)*q^j := by
  unfold tail
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  linear_combination ((j:ℝ)+b+1)*q^j*hb

/-- A finite, distribution-free estimate for linearly growing fibres. -/
theorem weighted_layers {α : Type*} (A : Finset α) (d : α → ℕ)
    {q b : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ b) (he : b*(1-q)=1)
    {J D : ℕ} (hd : ∀ a ∈ A, J ≤ d a ∧ d a ≤ D)
    (hc : ∀ j, (A.filter (fun a => d a = j)).card ≤ j+1) :
    ∑ a ∈ A, q^(d a) ≤ tail q b J := by
  have hm : ∀ a ∈ A, d a - J ∈ range (D+1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hd a ha).2))
  rw [← sum_fiberwise_of_maps_to (g:=fun a => d a - J) hm]
  let T := fun i => tail q b (J+i)
  refine le_trans (b:=∑ i ∈ range (D+1), (T i - T (i+1))) (sum_le_sum ?_) ?_
  · intro i _
    have hf : A.filter (fun a => d a - J = i) = A.filter (fun a => d a = J+i) := by
      ext a
      simp only [mem_filter]
      by_cases ha : a ∈ A
      · have := (hd a ha).1
        simp only [ha, true_and]
        omega
      simp [ha]
    unfold T
    rw [hf, ← Nat.add_assoc, tail_step he]
    calc
      _ = ∑ _a ∈ A.filter (fun a => d a = J+i), q^(J+i) := by
        apply sum_congr rfl
        intro a ha
        rw [(mem_filter.mp ha).2]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc (J+i)) (pow_nonneg hq _)
  · rw [sum_range_sub']
    unfold T
    rw [Nat.add_zero]
    apply sub_le_self
    unfold tail
    positivity

theorem weighted_low {v D J : ℕ} {c q b : ℝ} {A : Finset (Node v)}
    (hq : 0 ≤ q) (hb : 0 ≤ b) (he : b*(1-q)=1)
    (h : ∀ a ∈ A, J ≤ a.j ∧ a.j ≤ D ∧ Low a c) :
    ∑ a ∈ A, q^a.j ≤ tail q b J :=
  weighted_layers A Node.j hq hb he (D:=D)
    (fun a ha => ⟨(h a ha).1,(h a ha).2.1⟩)
    (fun _ => low_layer (c:=c) (fun a ha => (h a ha).2.2))

#print axioms low_layer
#print axioms weighted_layers
#print axioms weighted_low
end
end R128
end
