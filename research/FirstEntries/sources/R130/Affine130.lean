module
public import Leaves119
@[expose] public section
namespace R130
open R119 Finset
set_option maxHeartbeats 1400000
variable {v x j e : ℕ} {w : List ℕ} {r : ℝ}

/-- The affine error per odd update costs at most half the current relative height. -/
theorem half_error (p : Path v w x j e r) :
    R119.slope j e * v ≤ (x:ℝ) + j*r/2 := by
  unfold R119.slope
  induction p with
  | root => simp
  | main p ih =>
    rw [pow_add,mul_div_right_comm]
    push_cast
    linarith
  | @one w x j e r z p h a m ih =>
    have ha : 3*(z:ℝ)+1=2*x := by exact_mod_cast a
    have hb : 2*r/3 ≤ max 1 (2*r/3) := le_max_right _ _
    have hc : 1 ≤ max 1 (2*r/3) := le_max_left _ _
    rw [pow_succ,pow_succ,← div_mul_div_comm]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg j)]
  | @two w x j e r z p h a m ih =>
    have ha : 3*(z:ℝ)+1=2*x := by exact_mod_cast a
    rw [pow_add,pow_succ (3:ℝ) j,← div_mul_div_comm]
    push_cast
    linarith [p.interval.1]

variable {M D : ℕ} {a b : Node v} {A : Finset (Node v)}
theorem half_width (hj : a.j=b.j) (he : a.e=b.e)
    (hd : b.j ≤ D) (hr : b.r ≤ M) (hm : 0<M) :
    a.x < b.x + (D/2+1)*M := by
  have l := a.path.interval.2.2.1
  rw [hj,he] at l
  have h := l.trans (half_error b.path)
  have g := mul_le_mul (Nat.cast_le.mpr hd : (b.j:ℝ) ≤ D) hr
    (zero_le_one.trans b.path.interval.1) (Nat.cast_nonneg _)
  have hD : (D:ℝ) < 2*((↑(D/2:ℕ):ℝ)+1) := by exact_mod_cast (show D<2*(D/2+1) by omega)
  have pos : (0:ℝ)<M := by exact_mod_cast hm
  exact_mod_cast (show (a.x:ℝ)<b.x+((↑(D/2:ℕ):ℝ)+1)*M by
    linarith only [h,g,mul_lt_mul_of_pos_right hD pos])

theorem half_reduce (hj : a.j=b.j) (he : a.e=b.e)
    (hd : a.j ≤ D) (ha : a.r ≤ M) (hb : b.r ≤ M) (hm : 0<M)
    (eq : a.x % ((D/2+1)*M) = b.x % ((D/2+1)*M)) : a=b := by
  have u := half_width hj he (hj ▸ hd) hb hm
  have l := half_width hj.symm he.symm hd ha hm
  refine Node.unique (Nat.ModEq.eq_of_abs_lt eq ?_) he
  rw [abs_lt]
  omega

theorem half_residue_count {j e : ℕ} (hm : 0<M) (hd : j ≤ D)
    (h : ∀ a ∈ A, a.j=j ∧ a.e=e ∧ a.r ≤ M) :
    A.card ≤ (D/2+1) * (A.image (fun a => a.x%M)).card := by
  let f := fun a : Node v => ((a.x/M)%(D/2+1),a.x%M)
  have hmap : Set.MapsTo f (A : Set _) (↑(range (D/2+1) ×ˢ A.image (fun a => a.x%M))) := by
    intro a ha
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),mem_image_of_mem _ ha⟩
  have hin : Set.InjOn f (A : Set _) := by
    intro a ha b hb eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨aj,ae,ar⟩ := h a ha
    obtain ⟨bj,be,br⟩ := h b hb
    refine half_reduce (aj.trans bj.symm) (ae.trans be.symm) (aj.le.trans hd) ar br hm ?_
    have hm' : a.x/M ≡ b.x/M [MOD D/2+1] := eq.1
    have g := (hm'.mul_left' (c:=M)).add_left (a.x%M)
    rw [Nat.mod_add_div,eq.2,Nat.mod_add_div,mul_comm M (D/2+1)] at g
    exact g
  simpa only [card_product,card_range] using card_le_card_of_injOn f hmap hin

#print axioms half_error
#print axioms half_residue_count
end R130
end
