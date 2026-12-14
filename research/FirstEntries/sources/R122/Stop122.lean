module
public import Guard122
import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace R122
open R119
open Real Finset CollatzLocal.Narrow NewTree
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {v : ℕ} {a b : Node v} {W : ℕ → ℕ}
def floorS : ℝ := 1/2^3840
def M : ℕ := 3^11991
def X : ℕ := 2^19067
def Live (a : Node v) := a.r ≤ (2:ℝ)^3840*R119.slope a.j a.e
def On (a : Node v) := a.j ≤ 690000 ∧ a.r ≤ M ∧ (Live a ∨ Low a floorS)
def Pay (A : Finset (Node v)) : ℝ :=
  A.card/(X:ℝ) + 20000*((A.filter Cross).card/(2:ℝ)^17106 +
    (A.filter (fun a => Low a floorS)).card/(2:ℝ)^43)

theorem xp : 0<X := Nat.two_pow_pos _
theorem mp : 4 ≤ (M:ℝ) := by
  have u : 4 ≤ M := (by decide : 4≤3^2).trans
    (Nat.pow_le_pow_right (by decide : 0<3) (by decide : 2≤11991))
  exact_mod_cast u

theorem pay_add {A B : Finset (Node v)} (h : Disjoint A B) :
    Pay (A ∪ B) = Pay A + Pay B := by
  have f (P : Node v → Prop) [DecidablePred P] :
      ((A ∪ B).filter P).card = (A.filter P).card + (B.filter P).card := by
    rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]
  rw [Pay,Pay,Pay,f,f,card_union_of_disjoint h]
  push_cast
  ring

theorem cross_cap (hw : ∀ i, 1 ≤ W i ∧ W i < 2^27) (hc : Cross a) :
    cap W a.x a.r ≤ 1/(2:ℝ)^17106 := by
  have hu : (raw W a.x : ℝ) ≤ 2^27 := by exact_mod_cast (hw (a.x/3)).2.le
  apply (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans
  have hr := zero_lt_one.trans_le a.path.interval.1
  have ht : (3:ℝ)^11991 ≤ 4*a.r := by exact_mod_cast hc.2.2.1
  have g := log_le_log (by positivity) ht
  rw [log_pow,log_mul (by norm_num) hr.ne',show (4:ℝ)=2^2 by norm_num,log_pow] at g
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow,log_exp,one_div,log_inv,log_pow]
  push_cast at g ⊢
  linarith only [g,log_two_lt_d9,log_three_gt_d9]

theorem low_cap (h : Low a floorS) : (219/220:ℝ)^a.j ≤ 1/2^43 := by
  have g : 6550 ≤ a.j := by
    by_contra! le
    have l := h.2.2
    unfold floorS R119.slope at l
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at l
    have u : (3/2:ℝ)^6550 ≤ 2^3840 := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      exact_mod_cast (by decide +kernel : (3:ℕ)^6550 ≤ 2^3840*2^6550)
    have t := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) le.le).trans u
    rw [div_pow,div_le_iff₀ (by positivity),mul_comm] at t
    exact l.not_ge (t.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) a.path.steps) (by positivity)))
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤219/220) (by norm_num) g).trans ?_
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by decide +kernel : (219:ℕ)^6550*2^43 ≤ 1*220^6550)

theorem pay_stop {m : ℝ} (hm : 0<m) (h : a.j=690000 ∨
    (Cross a ∧ m ≤ 1/2^17106) ∨ (Low a floorS ∧ m ≤ 1/2^43)) :
    budget X (690000-a.j) m ≤ Pay {a} := by
  refine (budget_stop xp hm).trans ?_
  rw [Pay,card_singleton,Nat.cast_one]
  have hi : (((690000-a.j:ℕ):ℝ)) ≤ 690000 := by exact_mod_cast Nat.sub_le 690000 a.j
  have u : 0.0285 * ((690000-a.j:ℕ):ℝ) * m ≤ 20000*m :=
    mul_le_mul_of_nonneg_right (by linarith) hm.le
  rcases h with h|⟨c,k⟩|⟨c,k⟩
  · rw [h,Nat.sub_self,Nat.cast_zero,mul_zero,zero_mul,zero_add]
    exact le_add_of_nonneg_right (by positivity)
  · rw [filter_singleton,ite_eq_left c,card_singleton,Nat.cast_one]
    rw [add_comm (_*m)]
    exact add_le_add le_rfl (u.trans
      (mul_le_mul_of_nonneg_left (k.trans (le_add_of_nonneg_right (by positivity))) (by norm_num)))
  · rw [filter_singleton (fun a => Low a floorS),ite_eq_left c,card_singleton,Nat.cast_one]
    rw [add_comm (_*m)]
    exact add_le_add le_rfl (u.trans
      (mul_le_mul_of_nonneg_left (k.trans (le_add_of_nonneg_left (by positivity))) (by norm_num)))

end
end R122
end
