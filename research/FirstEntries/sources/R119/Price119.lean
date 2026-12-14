module
public import Result116
@[expose] public section
namespace R119
open CollatzLocal.Narrow

theorem price {x t B : ℕ} (hx : x ≤ 3^11991 * (2^16031 * B))
    (hr : 3^9591 * t ≤ 2^446195 * x) :
    t ≤ 2^466030 * B := by
  have h : (3:ℕ)^2400 ≤ 2^3804 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^9591)
  calc
    _ ≤ 2^446195 * (3^11991 * (2^16031 * B)) := hr.trans (Nat.mul_le_mul_left _ hx)
    _ = 3^9591 * (2^446195 * (3^2400 * (2^16031 * B))) := by
      rw [show (11991:ℕ) = 9591+2400 by decide, pow_add, mul_assoc, mul_left_comm]
    _ ≤ 3^9591 * (2^446195 * (2^3804 * (2^16031 * B))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
    _ = _ := by
      rw [← mul_assoc (2^3804), ← pow_add, ← mul_assoc (2^446195), ← pow_add]

theorem receiver {F : Finset ℕ} {x B : ℕ} (hx : 0 < x)
    (hm : x ≤ 3^11991 * (2^16031 * B)) (hr : Routed F 2400 9591 446195 x) :
    ∃ t, 0 < t ∧ t % 3^2400 ∈ F ∧
      CollatzPosDens.Level.FixedTime.tmap^[446195] t = x ∧
      FourRoute.Trace x t 9591 446195 ∧ t ≤ 2^466030 * B := by
  obtain ⟨t,ht,hf,he,hp,hc⟩ := hr.receiver hx
  exact ⟨t,ht,hf,he,hp,price hm hc⟩

theorem joint_budget : 16 * (690000+1 : ℕ)^2 < 2^43 ∧
    17135 - 43 - 29 - 20 ≥ (17037 : ℕ) ∧
    466030 + 399922 = (865952 : ℕ) ∧ 466030 + 266 - 17035 = (449261 : ℕ) := by
  decide

#print axioms receiver
#print axioms joint_budget
end R119
end
