module
public import Select130
@[expose] public section
namespace R130
open R119
open CollatzLocal.Narrow

theorem price {x t B : ℕ} (hx : x ≤ 3^11991 * (2^1578 * B))
    (hr : 3^9591 * t ≤ 2^436682 * x) :
    t ≤ 2^442064 * B := by
  have h : (3:ℕ)^2400 ≤ 2^3804 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^9591)
  calc
    _ ≤ 2^436682 * (3^11991 * (2^1578 * B)) := hr.trans (Nat.mul_le_mul_left _ hx)
    _ = 3^9591 * (2^436682 * (3^2400 * (2^1578 * B))) := by
      rw [show (11991:ℕ) = 9591+2400 by decide, pow_add, mul_assoc, mul_left_comm]
    _ ≤ 3^9591 * (2^436682 * (2^3804 * (2^1578 * B))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
    _ = _ := by
      rw [← mul_assoc (2^3804), ← pow_add, ← mul_assoc (2^436682), ← pow_add]

theorem receiver {F : Finset ℕ} {x B : ℕ} (hx : 0 < x)
    (hm : x ≤ 3^11991 * (2^1578 * B)) (hr : Routed F 2400 9591 436682 x) :
    ∃ t, 0 < t ∧ t % 3^2400 ∈ F ∧
      CollatzPosDens.Level.FixedTime.tmap^[436682] t = x ∧
      FourRoute.Trace x t 9591 436682 ∧ t ≤ 2^442064 * B := by
  obtain ⟨t,ht,hf,he,hp,hc⟩ := hr.receiver hx
  exact ⟨t,ht,hf,he,hp,price hm hc⟩

end R130
end
