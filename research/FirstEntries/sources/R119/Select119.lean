module
public import Guard119
@[expose] public section
namespace R119
open FourRoute R118.Safe CollatzLocal.Narrow Finset
open scoped Classical
set_option maxHeartbeats 1300000
variable {v B : ℕ}

/-- The remaining tree target. Counts paths, not distinct residue classes. -/
def Population (v : ℕ) : Prop :=
  ∃ (j e : ℕ) (A : Finset (Node v)), j ≤ 690000 ∧ 2^17057 ≤ A.card ∧
    ∀ a ∈ A, a.j=j ∧ a.e=e ∧ Cross a

private theorem divide {n l : ℕ} (h : 2^17057 ≤ n) (u : n ≤ (690000+1)*l) :
    2^17037 ≤ l := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 20)
  rw [← pow_add]
  exact h.trans (u.trans (Nat.mul_le_mul_right _ (by decide)))

private theorem unit {x : ℕ} (h : x%3=2) : ¬3 ∣ x%3^11991 := by
  have d : (3:ℕ) ∣ 3^11991 := dvd_pow_self _ (by decide)
  intro g
  have k := Nat.dvd_of_mod_eq_zero ((Nat.mod_mod_of_dvd x d).symm.trans
    (Nat.mod_eq_zero_of_dvd g))
  omega

theorem select (bp : 0<B) (hv : 6*(2^16024*B)<v) (hu : v ≤ 2^16031*B)
    (pop : Population v) :
    ∃ (F A : Finset ℕ) (j e : ℕ), (∀ y ∈ F, Offers y) ∧ j ≤ 690000 ∧
      2^17035 ≤ A.card ∧ ∀ x ∈ A,
      Trace v x j e ∧ Guard B x j ∧ 2^9591*B < x ∧ x ≤ 3^11991*(2^16031*B) ∧
      Routed F 2400 9591 446195 x := by
  obtain ⟨j,e,A,d,n,g⟩ := pop
  let S := A.image fun a => a.x%3^11991
  have card : 2^17037 ≤ S.card := divide n (residue_count (e:=e) (M:=3^11991)
    (by positivity) d (fun a ha => ⟨(g a ha).1,(g a ha).2.1,(g a ha).2.2.2.1⟩))
  obtain ⟨F,hF,sel⟩ := R118.Ninth.threshold
  have hs : ∀ x ∈ S, x < 3^11991 ∧ ¬3 ∣ x := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ⟨Nat.mod_lt _ (by positivity),unit a.path.trace.2⟩
  let T := S.filter fun x => Routed F 2400 9591 446195 x
  have ht : 2^17035 ≤ T.card := sel S card hs
  have pick : ∀ y ∈ T, ∃ x : ℕ, x%3^11991=y ∧ Trace v x j e ∧ Guard B x j ∧
      2^9591*B < x ∧ x ≤ 3^11991*(2^16031*B) ∧ Routed F 2400 9591 446195 x := by
    intro y hy
    obtain ⟨h,hr⟩ := mem_filter.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨aj,ae,c⟩ := g a ha
    obtain ⟨safe,lo,up⟩ := crossing bp hv hu c
    refine ⟨a.x,rfl,?_,?_,lo,up,hr.congr ?_⟩
    · rw [←aj,←ae]; exact a.path.trace.1
    · rw [←aj]; exact safe
    exact Nat.mod_mod _ _
  choose! f hf using pick
  refine ⟨F,T.image f,j,e,hF,d,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact ht
    intro a ha b hb eq
    exact (hf a ha).1.symm.trans ((congrArg (· % 3^11991) eq).trans (hf b hb).1)
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact (hf a ha).2

#print axioms select
end R119
end
