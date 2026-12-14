module
public import Tree130
public import Offers127
@[expose] public section
namespace R130
open FourRoute R118.Safe CollatzLocal.Narrow Finset
open scoped Classical
set_option maxHeartbeats 1300000
variable {v B : ℕ}

open R119
private theorem price5 {a b D d e m l : ℕ} (hd : 0 < d) (he : 0 < e) (heq : 65536 = d*e)
    (h : a ^ 65536 * 2 ^ D ≤ b ^ 65536)
    (ht : b ^ d ≤ 5 ^ d * 2 ^ m)
    (hl : m * e ≤ l * 65536 + D) :
    a ≤ 5 * 2 ^ l := by
  rw [heq] at h hl
  apply (Nat.pow_le_pow_iff_left (Nat.mul_pos hd he).ne').mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  calc
    _ ≤ b ^ (d*e) := h
    _ = (b ^ d) ^ e := by rw [← pow_mul]
    _ ≤ (5 ^ d * 2 ^ m) ^ e := Nat.pow_le_pow_left ht _
    _ = 5 ^ (d*e) * 2 ^ (m * e) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 5 ^ (d*e) * 2 ^ (l * (d*e) + D) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl)
    _ = _ := by rw [mul_pow (5 : ℕ), ← pow_mul (2 : ℕ), mul_assoc, pow_add]

theorem single_digit {A F : Finset ℕ} {q R C : ℕ} (hq : 0 < q)
    (hm : ∀ x ∈ A, x < 3 ^ (q + R) ∧ x%3 = 2) :
    A.card ≤ #{x ∈ A | Routed F q R C x} + bad F q R C 2 := by
  let D := {u ∈ range (3 ^ (q + R - 1)) | ¬ Routed F q R C (2 + 3 * u)}
  let B := D.image (fun u => 2 + 3 * u)
  have count : B.card ≤ bad F q R C 2 := card_image_le
  let G := {x ∈ A | Routed F q R C x}
  have hsub : A ⊆ G ∪ B := by
    intro x hx
    by_cases hr : Routed F q R C x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hr⟩)
    obtain ⟨hb,hu⟩ := hm x hx
    have hp : 3 ^ (q + R) = 3 * 3 ^ (q + R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ q + R), pow_succ']
    rw [hp] at hb
    have he : x = 2 + 3*(x/3) := by omega
    refine mem_union_right _ (mem_image.mpr ⟨x / 3, mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,he.symm⟩)
    rw [← he]
    exact hr
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl count))

theorem threshold :
    ∃ F : Finset ℕ, (∀ y ∈ F, EarlyOffers y) ∧
    ∀ A : Finset ℕ, 6*2^17050 ≤ A.card →
      (∀ x ∈ A, x < 3^11991 ∧ x%3 = 2) →
      2^17050 ≤ #{x ∈ A | Routed F 2400 9591 436682 x} := by
  obtain ⟨F,h,f⟩ := R127.receivers127
  refine ⟨F,f,?_⟩
  intro A ha hu
  have hb : bad F 2400 9591 436682 2 ≤ 5*2^17050 :=
    price5 (d:=16) (e:=4096) (m:=304023) (by decide) (by decide) (by decide) (h 2 (.inr rfl)) (by decide +kernel) (by decide)
  have hc := single_digit (F:=F) (q:=2400) (R:=9591) (C:=436682) (by decide) hu
  omega

private theorem divAux {l n t : ℕ} (h : 2^21*t ≤ n) (u : n ≤ (690000/2+1)*l) :
    6*t ≤ l := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 690000/2+1)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right t (by decide : (690000/2+1)*6 ≤ 2^21)).trans (h.trans u)

private theorem divide {n l : ℕ} (h : 2^17071 ≤ n) (u : n ≤ (690000/2+1)*l) :
    6*2^17050 ≤ l := divAux (by rw [← pow_add]; exact h) u

private theorem unit {x : ℕ} (h : x%3=2) : (x%3^11991)%3 = 2 :=
  (Nat.mod_mod_of_dvd x (dvd_pow_self 3 (by decide : 11991 ≠ 0))).trans h

theorem select (bp : 0<B) (hv : 6*(2^1571*B)<v) (hu : v ≤ 2^1578*B)
    (pop : R130.Rich v) :
    ∃ (F A : Finset ℕ) (j e : ℕ), (∀ y ∈ F, EarlyOffers y) ∧ j ≤ 690000 ∧
      2^17050 ≤ A.card ∧ ∀ x ∈ A,
      Trace v x j e ∧ Guard B x j ∧ 2^9591*B < x ∧ x ≤ 3^11991*(2^1578*B) ∧
      Routed F 2400 9591 436682 x := by
  obtain ⟨j,e,A,d,n,g⟩ := pop
  let S := A.image fun a => a.x%3^11991
  have card : 6*2^17050 ≤ S.card := divide n (half_residue_count (e:=e) (M:=3^11991)
    (by positivity) d (fun a ha => ⟨(g a ha).1,(g a ha).2.1,(g a ha).2.2.2.1⟩))
  obtain ⟨F,hF,sel⟩ := R130.threshold
  have hs : ∀ x ∈ S, x < 3^11991 ∧ x%3 = 2 := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ⟨Nat.mod_lt _ (by positivity),unit a.path.trace.2⟩
  let T := S.filter fun x => Routed F 2400 9591 436682 x
  have ht : 2^17050 ≤ T.card := sel S card hs
  have pick : ∀ y ∈ T, ∃ x : ℕ, x%3^11991=y ∧ Trace v x j e ∧ Guard B x j ∧
      2^9591*B < x ∧ x ≤ 3^11991*(2^1578*B) ∧ Routed F 2400 9591 436682 x := by
    intro y hy
    obtain ⟨h,hr⟩ := mem_filter.mp hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨aj,ae,c⟩ := g a ha
    obtain ⟨safe,lo,up⟩ := R130.crossing bp hv hu c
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

#print axioms R130.select
end R130
end
