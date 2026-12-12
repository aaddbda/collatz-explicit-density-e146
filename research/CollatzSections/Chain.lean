import Cascade
import OneSection

namespace CollatzPosDens.TwoStep.Cascade

/-- Each link is a pair of inverse edges. The third index counts links
and the last index records the exact exponent sum. -/
inductive Chain : ℕ → ℕ → ℕ → ℕ → Prop
  | pair {t y B : ℕ} (p : Path t y B) : Chain t y 1 (p.a+p.b)
  | snoc {t x y j e B : ℕ} (h : Chain t x j e) (p : Path x y B) :
      Chain t y (j+1) (e+(p.a+p.b))

variable {t x y j e B : ℕ}

theorem Chain.depth (h : Chain t y j e) : 1 ≤ j := by
  cases h <;> omega

private theorem pair_odd (p : Path t y B) : Odd y := by
  have h := p.second
  obtain ⟨i,hi⟩ : ∃ i, p.b = i+1 := ⟨p.b-1,by have := p.second_pos; omega⟩
  rw [hi,pow_succ',mul_assoc] at h
  rw [Nat.odd_iff]; omega

theorem Chain.odd (h : Chain t y j e) : Odd y := by
  cases h with
  | pair p => exact pair_odd p
  | snoc _ p => exact pair_odd p

theorem Chain.ordinary (h : Chain t y j e) : collatz^[e+2*j] y = t := by
  induction h with
  | pair p => exact p.ordinary
  | @snoc x y j e B h p ih =>
    rw [show e+(p.a+p.b)+2*(j+1) = (e+2*j)+(p.a+p.b+2) by omega,
      Function.iterate_add_apply,p.ordinary,ih]

theorem Chain.accel (h : Chain t y j e) (ht : 0 < t) :
    collatzAccel^[2*j] y = t / 2 ^ padicValNat 2 t := by
  induction h with
  | pair p => exact p.accel ht
  | @snoc x y j e B h p ih =>
    have hodd := h.odd
    have hx : padicValNat 2 x = 0 := padicValNat.eq_zero_of_not_dvd (by
      rw [Nat.odd_iff] at hodd; omega)
    rw [Nat.mul_succ,Function.iterate_add_apply,Function.iterate_succ_apply,
      Function.iterate_one,p.accel hodd.pos,hx,pow_zero,Nat.div_one,ih]

private theorem pair_size (p : Path t y B) (ht : 0 < t) :
    2^seedShift*t < y ∧ y < 2^(p.a+p.b)*t ∧ 2^(p.a+p.b)*t ≤ 16*y := by
  have hx : 0 < p.x := by
    have h := p.second
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,mul_zero] at h
    omega
  have hy := (pair_odd p).pos
  have e1 : 2^(p.a+p.b)*t = 2^p.b*(3*p.x+1) := by rw [p.first,pow_add]; ring
  have h1 := Nat.mul_le_mul_left (2^p.b) (show 3*p.x+1 ≤ 4*p.x by omega)
  have h2 := Nat.mul_le_mul_left (2^p.b) (show p.x ≤ 3*p.x+1 by omega)
  rw [mul_left_comm,← p.second] at h1
  rw [← p.second] at h2
  exact ⟨(p.size ht).1,by omega,by omega⟩

theorem Chain.size (h : Chain t y j e) (ht : 0 < t) :
    2^(seedShift*j)*t < y ∧ y < 2^e*t ∧ 2^e*t ≤ 16^j*y := by
  induction h with
  | pair p => simpa using pair_size p ht
  | @snoc x y j e B h p ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    obtain ⟨h4,h5,h6⟩ := pair_size p h.odd.pos
    refine ⟨?_,?_,?_⟩
    · rw [Nat.mul_succ,pow_add,mul_comm _ (2^seedShift),mul_assoc]
      exact (Nat.mul_le_mul_left _ h1.le).trans_lt h4
    · rw [pow_add,mul_comm _ (2^(p.a+p.b)),mul_assoc]
      exact h5.trans_le (Nat.mul_le_mul_left _ h2.le)
    · rw [pow_add,mul_comm _ (2^(p.a+p.b)),mul_assoc,pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ h3).trans (by
        rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h6)

theorem Chain.lift (h : Chain t y j e) (m i : ℕ) :
    Chain (t+3^(m+2*j)*i) (endpoint m y e i) j e := by
  induction h generalizing m with
  | pair p => exact .pair (p.lift m i)
  | @snoc x y j e B h p ih =>
    have H := (ih (m+2)).snoc (p.lift m (2^e*i))
    rw [show m+2+2*j = m+2*(j+1) by omega] at H
    unfold endpoint at *
    rw [pow_add 2 e, mul_comm (2^e),mul_assoc (2^(p.a+p.b))]
    exact H

def Covers (t j m B : ℕ) : Prop :=
  ∀ r : ℕ, ∃ y e : ℕ, y ≡ r [MOD 3^m] ∧ e ≤ B ∧ Chain t y j e

theorem start (ht : 0 < t) (hu : ¬ 3 ∣ t) (k : ℕ) (hk : 3 ≤ k) :
    Covers t 1 (3*k+1) (sectionBound k) := by
  obtain ⟨_,f,_,hf,-⟩ := uniform_sections hk ht hu
  intro r
  obtain ⟨hr,p,-⟩ := hf r
  exact ⟨f r,_,(ZMod.natCast_eq_natCast_iff _ _ _).mp hr,
    p.budget.trans (Nat.sub_le _ _),.pair p⟩

theorem advance {m : ℕ} (h : Covers t j m B) (k n : ℕ)
    (hk : 3 ≤ k) (hn : n + 1 ≤ k) (hm : 2 * k + 2 ≤ m) :
    Covers t (j+1) (2*k+n) (B+cost k n) := by
  intro r
  obtain ⟨R,hR⟩ := extend k n r hk hn
  obtain ⟨x,e,hx,he,hc⟩ := h R
  obtain ⟨y,hy,⟨p⟩⟩ := hR x (hx.of_dvd (pow_dvd_pow 3 hm))
  exact ⟨y,_,hy,Nat.add_le_add he p.budget,hc.snoc p⟩

theorem relax {m B' : ℕ} (h : Covers t j m B) (hb : B ≤ B') : Covers t j m B' := by
  intro r
  obtain ⟨y,e,hy,he,hc⟩ := h r
  exact ⟨y,e,hy,he.trans hb,hc⟩

end CollatzPosDens.TwoStep.Cascade
