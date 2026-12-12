import ChainDensity

namespace CollatzPosDens.TwoStep.Cascade
set_option exponentiation.threshold 450
-- Unification at fixed large moduli in the numerical corollaries.

theorem Chain.concat {t x y j k e f : ℕ} (p : Chain t x j e) (q : Chain x y k f) :
    Chain t y (j+k) (e+f) := by
  induction q with
  | pair a => exact p.snoc a
  | snoc h a ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc e]
    exact ih.snoc a

/-- Insert pairs before a section. This preserves endpoint precision, while
changing the depth and therefore the target progression. -/
theorem prependPairs {m j b : ℕ} (h : ∀ t, 0 < t → ¬ 3 ∣ t → Covers t j m b)
    (l t : ℕ) (ht : 0 < t) (hu : ¬ 3 ∣ t) :
    Covers t (j+l) m (b+l*sectionBound 3) := by
  induction l generalizing t with
  | zero => simpa using h t ht hu
  | succ l ih =>
    obtain ⟨x,a,hx,ha,p⟩ := start ht hu 3 (by decide) 1
    have hx3 : ¬ 3 ∣ x := by
      have he := hx.of_dvd (by decide : 3 ∣ 3^(3*3+1))
      exact fun bad => (by decide : ¬ 3 ∣ 1)
        (Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)))
    intro r
    obtain ⟨y,f,hy,hf,q⟩ := ih x p.odd.pos hx3 r
    rw [Nat.succ_mul]
    refine ⟨y,a+f,hy,by omega,?_⟩
    rw [show j+(l+1) = 1+(j+l) by omega]
    exact p.concat q

def budget433 :=
  sectionBound 107 + cost 160 54 + cost 186 30 + cost 200 16 + cost 207 10 +
    cost 211 6 + cost 213 4 + cost 214 4 + cost 215 3

theorem cover433 (t : ℕ) (ht : 0 < t) (hu : ¬ 3 ∣ t) : Covers t 9 433 budget433 := by
  have a := start ht hu 107 (by decide)
  have b := advance a 160 54 (by decide) (by decide) (by decide)
  have c := advance b 186 30 (by decide) (by decide) (by decide)
  have d := advance c 200 16 (by decide) (by decide) (by decide)
  have e := advance d 207 10 (by decide) (by decide) (by decide)
  have f := advance e 211 6 (by decide) (by decide) (by decide)
  have g := advance f 213 4 (by decide) (by decide) (by decide)
  have h := advance g 214 4 (by decide) (by decide) (by decide)
  exact advance h 215 3 (by decide) (by decide) (by decide)

theorem cover380 {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) : Covers t 2 380 (2^350) :=
  relax (advance (start ht hu 108 (by decide)) 161 58 (by decide) (by decide) (by decide))
    (by unfold sectionBound cost; decide)

theorem deep {t l : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) (hl : l ≤ 2 ^ 329) :
    Covers t (9+l) 433 (2^350) := by
  apply relax (prependPairs cover433 l t ht hu)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right (sectionBound 3) hl) _).trans
    (by unfold budget433 cost sectionBound; decide)

theorem q433 : 433 ≤ conductor := by
  rw [conductor_value]
  norm_num

theorem dense433 {t l : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) (hl : l ≤ 2 ^ 329) :
    liftResult 433 (2*(9+l)) t (2^119) :=
  density (m:=433) (j:=9+l) ht (by decide) q433 (deep ht hu hl)

theorem dense380 {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) :
    liftResult 380 4 t (2^119) :=
  density (m:=380) (j:=2) ht (by decide) (le_trans (by decide) q433) (cover380 ht hu)

end CollatzPosDens.TwoStep.Cascade
