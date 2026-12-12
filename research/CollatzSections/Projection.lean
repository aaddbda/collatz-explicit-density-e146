import Phase
import CollatzPosDens.Recipe.PhConductor
namespace CollatzPosDens.TwoStep
open Finset
noncomputable section

def cylinder (m : ℕ) := univ.filter (fun y : ResidueGroup m => y.val ≡ 6275 [MOD 3^8])

theorem mass_section {q m : ℕ} [NeZero (3 ^ q)] (h : m ≤ q) (hm : 8 ≤ m)
    (f : ResidueGroup m → ℕ) (hf : ∀ r, (f r : ResidueGroup m) = r)
    (F : ResidueGroup q → ℝ) (c : ℝ)
    (hs : (3 : ℝ) ^ (q - 8) * c < ∑ y : ResidueGroup q with y.val ≡ 6275 [MOD 3 ^ 8], F y) :
    ((cylinder m).image f).card = 3^(m-8) ∧
    (3:ℝ)^(m-8)*c < ∑ y ∈ (cylinder m).image f,
      (∑ u with residueReduction h u = (y : ResidueGroup m), F u) / (3:ℝ)^(q-m) := by
  constructor
  · have hinj : Function.Injective f := fun a b he => (hf a).symm.trans
      ((congrArg (fun y : ℕ => (y : ResidueGroup m)) he).trans (hf b))
    rw [card_image_of_injective _ hinj]
    unfold cylinder
    rw [filter_congr fun y _ => val_modEq_iff_residueReduction_eq hm y]
    exact card_filter_residueReduction_eq _ _
  · rw [section_projection h f hf, lt_div_iff₀ (by positivity)]
    have he (u : ResidueGroup q) :
        residueReduction h u ∈ cylinder m ↔ u.val ≡ 6275 [MOD 3^8] := by
      rw [cylinder,mem_filter, val_modEq_iff_residueReduction_eq hm,
        residueReduction_residueReduction,val_modEq_iff_residueReduction_eq (hm.trans h)]
      simp
    rw [filter_congr fun u _ => he u, mul_right_comm,← pow_add,
      show m-8+(q-m) = q-8 by omega]
    exact hs

theorem level327_le : 327 ≤ conductor :=
  le_trans (by decide) three_hundred_fifty_two_le_conductor

end

end CollatzPosDens.TwoStep
