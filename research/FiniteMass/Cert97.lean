import Base97
open CollatzPosDens R93 R95 R96 Finset
noncomputable section
namespace R97
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
lemma r1 : (2667940692121134408:ℝ)/2^67 ≤ (part (pre 4 1)).toReal :=
  row 4 1 1536 2667940692121134408 (Or.inr ⟨0,List.prefix_refl _⟩) (by decide +kernel) (by decide +kernel)
lemma r2 : (1294944617309705573:ℝ)/2^66 ≤ (part (pre 2 2)).toReal :=
  row 2 2 512 1294944617309705573 (Or.inl ⟨0,List.prefix_refl _⟩) (by decide +kernel) (by decide +kernel)
lemma r3 : (3245389616331338338:ℝ)/2^68 ≤ (part (pre 2 4)).toReal :=
  row 2 4 2560 3245389616331338338 (Or.inl ⟨1,List.prefix_refl _⟩) (by decide +kernel) (by decide +kernel)
lemma r4 : (3978225932699372359:ℝ)/2^69 ≤ (part (pre 4 3)).toReal :=
  row 4 3 4127 3978225932699372359 (Or.inr ⟨1,List.prefix_refl _⟩) (by decide +kernel) (by decide +kernel)
theorem cert4 : 48027/100000 ≤ baseMass := by
  have h := total {pre 4 1, pre 2 2, pre 2 4, pre 4 3}
  rw [sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_singleton] at h
  linarith only [h,r1,r2,r3,r4]
#print axioms cert4
lemma r5 : (4195277429184810090:ℝ)/2^70 ≤ (part (pre 2 6)).toReal :=
  row 2 6 4158 4195277429184810090 (Or.inl ⟨2,List.prefix_refl _⟩) (by decide +kernel) (by decide +kernel)
lemma r6 : (4431854831726647515:ℝ)/2^71 ≤ (part (pre 4 5)).toReal :=
  row 4 5 4217 4431854831726647515 (Or.inr ⟨2,List.prefix_refl _⟩) (by decide +kernel) (by decide +kernel)
lemma r7 : (4496654976327594699:ℝ)/2^72 ≤ (part (pre 2 8)).toReal :=
  row 2 8 4248 4496654976327594699 (Or.inl ⟨3,List.prefix_refl _⟩) (by decide +kernel) (by decide +kernel)
theorem cert7 : 53771/100000 ≤ baseMass := by
  have h := total {pre 4 1, pre 2 2, pre 2 4, pre 4 3, pre 2 6, pre 4 5, pre 2 8}
  rw [sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_singleton] at h
  linarith only [h,r1,r2,r3,r4,r5,r6,r7]
#print axioms cert7
