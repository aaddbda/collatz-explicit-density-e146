import CollatzPosDens.Transfer.S02DstarEq
open CollatzPosDens
namespace R72Review

theorem gate : Dbad .o ≤ Dsc .o ∧ Dstar .o < 2^150 := by
  refine ⟨(Dbad_lt_Dsc .o).le, ?_⟩
  rw [Dstar_eq_Dsc, Dsc_o]
  norm_num

#print axioms gate
#print axioms CollatzPosDens.Dbad_lt_Dsc
end R72Review
