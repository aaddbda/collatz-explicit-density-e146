import Final95
open CollatzPosDens Finset R93 R95
open scoped ENNReal Classical
noncomputable section
namespace R96
variable {d : ℕ}
def pair (w : Word) := (∃ i, [2,left i] <+: w) ∨ (∃ i, [4,right i] <+: w)
def selectW (w : Word) := accept w ∧ pair w ∧
    Word.valSum (w.take 410) ∈ Ico 680 1001
def pay (x : G d) (p : Event) :=
  (3:ℝ)^(d+2) * (P (d+2) (fun w => selectW w ∧ R94.red (d+2) w = embed x ∧ p w)).toReal

lemma limit (w : Word) (l : w.length = grid 0) (h : selectW w) :
    w.valSum < 3*grid 0+3 := by
  have a := totalClock h.1 (Nat.zero_le 24)
  rw [List.take_of_length_le l.le,abs_le] at a
  have b : 3518810501581751276887196938 = grid 0 := rfl
  unfold E at a
  omega

lemma cover (x : G d) (p : Event) (q : ℕ → Event) (N : ℕ)
    (hc : ∀ w : Word, w.length = d+2 → selectW w → p w → ∃ i < N, q i w) :
    pay x p ≤ ∑ i ∈ range N, pay x (q i) := by
  unfold pay
  rw [← mul_sum,← ENNReal.toReal_sum (fun _ _ => fin _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => fin _ _))
  unfold P
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun w => ?_
  split
  · rename_i h
    obtain ⟨i,hi,u⟩ := hc _ w.property h.1 h.2.2
    apply le_trans _ (single_le_sum (fun _ _ => bot_le) (mem_range.mpr hi))
    rw [ite_eq_left ⟨h.1,h.2.1,u⟩]
  · exact bot_le

def cylL (x : G d) (a : Word) := pay x (fun w => a <+: w)

lemma leaf (x : G d) (a : Word) (l : a.length = d+2) :
    cylL x a ≤ (2:ℝ)⁻¹^a.valSum * atom d (nums a) x := by
  unfold cylL pay atom
  rw [toGeom]
  split
  · have s : {w : Word | w.length = d+2 ∧ selectW w ∧ R94.red (d+2) w = embed x ∧ a <+: w} ⊆ {a} :=
      fun _ h => (h.2.2.2.eq_of_length (l.trans h.1.symm)).symm
    have u := ENNReal.toReal_mono (show geomMass {a} ≠ ⊤ by rw [geomMass_singleton]; finiteness)
      (geomMass_mono s)
    rw [geomMass_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at u
    rw [mul_comm _ ((3:ℝ)^(d+2))]
    exact mul_le_mul_of_nonneg_left u (by positivity)
  · rename_i neg
    have e : {w : Word | w.length = d+2 ∧ selectW w ∧ R94.red (d+2) w = embed x ∧ a <+: w} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨hw,s,r,p⟩
      obtain rfl := p.eq_of_length (l.trans hw.symm)
      apply neg
      refine ⟨s.1.1,s.1.2,?_⟩
      rw [redEq,r,eval,show (1+9*x.val)/9 = x.val by omega,ZMod.natCast_zmod_val]
      exact ⟨by omega,rfl⟩
    rw [e,geomMass_empty]; simp

abbrev size := 3*grid 0+3
lemma below (hd : d+2 = grid 0) (x : G d) (m : ℕ) (a : Word) (l : a.length + m = d+2) :
    cylL x a ≤ (2:ℝ)⁻¹^a.valSum * tail d size m (nums a) x := by
  induction m generalizing a with
  | zero => rw [tail]; exact leaf x a l
  | succ m ih =>
    have u : cylL x a ≤ ∑ i ∈ range size, cylL x (a ++ [letter i]) := by
      apply cover x (fun w => a <+: w) (fun i w => a ++ [letter i] <+: w)
      rintro w hw s ⟨b,rfl⟩
      cases b with
      | nil => simp at hw; omega
      | cons j b =>
        have z := limit _ (hw.trans hd) s
        rw [Word.valSum_append,Word.valSum_cons] at z
        refine ⟨j.val-1,by unfold size; omega,?_⟩
        have hj := j.property
        rw [show letter (j.val-1) = j by apply Subtype.ext; exact Nat.sub_add_cancel j.property]
        exact ⟨b,by simp⟩
    apply u.trans
    rw [tail,expand,mul_sum]
    refine sum_le_sum fun i _ => (ih (a ++ [letter i]) (by simp; omega)).trans ?_
    rw [Word.valSum_append,Word.valSum_singleton,pow_add,
      show nums (a ++ [letter i]) = nums a ++ [i+1] by unfold nums; rw [List.map_append]; rfl,
      show (letter i).val = i+1 by rfl,pow_succ]
    norm_num
    exact le_of_eq (by ring)

lemma retain (hd : d+2 = grid 0) (x : G d) (k : ℕ) (hk : k+5 = d+2) :
    R95.dens (d+2) selectW (embed x) ≤ fieldX d (3*grid 0) k x := by
  let A : Event := fun w => ∃ i, [2,left i] <+: w
  let B : Event := fun w => ∃ i, [4,right i] <+: w
  have sep : R95.dens (d+2) selectW (embed x) ≤ pay x A + pay x B := by
    unfold R95.dens cell pay
    rw [← mul_add,← ENNReal.toReal_add (fin _ _) (fin _ _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _,fin _ _⟩)
    unfold P
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    split
    · rename_i h
      rcases (show A w.val ∨ B w.val from h.1.2.1) with a | b
      · rw [ite_eq_left ⟨h.1,h.2,a⟩]; exact le_self_add
      · exact le_trans (by rw [ite_eq_left ⟨h.1,h.2,b⟩]) (le_add_self : _ ≤ _ + _)
    · exact bot_le
  apply sep.trans
  unfold fieldX
  apply add_le_add
  · rw [expand,mul_sum]
    have z : pay x A ≤ ∑ i ∈ range size, cylL x [2,left i] := by
      apply cover x A (fun i w => [2,left i] <+: w)
      rintro w hw s ⟨i,p⟩
      have h := (Word.valSum_le_of_isPrefix p).trans_lt (limit w (hw.trans hd) s)
      rw [show Word.valSum [2,left i] = 2+(2+2*i) by rfl] at h
      exact ⟨i,by unfold size; omega,p⟩
    apply z.trans
    refine sum_le_sum fun i _ => (below hd x (k+3) [2,left i] (by simp; omega)).trans ?_
    rw [show nums [2,left i] = [2,2+2*i] by rfl,show Word.valSum [2,left i] = 2+(2+2*i) by rfl,
      pow_add,pow_add,pow_mul]
    unfold size
    norm_num
    exact le_of_eq (by ring)
  · rw [expand,mul_sum]
    have z : pay x B ≤ ∑ i ∈ range size, cylL x [4,right i] := by
      apply cover x B (fun i w => [4,right i] <+: w)
      rintro w hw s ⟨i,p⟩
      have h := (Word.valSum_le_of_isPrefix p).trans_lt (limit w (hw.trans hd) s)
      rw [show Word.valSum [4,right i] = 4+(1+2*i) by rfl] at h
      exact ⟨i,by unfold size; omega,p⟩
    apply z.trans
    refine sum_le_sum fun i _ => (below hd x (k+3) [4,right i] (by simp; omega)).trans ?_
    rw [show nums [4,right i] = [4,1+2*i] by rfl,show Word.valSum [4,right i] = 4+(1+2*i) by rfl,
      pow_add,pow_add,pow_mul]
    unfold size
    norm_num
    exact le_of_eq (by ring)
#print axioms retain
