import Cap95
open CollatzPosDens Finset R93
open scoped ENNReal Classical
noncomputable section
namespace R95
variable {d : ℕ}

def cyl (x : G d) (a : Word) :=
  (3:ℝ)^(d+2) * (P (d+2) (fun w => accept w ∧ R94.red (d+2) w = embed x ∧ a <+: w)).toReal

lemma family (x : G d) (a : Word) (b : ℕ → Word) (N : ℕ)
    (pre : ∀ i, a <+: b i) (len : ∀ i j, (b i).length = (b j).length)
    (inj : Function.Injective b) : ∑ i ∈ range N, cyl x (b i) ≤ cyl x a := by
  unfold cyl
  rw [← mul_sum,← ENNReal.toReal_sum (fun _ _ => fin _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (fin _ _)
  unfold P
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases e : ∃ i, b i <+: w.val
  · obtain ⟨i,hi⟩ := e
    have hi' := (pre i).trans hi
    by_cases h : i ∈ range N
    · rw [sum_eq_single_of_mem i h]
      · simp [hi,hi']
      intro j _ ne
      have q : ¬ b j <+: w.val := by
        intro r
        apply ne
        apply inj
        exact (List.prefix_iff_eq_take.mp r).trans
          (by rw [len j i]; exact (List.prefix_iff_eq_take.mp hi).symm)
      simp [q]
    · rw [sum_eq_zero]
      · exact bot_le
      intro j hj
      have q : ¬ b j <+: w.val := by
        intro r
        have eq := inj (show b j = b i from (List.prefix_iff_eq_take.mp r).trans
          (by rw [len j i]; exact (List.prefix_iff_eq_take.mp hi).symm))
        exact h (eq ▸ hj)
      simp [q]
  · push Not at e
    simp [e]

lemma terminal (x : G d) (a : Word) (l : a.length = d+2) :
    (2:ℝ)⁻¹^a.valSum * atom d (nums a) x ≤ cyl x a := by
  unfold atom cyl
  split
  · rename_i h
    obtain ⟨b,c,p,e⟩ := h
    rw [redEq] at p e
    have m : R94.red (d+2) a = embed x := by
      apply ZMod.val_injective
      rw [eval,e,ZMod.val_natCast,Nat.mod_eq_of_lt]
      · omega
      · have t := (R94.red (d+2) a).val_lt
        have q := pow_add (3:ℕ) d 2
        omega
    rw [mul_comm,toGeom]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have sub : ({a} : Set Word) ⊆ {w : Word | w.length = d+2 ∧
        accept w ∧ R94.red (d+2) w = embed x ∧ a <+: w} := by
      rintro w (rfl : w = a)
      exact ⟨l,⟨b,c⟩,m,List.prefix_rfl⟩
    have z := geomMass_mono sub
    rw [geomMass_singleton] at z
    have r := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((geomMass_mono (fun w hw => hw.1)).trans (geomMass_setOf_length_eq (d+2)).le)) z
    simpa only [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat] using r
  · rw [mul_zero]; positivity

lemma expand (x : G d) (r : ℝ) (N : ℕ) (f : ℕ → G d → ℝ) :
    draw r N f x = ∑ i ∈ range N, r^i*(1-r)*f i x := by
  induction N generalizing f with
  | zero => simp [draw]
  | succ N ih =>
    rw [draw,ih,sum_range_succ',mul_sum]
    simp only [pow_zero,one_mul,pow_succ']
    rw [add_comm]
    simp only [mul_assoc]

def letter (i : ℕ) : ℕ+ := ⟨i+1, by omega⟩

lemma child (x : G d) (a : Word) (N : ℕ) (k : ℕ → ℕ+)
    (inj : Function.Injective k) :
    ∑ i ∈ range N, cyl x (a ++ [k i]) ≤ cyl x a := by
  apply family x a (fun i => a ++ [k i]) N (fun _ => List.prefix_append _ _) (by simp)
  intro i j h
  exact inj (by simpa using h)

lemma trunc (x : G d) (N m : ℕ) (a : Word) (l : a.length + m = d+2) :
    (2:ℝ)⁻¹^a.valSum * tail d N m (nums a) x ≤ cyl x a := by
  induction m generalizing a with
  | zero => rw [tail]; exact terminal x a l
  | succ m ih =>
    rw [tail,expand,mul_sum]
    apply le_trans _ (child x a N letter (by intro i j h; simpa [letter] using congrArg PNat.val h))
    refine sum_le_sum fun i _ => ?_
    apply le_trans _ (ih (a ++ [letter i]) (by simp; omega))
    rw [Word.valSum_append,Word.valSum_singleton,pow_add]
    have e : nums (a ++ [letter i]) = nums a ++ [i+1] := by unfold nums; rw [List.map_append]; rfl
    rw [e, show (letter i).val = i+1 by rfl,pow_succ]
    norm_num
    exact le_of_eq (by ring)

def left (i : ℕ) : ℕ+ := ⟨2+2*i,by omega⟩
def right (i : ℕ) : ℕ+ := ⟨1+2*i,by omega⟩

lemma dominate (d N k : ℕ) (l : k+5 = d+2) (x : G d) :
    fieldX d N k x ≤ dens (d+2) accept (embed x) := by
  have sep : cyl x [2] + cyl x [4] ≤ dens (d+2) accept (embed x) := by
    unfold cyl dens cell
    rw [← mul_add,← ENNReal.toReal_add (fin _ _) (fin _ _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply ENNReal.toReal_mono (fin _ _)
    unfold P
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun w => ?_
    have ne : [2] <+: w.val → ¬ [4] <+: w.val := by
      intro h g
      have u := (List.prefix_iff_eq_take.mp h).trans (List.prefix_iff_eq_take.mp g).symm
      exact (by decide : ([2] : Word) ≠ [4]) u
    split_ifs <;> simp_all
  unfold fieldX
  apply le_trans _ sep
  apply add_le_add
  · rw [expand,mul_sum]
    apply le_trans _ (child x [2] (N+3) left (by
      intro i j h
      have := congrArg PNat.val h
      simp [left] at this
      omega))
    refine sum_le_sum fun i _ => ?_
    apply le_trans _ (trunc x (N+3) (k+3) [2,left i] (by simp; omega))
    have e : nums [2,left i] = [2,2+2*i] := rfl
    rw [e,show Word.valSum [2,left i] = 2+(2+2*i) by rfl,pow_add,pow_add,pow_mul]
    norm_num
    exact le_of_eq (by ring)
  · rw [expand,mul_sum]
    apply le_trans _ (child x [4] (N+3) right (by
      intro i j h
      have := congrArg PNat.val h
      simp [right] at this
      omega))
    refine sum_le_sum fun i _ => ?_
    apply le_trans _ (trunc x (N+3) (k+3) [4,right i] (by simp; omega))
    have e : nums [4,right i] = [4,1+2*i] := rfl
    rw [e,show Word.valSum [4,right i] = 4+(1+2*i) by rfl,pow_add,pow_add,pow_mul]
    norm_num
    exact le_of_eq (by ring)
#print axioms dominate

theorem unconditional (d N k : ℕ) (hd : d+2 = grid 0) (hk : k+5 = d+2) :
    avg (fun x => fieldX d N k x ^ 2) < 84000^2 := by
  have h : 2^55 ≤ d+2 := hd.symm ▸ (by decide : 2^55 ≤ grid 0)
  exact moment95 d N k h hd.le
    (fun x => (dominate d N k hk x).trans (top _ hd _))
    (fun x => (dominate d N k hk x).trans (cap _ hd _))

theorem result (h k : ℕ) (he : h+k+2 = grid 0) :
    avg (fun x => actual h k x ^ 2) < 84000^2 :=
  unconditional _ _ _ he (by have : 5 ≤ grid 0 := by decide
                             omega)
#print axioms unconditional
#print axioms result
