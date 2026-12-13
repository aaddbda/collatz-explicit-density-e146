import Trunc96
open CollatzPosDens R93 R95 Finset
open scoped ENNReal Classical
noncomputable section
namespace R96
variable {n d : ℕ}

lemma goodPair (w : Word) (p : pair w) : R95.allowed (R94.red 2 w) := by
  have eq (a b : Word) (l : a.length = 2) : R94.red 2 (a++b) = R94.red 2 a := by
    unfold R94.red
    rw [dyadicRed_off_append,dyadicRed_weight,l,three_pow_self_residueGroup,zero_mul,zero_mul,add_zero]
  have single (a : ℕ+) : R94.red 2 [a] = 2⁻¹ ^ a.val := by
    have q : (⟨off [a],off_mem_dyadicRationals _⟩ : dyadicRationals) =
        ⟨((1:ℤ):ℚ)/2^a.val,intCast_div_two_pow_mem _ _⟩ := by
      apply Subtype.ext
      simp [off_cons]
    rw [R94.red,q,dyadicRed_div_two_pow]
    simp
  have two (a b : ℕ+) : R94.red 2 [a,b] =
      (2:G 2)⁻¹^a.val + (3*2⁻¹^a.val)*2⁻¹^b.val := by
    change R94.red 2 ([a]++[b]) = _
    unfold R94.red at *
    rw [dyadicRed_off_append,dyadicRed_weight,Word.valSum_singleton,List.length_singleton,pow_one,single,single]
  have mul (i : ℕ) : (3:G 2)* (2⁻¹^2)^i = 3 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ ((2:G 2)⁻¹^2) i,← mul_assoc,ih]; decide +kernel
  rcases p with ⟨i,b,rfl⟩ | ⟨i,b,rfl⟩
  · rw [eq _ b rfl,two,show (left i).val = 2+2*i from rfl,pow_add,pow_mul]
    rw [show (3:G 2)*2⁻¹^(2:ℕ+).val * (2⁻¹^2*(2⁻¹^2)^i) =
      3*(2⁻¹^2)^i*2⁻¹^(2:ℕ+).val*2⁻¹^2 by ring,mul]
    unfold R95.allowed
    decide +kernel
  · rw [eq _ b rfl,two,show (right i).val = 1+2*i from rfl,pow_add,pow_mul]
    rw [show (3:G 2)*2⁻¹^(4:ℕ+).val * (2⁻¹^1*(2⁻¹^2)^i) =
      3*(2⁻¹^2)^i*2⁻¹^(4:ℕ+).val*2⁻¹^1 by ring,mul]
    unfold R95.allowed
    decide +kernel

def F (d : ℕ) (x : G d) := R95.dens (d+2) selectW (embed x)
lemma meanF (d : ℕ) : avg (F d) = 9*(P (d+2) selectW).toReal := by
  rw [← average]
  unfold F
  rw [push]
  congr 2
  funext y
  split
  · rfl
  · rename_i no
    unfold R95.dens cell
    rw [toGeom]
    have z : {w : Word | w.length=d+2 ∧ selectW w ∧ R94.red (d+2) w=y} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨l,s,rfl⟩
      apply no
      apply (pushLow le_rfl (show 2 ≤ d+2 by omega) _).mp
      unfold R94.red
      rw [residueReduction_dyadicRed]
      exact goodPair _ s.2.1
    simp [z]

def cut : Event := fun a => a.valSum ∈ Ico 680 1001 ∧ (off a:ℝ) ≤ 1
set_option exponentiation.threshold 1200 in
theorem cap410 (n : ℕ) (hn : n = 410) (x : G n) : R95.dens n cut x ≤ 322 := by
  let a : ℤ := 680
  let L : ℕ := 321
  have hx := three_pow_mul_geomMass_degreeOffsetPacking_le n a L
    (show (0:ℝ) ≤ 1 by norm_num) x
  have h : (3:ℝ≥0∞)^n * cell n cut x ≤ ENNReal.ofReal
      ((L:ℝ)*1 + 3^n * ∑ A ∈ Ico a (a+L) with (n:ℤ) ≤ A, (2:ℝ)^(-A)) := by
    apply le_trans _ hx
    apply mul_le_mul_right
    rw [cell,toGeom]
    apply geomMass_mono
    rintro w ⟨hl,⟨p,q⟩,e⟩
    refine ⟨hl,e,mem_Ico.mpr ?_,q⟩
    rw [mem_Ico] at p
    unfold a L
    omega
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by apply add_nonneg (by positivity); exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))] at r
  apply r.trans
  rw [mul_sum]
  have b (j : ℤ) (hj : j ∈ Ico a (a+L)) : (3:ℝ)^n * 2^(-j) ≤ 1/321 := by
    have lo := (mem_Ico.mp hj).1
    unfold a at lo
    have z : 0 ≤ j := by omega
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,hn]
    apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity : (0:ℝ) < 2^680)
      (pow_le_pow_right₀ (by norm_num) (show 680 ≤ k by omega)))
    norm_num
  have s := sum_le_card_nsmul (Ico a (a+L) |>.filter (fun A => (n:ℤ) ≤ A))
    (fun j => (3:ℝ)^n * 2^(-j)) (1/321) (fun j hj => b j (mem_filter.mp hj).1)
  rw [nsmul_eq_mul] at s
  have card := card_filter_le (Ico a (a+L)) (fun A => (n:ℤ) ≤ A)
  rw [Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast] at card
  exact (add_le_add le_rfl (s.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by norm_num)))).trans (by norm_num [L])

variable {k : ℕ}
lemma fiberCap (hk : k+2 = 410) (h : k+2 ≤ n) (x : G n) :
    fiberAvg h (R95.dens n selectW) x ≤ 322 := by
  apply le_trans _ (cap410 (k+2) hk (residueReduction h x))
  rw [fiber]
  unfold R95.dens cell
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (fin _ _)
  rw [← front h (fun a => cut a ∧ R94.red (k+2) a = residueReduction h x)]
  unfold P
  refine ENNReal.tsum_le_tsum fun w => ?_
  split
  · rename_i a
    have o : (off (w.val.take 410):ℝ) ≤ 1 := by
      have j := a.1.1.1
      rw [show (nums w.val).take (grid 24) = nums (w.val.take (grid 24)) from List.map_take.symm,betaEq] at j
      have l := off_take_le (w.val.take (grid 24)) 410
      rw [List.take_take,min_eq_left (show 410 ≤ grid 24 by decide)] at l
      exact_mod_cast l.trans j
    have c : cut (w.val.take (k+2)) := by rw [hk]; exact ⟨a.1.2.2,o⟩
    rw [ite_eq_left ⟨c,(redTake h w).symm.trans a.2⟩]
  · exact bot_le

abbrev I (j : ℕ) := Fin (3^j)
def idx (y : G (k+2)) : I k := ⟨y.val/9,by
  have e := y.val_lt
  have t := pow_add (3:ℕ) k 2
  omega⟩

lemma read (h : ℕ) (e : (k+2) ≤ h+k+2) (x : G (h+k)) :
    idx (residueReduction e (embed x)) = (splitD h k x).1 := by
  apply Fin.ext
  unfold idx
  simp only [val_residueReduction,eval]
  let j := (splitD h k x).1
  let b := (splitD h k x).2
  have r : 1+9*x.val = 1+9*j.val + 3^(k+2)*b.val := by
    have a := splitVal h k x
    change x.val = j.val + 3^k*b.val at a
    rw [a, pow_add]
    ring
  have l : 1+9*j.val < 3^(k+2) := by
    have a := j.isLt
    have u : (3:ℕ)^(k+2) = 3^k*9 := by rw [pow_add]; norm_num
    omega
  rw [r,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  change (1+9*j.val)/9=j.val
  omega

def marg (h k : ℕ) (i : I k) := avg (fun y => F (h+k) ((splitD h k).symm (i,y)))
lemma meanSub (h : ℕ) : avg (marg h k) = 9*(P (h+k+2) selectW).toReal := by
  rw [← meanF,prod (splitD h k)]
  rfl
lemma posSub (h : ℕ) (i : I k) : 0 ≤ marg h k i := by unfold marg F R95.dens avg; positivity

theorem boundSub (h : ℕ) (hk : k+2 = 410) (i : I k) : marg h k i ≤ 322 := by
  let e : (k+2) ≤ h+k+2 := by omega
  let f := R95.dens (h+k+2) selectW
  let g := fun y : G (k+2) => if idx y = i then (1:ℝ) else 0
  have r := projection e (d := h+k) le_rfl (by omega) f g
  have point (p : G (h+k+2) → ℝ) :
      avg (fun x : G (h+k) => R95.lift (e.trans le_rfl) g x * R95.lift le_rfl p x) =
      avg (fun y => p (embed ((splitD h k).symm (i,y)))) / Fintype.card (I k) := by
    rw [prod (splitD h k)]
    simp only [R95.lift,g,read,Equiv.apply_symm_apply,residueReduction_self,ite_mul,one_mul,zero_mul]
    unfold avg
    simp only [← ite_sum_zero,← sum_div]
    simp
  rw [point,point] at r
  have a := (div_left_inj' (by positivity : (Fintype.card (I k):ℝ) ≠ 0)).mp r
  unfold marg F
  rw [← show avg (fun y => fiberAvg e f (embed ((splitD h k).symm (i,y)))) = _ from a]
  exact (mono (fun y => fiberCap hk e (embed ((splitD h k).symm (i,y))))).trans (constAvg _).le
#print axioms boundSub
#print axioms meanSub
