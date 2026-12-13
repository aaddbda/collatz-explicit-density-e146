import Chain95
open CollatzPosDens R93
noncomputable section
namespace R95
def nums (w : Word) := w.map PNat.val
def accept (w : Word) := beta ((nums w).take (grid 24)) ≤ 1 ∧ clocks (nums w)
lemma betaEq (w : Word) : beta (nums w) = off w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change beta (a.val :: nums w) = _
    rw [beta,ih,off_cons,div_eq_mul_inv,mul_comm]

lemma redEq (n : ℕ) (w : Word) : residue n (nums w) = R94.red n w := by
  induction w with
  | nil => exact (map_zero (dyadicRed n)).symm
  | cons a w ih =>
    have e : ((↑(ZMod.unitOfCoprime (2^a.val)
        ((show Nat.Coprime 2 3 by decide).pow a.val n))⁻¹) : G n) = 2⁻¹ ^ a.val := by
      let u := ZMod.unitOfCoprime (2^a.val) ((show Nat.Coprime 2 3 by decide).pow a.val n)
      apply u.mul_right_inj.mp
      rw [Units.mul_inv]
      simp only [u,ZMod.coe_unitOfCoprime,Nat.cast_pow,Nat.cast_ofNat,two_pow_mul_inv_two_pow]
    have j : R94.red n [a] = 2⁻¹ ^ a.val := by
      have q : (⟨off [a],off_mem_dyadicRationals _⟩ : dyadicRationals) =
          ⟨((1:ℤ):ℚ)/2^a.val,intCast_div_two_pow_mem _ _⟩ := by
        apply Subtype.ext
        simp [off_cons]
      rw [R94.red,q,dyadicRed_div_two_pow]
      simp
    change residue n (a.val :: nums w) = R94.red n ([a] ++ w)
    rw [residue,e,ih]
    unfold R94.red at *
    rw [dyadicRed_off_append,j,dyadicRed_weight,Word.valSum_singleton,List.length_singleton,pow_one]
    ring

abbrev E : ℕ := 2000000000000000
lemma gridMono {i j : ℕ} (h : i ≤ j) : grid j ≤ grid i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [grid]; omega

lemma bounds {i : ℕ} (hi : i ≤ 24) : 10^25 ≤ grid i ∧ grid i ≤ grid 0 :=
  ⟨le_trans (by decide : 10^25 ≤ grid 24) (gridMono hi), gridMono (Nat.zero_le _)⟩

lemma deviation {w : Word} {l r : ℕ} (h : clock (nums w) l r) (lr : l ≤ r)
    (hr : r ≤ grid 0) :
    |(Word.valSum (w.take r) : ℤ) - Word.valSum (w.take l) - 2*((r:ℤ)-l)| ≤ E := by
  let a := Word.valSum ((w.drop l).take (r-l))
  have z : ((a:ℤ) - 2*↑(r-l:ℕ))^2 ≤ 400*(↑(r-l:ℕ):ℤ) := by
    simpa [clock,nums,a,Word.valSum,List.map_take,List.map_drop] using h
  have b : (↑(r-l:ℕ):ℤ) ≤ 3518810501581751276887196938 := by
    unfold grid at hr
    omega
  have eq : Word.valSum (w.take r) = Word.valSum (w.take l) + a := by
    have e : w.take r = w.take l ++ (w.drop l).take (r-l) := by
      rw [← List.take_add,Nat.add_sub_cancel' lr]
    rw [e,Word.valSum_append]
  rw [eq]
  push_cast
  rw [Nat.cast_sub lr] at z b
  rw [abs_le]
  constructor <;> nlinarith

lemma totalClock {w : Word} (h : accept w) {i : ℕ} (hi : i ≤ 24) :
    |(Word.valSum (w.take (grid i)):ℤ) - 2*grid i| ≤ (25-(i:ℤ))*E := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have a := deviation (w := w) h.2.1 (Nat.zero_le _) (bounds le_rfl).2
    simpa using a
  | of_succ i hi ih =>
    have a := deviation (w := w) (h.2.2 ⟨i,hi⟩) (gridMono (Nat.le_succ i)) (bounds (by omega)).2
    rw [abs_le] at a ih ⊢
    dsimp only at a
    push_cast at a ih ⊢
    constructor <;> linarith

lemma crude (w : Word) : (off w:ℝ) ≤ 3^w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [off_cons,List.length_cons,pow_succ]
    push_cast
    have h : (2:ℝ)^a.val ≥ 2^1 := pow_le_pow_right₀ (by norm_num) a.property
    have u : (1:ℝ) ≤ 3^w.length := one_le_pow₀ (by norm_num)
    rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    nlinarith

set_option exponentiation.threshold 1100 in
lemma tiny (j k : ℕ) (e : 8*j + 5000 ≤ 5*k) :
    (3:ℝ)^j/2^k ≤ 2⁻¹^1000 := by
  rw [inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_pow_le_pow_left₀ (show 5 ≠ 0 by decide) (by positivity)
  rw [mul_pow,pow_right_comm,← pow_mul (2:ℝ) k,mul_comm k]
  calc
    _ ≤ ((2:ℝ)^8)^j * (2^1000)^5 := by
      have h : (3:ℝ)^5 ≤ 2^8 := by norm_num
      gcongr
    _ ≤ _ := by rw [← pow_mul,← pow_mul,← pow_add]; gcongr; norm_num

set_option exponentiation.threshold 1100 in
lemma offset {w : Word} (h : accept w) {i : ℕ} (hi : i ≤ 24) :
    (off (w.take (grid i)):ℝ) ≤ 1 + (24-(i:ℝ))*(2:ℝ)⁻¹^1000 := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have a := h.1
    rw [show (nums w).take (grid 24) = nums (w.take (grid 24)) from List.map_take.symm,betaEq] at a
    norm_num
    exact_mod_cast a
  | of_succ i hi ih =>
    let a : Word := w.take (grid (i+1))
    let b : Word := (w.drop (grid (i+1))).take (grid i-grid (i+1))
    have eq : w.take (grid i) = a ++ b := by
      unfold a b
      rw [← List.take_add,Nat.add_sub_cancel' (gridMono (Nat.le_succ _))]
    have low := (abs_le.mp (totalClock h (show i+1 ≤ 24 from hi))).1
    have v := (bounds (show i ≤ 24 by omega)).1
    have s : grid (i+1) = 9*grid i/10 := rfl
    have step : 8*(a.length+b.length)+5000 ≤ 5*a.valSum := by
      have z := List.length_take_le (grid i) w
      rw [eq,List.length_append] at z
      change 8*(a.length+b.length)+5000 ≤ 5*Word.valSum (w.take (grid (i+1)))
      unfold E at low
      omega
    have inc : (a.weight:ℝ)*(off b:ℝ) ≤ 2⁻¹^1000 := by
      apply le_trans _ (tiny _ _ step)
      unfold Word.weight
      push_cast
      rw [pow_add,div_mul_eq_mul_div]
      gcongr
      exact crude b
    rw [eq,off_append]
    push_cast at ih ⊢
    change (off a:ℝ) ≤ _ at ih
    linarith

set_option exponentiation.threshold 1100 in
lemma qualified {w : Word} (h : accept w) (hl : w.length = grid 0) :
    (off w:ℝ) ≤ R94.R := by
  have q := offset h (Nat.zero_le 24)
  rw [List.take_of_length_le hl.le] at q
  exact q.trans (by unfold R94.R; norm_num)

lemma toGeom (n : ℕ) (p : Event) :
    P n p = geomMass {w : Word | w.length = n ∧ p w} := by
  classical
  rw [P,tsum_subtype (W n) (fun w => if p w then w.massWeight else 0),geomMass_eq_tsum_indicator]
  apply tsum_congr
  intro w
  by_cases l : w.length = n <;> by_cases a : p w <;> simp [Set.indicator,W,l,a]

lemma top (n : ℕ) (hn : n = grid 0) (x : G n) :
    dens n accept x ≤ R94.Q n x + D n x := by
  have hh : 2^55 ≤ n := hn.symm ▸ (by decide : 2^55 ≤ grid 0)
  rw [law hh]
  unfold dens D
  unfold dens cell
  rw [← mul_add, ← ENNReal.toReal_add (fin _ _) (fin _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _,fin _ _⟩)
  unfold P
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro w
  split
  · rename_i a
    by_cases c : keep n w.val
    · rw [ite_eq_left ⟨c,a.2⟩]; exact le_self_add
    · have q : (off (w.val.take (R94.t n)):ℝ) ≤ R94.R :=
        (show (off (w.val.take (R94.t n)):ℝ) ≤ (off w.val:ℝ) by exact_mod_cast off_take_le _ _).trans
          (qualified a.1 (Eq.trans w.property hn))
      have b : bad n w.val := le_of_not_ge (fun z => c ⟨q,z⟩)
      rw [ite_eq_right (fun z => c z.1),ite_eq_left ⟨b,a.2⟩]; exact le_add_self
  · exact bot_le
#print axioms top
