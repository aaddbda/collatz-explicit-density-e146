module
public import Level.Count.Tree.TreeNewCertificate
/- Adapted from Banthia, collatz-density-local 11411b5, Apache-2.0.
   TreeNewProof.checked_table specialized to expose the concrete weights. -/
@[expose] public section
namespace R119.Weights
open CollatzLocal CollatzLocal.Batch CollatzLocal.Narrow
open Pack NewPack NewTree
set_option maxHeartbeats 1200000

def Lanes (n x l h : ℕ) := ∃ f, x = vec n f ∧ ∀ i < n, l ≤ f i ∧ f i ≤ h

variable {n x l h : ℕ}
theorem next (a : Lanes n x l h) (b e : ℕ) (hb : h < base) :
    Lanes n (boost (repeatOnes n) e x b) l (h * (1 <<< (1 <<< b))) := by
  obtain ⟨f,rfl,g⟩ := a
  unfold boost
  dsimp only
  generalize (base - 1) * _ = m
  have u : m &&& vec n f < base^n :=
    (Nat.and_le_right ..).trans_lt (vec_lt (fun i hi => (g i hi).2.trans_lt hb))
  let z := digit (m &&& vec n f)
  have hz (i) (hi : i<n) : z i ≤ f i := by
    unfold z
    rw [digit_mask,digit_vec (show Fits n f from fun j hj => (g j hj).2.trans_lt hb) hi]
    exact Nat.and_le_right
  rw [←vec_digit u, mul_comm (vec n (digit _)), vec_mul,vec_sum]
  refine ⟨_,rfl,fun i hi => ⟨(g i hi).1.trans (Nat.le_add_right _ _),?_⟩⟩
  have hh := (g i hi).2
  refine (Nat.add_le_add hh (Nat.mul_le_mul_left _ ((hz i hi).trans hh))).trans ?_
  have pos : 1 ≤ (1:ℕ) <<< (1 <<< b) := by rw [Nat.shiftLeft_eq,one_mul]; exact Nat.two_pow_pos _
  rw [add_comm, ←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, mul_comm]

theorem decoded (n z : ℕ) : Lanes n (decode n z) 524288 134217727 := by
  unfold decode
  dsimp only
  generalize unpack _ _ _ + _ + _ + _ = e
  have start : Lanes n ((e &&& (8191*repeatOnes n)) + 8192*repeatOnes n) 8192 16383 := by
    have u : e &&& (8191*repeatOnes n) < base^n :=
      (Nat.and_le_right ..).trans_lt (by rw [copies]; exact vec_lt (const_fits (by decide)))
    rw [←vec_digit u,copies 8192,vec_sum]
    refine ⟨_,rfl,fun i hi => ⟨Nat.le_add_left _ _,?_⟩⟩
    rw [digit_mask,copies,digit_vec (const_fits (by decide : 8191 < base)) hi]
    exact Nat.add_le_add_right Nat.and_le_right _
  have a := next start 0 e (by decide)
  have b := next a 1 e (by decide)
  obtain ⟨f,hf,hg⟩ := next b 2 e (by decide)
  rw [hf,Nat.shiftLeft_eq,mul_comm,vec_mul]
  refine ⟨_,rfl,fun i hi => ⟨Nat.mul_le_mul_left (2^6) (hg i hi).1,?_⟩⟩
  exact (Nat.mul_le_mul_left (2^6) (hg i hi).2).trans (by decide)

theorem lane {i : ℕ} (hi : i<n) (z : ℕ) :
    524288 ≤ digit (clean n (decode n z)) i := by
  obtain ⟨f,hf,hg⟩ := decoded n z
  rw [hf,clean_digit hi,digit_vec (show Fits n f from
    fun i hi => (hg i hi).2.trans_lt (by decide)) hi,
    show (134217727:ℕ)=2^27-1 by decide,Nat.and_two_pow_sub_one_of_lt_two_pow
      ((hg i hi).2.trans_lt (by decide))]
  exact (hg i hi).1

theorem checked {n r k : ℕ} {p : ℕ → ℕ} (hn : 6 ≤ n) (hk : n ≤ 2 ^ k) (hr : 2 ≤ r)
    (htip : 134217727 ≤ 61 * digit (clean n (p 1)) 0)
    (hall : ∀ h < r, check n r k 4 p h = true) : Table (value n r p) := by
  have hn' : 0 < n := by omega
  have hr' : 0 < r := by omega
  have hp : Repeats (r*n) (value n r p) := value_mod n r p
  refine ⟨value_le hn' r p,?_,?_⟩
  · rw [value,Nat.mod_eq_of_lt (by omega : 1 < r),
      Nat.div_eq_of_lt (by omega : 1 < r),Nat.zero_mod]
    exact htip
  have small (i : ℕ) (hi : i < r*n) : good (value n r p) i := by
    have hh := Nat.mod_lt i hr'
    have hj : i / r < n := (Nat.div_lt_iff_lt_mul hr').mpr (by rwa [mul_comm])
    have hw := good_row hn hr hk hh (hall _ hh) hj
    rwa [Nat.mod_add_div] at hw
  intro h
  have hs := small _ (Nat.mod_lt h (Nat.mul_pos hr' hn'))
  rw [good,hp.affine 3 0,hp.affine 3 2,hp.affine 3 1,hp.affine 12 6,
    hp.layered 4 false,hp.layered 4 true] at hs
  exact hs


def rawTable := value 6561 6561 packedValues
theorem concrete : Table rawTable :=
  checked (n := 6561) (r := 6561) (k := 13) (p := packedValues)
    (by decide) (by decide) (by decide)
    (by simpa only [Batch.digit, pow_zero, Nat.div_one] using tip_test) covered.span.all

theorem positive (i : ℕ) (h : i%3 ≠ 1) : 524288 ≤ rawTable i := by
  have a : (i%6561)%3 ≠ 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6561)]; exact h
  unfold rawTable value packedValues source
  rw [ite_eq_right a]
  exact lane (Nat.mod_lt _ (by decide)) _

theorem uniform : ∃ W, RowTable W ∧ ∀ i, 1 ≤ W i ∧ W i < 2^27 := by
  have c := concrete
  have ht := c.tip.trans (Nat.mul_le_mul_left 61 (c.below 1))
  refine ⟨lifted rawTable,⟨by omega,fun i => (c.top i).trans ht,c.expand⟩,fun i =>
    ⟨?_,(c.top i).trans_lt (by decide)⟩⟩
  by_cases e : i%3=1
  · let k := i/3
    rw [show i=3*k+1 by unfold k; omega,lifted_one]
    have low : 524288 ≤ peak rawTable 3 false (4*k+2) :=
      (positive (3*(4*k+2)+0) (by omega)).trans
        (layer_le (by decide : 0≤3) rawTable false (4*k+2))
    unfold shrink main
    omega
  exact (by decide : 1≤524288).trans ((positive i e).trans (c.below i))

#print axioms uniform
end R119.Weights
end
