module
public import Build119
import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace R119
open Finset Real CollatzLocal.Narrow
open scoped Classical
set_option maxHeartbeats 1400000
variable {v : ℕ} {A : Finset (Node v)}

theorem few_aux {J L : ℕ} (hJ : 2^20 ≤ J) (hL : 2^21 ≤ L) (no : ¬ Population v) (h : ∀ a ∈ A, Cross a) : A.card ≤ 2^17057*(J*L) := by
  let f := fun a : Node v => (a.j,a.e)
  let T := range J ×ˢ range L
  have hmap : ∀ a ∈ A, f a ∈ T := by
    intro a ha
    have l := limit (h a ha).2.1
    have d := (h a ha).1
    simp only [T,f,mem_product,mem_range]
    clear * - d l hJ hL
    constructor <;> omega
  have k : ∀ b ∈ T, (A.filter (fun a => f a=b)).card ≤ 2^17057 := by
    intro b _
    by_contra! gt
    have m {a} (ha : a ∈ A.filter (fun a => f a=b)) :
        a.j=b.1 ∧ a.e=b.2 ∧ Cross a := by
      obtain ⟨hx,e⟩ := mem_filter.mp ha
      exact ⟨congrArg Prod.fst e,congrArg Prod.snd e,h a hx⟩
    obtain ⟨a,ha⟩ := card_pos.mp (lt_trans (Nat.two_pow_pos _) gt)
    apply no
    exact ⟨b.1,b.2,_,(m ha).1 ▸ (m ha).2.2.1,gt.le,fun _ ht => m ht⟩
  have g : A.card ≤ 2^17057 * T.card := by
    apply card_le_mul_card_image_of_maps_to (f:=f)
    · exact hmap
    · exact k
  unfold T at g
  rw [card_product,card_range,card_range] at g
  exact g

theorem few (no : ¬ Population v) (h : ∀ a ∈ A, Cross a) : A.card ≤ 2^17098 := by
  have p (i j k : ℕ) : 2^i*(2^j*2^k) = (2:ℕ)^(i+(j+k)) := by rw [←pow_add,←pow_add]
  exact (few_aux le_rfl le_rfl no h).trans_eq (p 17057 20 21)

private theorem small_fraction {k t n : ℕ} (h : n ≤ 2^k) (e : k+8 ≤ t) :
    (n:ℝ)/2^t ≤ 1/256 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have g : n * 2^8 ≤ 2^t :=
    (Nat.mul_le_mul_right _ h).trans (by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) e)
  exact_mod_cast (show n*256 ≤ 2^t from g)

theorem pay_upper (no : ¬Population v) (h : ∀ a ∈ A, On a) : Pay A ≤ 158 := by
  have size : A.card ≤ X := (leaf_count (fun a ha => ⟨(h a ha).1,(h a ha).2.1⟩)).trans
    (show 2^61*3^11991 ≤ (2:ℕ)^19067 from by decide +kernel)
  have l := low_count (D:=690000) (c:=floorS) (A:=A.filter fun a => Low a floorS)
    (fun a ha => ⟨(h a (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
  have g := few no (A:=A.filter Cross) (fun _ ha => (mem_filter.mp ha).2)
  have lc := small_fraction (k:=40) (t:=80) (l.trans (by decide)) (by decide)
  have gc := small_fraction (t:=17106) g (by decide)
  have s : (A.card:ℝ)/X ≤ 1 := (div_le_one (by exact_mod_cast xp : (0:ℝ)<X)).mpr
    (by exact_mod_cast size)
  unfold Pay
  linarith only [lc,gc,s]

theorem root_budget : 158 < budget X 690000 1 := by
  rw [budget,X,Nat.cast_pow,Nat.cast_ofNat,mul_one,mul_one,log_pow]
  push_cast
  linarith only [log_two_lt_d9]

theorem population (hv : v%3=2) (high : 6*(2^16024*1)<v) : Population v := by
  obtain ⟨W,c,hw⟩ := Weights.uniform
  let a : Node v := ⟨_,_,_,_,_,Path.root hv⟩
  have on : On a := by
    refine ⟨Nat.zero_le _, (by change (1:ℝ) ≤ M; linarith only [mp]), Or.inl ?_⟩
    change (1:ℝ) ≤ 2^16000*slope 0 0
    rw [slope,pow_zero,pow_zero,div_one,mul_one]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨A,h,p⟩ := grow c hw high (2^21) a 1 on (Nat.le_add_left _ _) zero_lt_one
    (by change (1:ℝ) ≤ (219/220:ℝ)^0; simp) (at_one hw _)
  by_contra no
  exact root_budget.not_ge (p.trans (pay_upper no fun x hx => (h x hx).1))

#print axioms population
end R119
end
