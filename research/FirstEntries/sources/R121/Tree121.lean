module
public import Result119
import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace R121
open Finset Real CollatzLocal.Narrow R119
open scoped Classical
set_option maxHeartbeats 2000000

/-- Relative-height cap, including a fresh running minimum. -/
theorem reset {m W α r : ℝ} (hm : m ≤ 1) (hw : 1 ≤ W)
    (step : 1 ≤ r → m ≤ W * exp (-α * log r)) :
    m ≤ W * exp (-α * log (max 1 r)) := by
  rcases le_total 1 r with h|h
  · rw [max_eq_right h]; exact step h
  rw [max_eq_left h,log_one,mul_zero,exp_zero,mul_one]
  exact hm.trans hw

/-- Local budget rules on arbitrary ranked states. Labels must separate siblings. -/
theorem cut {σ β : Type} (rank : σ → ℕ) (value : σ → ℝ)
    (area : σ → Set β) (pay : Finset β → ℝ)
    (add : ∀ A B, Disjoint A B → pay (A ∪ B) = pay A + pay B)
    (rule : ∀ x, (∃ A : Finset β, ↑A ⊆ area x ∧ value x ≤ pay A) ∨
      (∃ y, rank y < rank x ∧ area y ⊆ area x ∧ value x ≤ value y) ∨
      (∃ y z, rank y < rank x ∧ rank z < rank x ∧ area y ⊆ area x ∧
        area z ⊆ area x ∧ Disjoint (area y) (area z) ∧ value x ≤ value y + value z))
    (x : σ) : ∃ A : Finset β, ↑A ⊆ area x ∧ value x ≤ pay A := by
  induction x using (measure rank).wf.induction with
  | h x ih =>
    rcases rule x with stop|⟨y,l,s,v⟩|⟨y,z,l,r,s,t,d,v⟩
    · exact stop
    · obtain ⟨A,a,f⟩ := ih y l
      exact ⟨A,a.trans s,v.trans f⟩
    obtain ⟨A,a,f⟩ := ih y l
    obtain ⟨B,b,g⟩ := ih z r
    have ab : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
      Set.disjoint_left.mp d (a ha) (b hb)
    exact ⟨A ∪ B,by rw [coe_union]; exact Set.union_subset (a.trans s) (b.trans t),
      by rw [add A B ab]; exact v.trans (add_le_add f g)⟩

/-- A successful fibre of size at least k follows from a strict budget gap.
    P includes all charges independent of the number of successes. -/
theorem synchronize {β γ : Type} (A : Finset β) (T : Finset γ) (f : β → γ)
    (map : ∀ a ∈ A, f a ∈ T) {k : ℕ} {P c V : ℝ} (hc : 0 ≤ c)
    (paid : V ≤ P + c * A.card) (gap : P + c * ↑(k*T.card) < V) :
    ∃ t ∈ T, ∃ U : Finset β, k ≤ U.card ∧ ∀ a ∈ U, a ∈ A ∧ f a = t := by
  by_contra no
  have bound : A.card ≤ k*T.card := by
    apply card_le_mul_card_image_of_maps_to (f:=f)
    · exact map
    intro t ht
    by_contra! lt
    exact no ⟨t,ht,_,lt.le,fun a h => mem_filter.mp h⟩
  exact gap.not_ge (paid.trans (by gcongr))

/-- Concrete application of the abstract fibre lemma to R119.grow.
    Adapted from R119.Population, keeping more of the entropy surplus. -/
def Rich (v : ℕ) : Prop :=
  ∃ (j e : ℕ) (A : Finset (Node v)), j ≤ 690000 ∧ 2^17063 ≤ A.card ∧
    ∀ a ∈ A, a.j=j ∧ a.e=e ∧ Cross a

theorem rich {v : ℕ} (hv : v%3=2) (high : 6*(2^16024*1)<v) : Rich v := by
  obtain ⟨W,c,hw⟩ := Weights.uniform
  let a : Node v := ⟨_,_,_,_,_,Path.root hv⟩
  have on : On a := by
    refine ⟨Nat.zero_le _, (by change (1:ℝ) ≤ M; linarith only [mp]), Or.inl ?_⟩
    change (1:ℝ) ≤ 2^16000*R119.slope 0 0
    rw [R119.slope,pow_zero,pow_zero,div_one,mul_one]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨A,hA,p⟩ := grow c hw high (2^21) a 1 on (Nat.le_add_left _ _) zero_lt_one
    (by change (1:ℝ) ≤ (219/220:ℝ)^0; simp) (at_one hw _)
  have h := fun x hx => (hA x hx).1
  have size : A.card ≤ X := (leaf_count (fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩)).trans
    (show 2^61*3^11991 ≤ (2:ℕ)^19067 from by decide +kernel)
  have l := low_count (D:=690000) (c:=floorS) (A:=A.filter fun x => Low x floorS)
    (fun x hx => ⟨(h x (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
  have lc : ((A.filter fun x => Low x floorS).card:ℝ)/2^80 ≤ 1/256 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (Nat.mul_le_mul_right 256 l).trans (by decide : (690000+1)^2*256 ≤ 2^80)
  have s : (A.card:ℝ)/X ≤ 1 := (div_le_one (by exact_mod_cast xp : (0:ℝ)<X)).mpr
    (by exact_mod_cast size)
  let H := A.filter Cross
  let T : Finset (ℕ × ℕ) := range (2^20) ×ˢ range (2^21)
  let f := fun x : Node v => (x.j,x.e)
  have map : ∀ x ∈ H, f x ∈ T := by
    intro x hx
    have hx' : Cross x := (mem_filter.mp hx).2
    have u := limit hx'.2.1
    have d := hx'.1
    simp only [T,f,mem_product,mem_range]
    clear * - d u
    constructor <;> omega
  have paid : budget X 690000 1 ≤ 1+20000*(1/256) + (20000/(2:ℝ)^17106)*H.card := by
    apply p.trans
    unfold Pay H
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [s,lc]
  have gap : 1+20000*(1/256) + (20000/(2:ℝ)^17106)*↑((2:ℕ)^17063*T.card) <
      budget X 690000 1 := by
    have eq : (2:ℕ)^17063*T.card*4=2^17106 := by
      unfold T
      rw [card_product,card_range,card_range,show (4:ℕ)=2^2 by decide,←pow_add,←pow_add,←pow_add]
    have e : (20000/(2:ℝ)^17106)*↑((2:ℕ)^17063*T.card) = 5000 := by
      rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
      have ee : (↑((2:ℕ)^17063*T.card):ℝ)*4=2^17106 := by exact_mod_cast eq
      rw [←ee]; ring
    rw [e,budget,X,Nat.cast_pow,Nat.cast_ofNat,mul_one,mul_one,log_pow]
    push_cast
    linarith only [log_two_lt_d9]
  clear_value T
  obtain ⟨⟨j,e⟩,_,U,k,g⟩ := synchronize (k:=2^17063) (P:=1+20000*(1/256)) (c:=20000/(2:ℝ)^17106) (V:=budget X 690000 1) H T f (by exact map) (by positivity) paid gap
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.two_pow_pos 17063).trans_le k)
  have good {y} (hy : y ∈ U) : y.j=j ∧ y.e=e ∧ Cross y := by
    obtain ⟨m,eq⟩ := g y hy
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq,(mem_filter.mp m).2⟩
  exact ⟨j,e,U,(good hx).1 ▸ (good hx).2.2.1,k,fun _ hy => good hy⟩

#print axioms rich
end R121
end
