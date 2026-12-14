module
public import Path119
@[expose] public section
namespace R119
open Finset
set_option maxHeartbeats 900000

@[ext] structure Node (v : ℕ) where
  word : List ℕ
  x : ℕ
  j : ℕ
  e : ℕ
  r : ℝ
  path : Path v word x j e r

variable {v M D : ℕ} {a b : Node v} {A : Finset (Node v)}

theorem Node.unique (hx : a.x=b.x) (he : a.e=b.e) : a=b := by
  obtain ⟨w,j,r⟩ := a.path.decode b.path hx he
  exact Node.ext w hx j he r

theorem width (hj : a.j=b.j) (he : a.e=b.e)
    (hd : b.j ≤ D) (hr : b.r ≤ M) (hm : 0<M) : a.x < b.x + (D+1)*M := by
  have l := a.path.interval.2.2.1
  rw [hj,he] at l
  have h := l.trans b.path.interval.2.2.2
  have g := mul_le_mul (Nat.cast_le.mpr hd : (b.j:ℝ) ≤ D) hr
    (zero_le_one.trans b.path.interval.1) (Nat.cast_nonneg _)
  have pos : (0:ℝ)<M := by exact_mod_cast hm
  exact_mod_cast (show (a.x:ℝ)<b.x+((D:ℝ)+1)*M by linarith)

theorem reduce (hj : a.j=b.j) (he : a.e=b.e)
    (hd : a.j ≤ D) (ha : a.r ≤ M) (hb : b.r ≤ M) (hm : 0<M)
    (eq : a.x % ((D+1)*M) = b.x % ((D+1)*M)) : a=b := by
  have u := width hj he (hj ▸ hd) hb hm
  have l := width hj.symm he.symm hd ha hm
  refine Node.unique (Nat.ModEq.eq_of_abs_lt eq ?_) he
  rw [abs_lt]
  omega

theorem total (L : ℕ) (hm : 0<M)
    (h : ∀ a ∈ A, a.j ≤ D ∧ a.e < L ∧ a.r ≤ M) :
    A.card ≤ (D+1)*L*((D+1)*M) := by
  let f := fun a : Node v => ((a.j,a.e),a.x%((D+1)*M))
  have hmap : Set.MapsTo f (A : Set _) (↑((range (D+1) ×ˢ range L) ×ˢ range ((D+1)*M))) := by
    intro a ha
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h a ha).1),
      mem_range.mpr (h a ha).2.1⟩,mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  have hin : Set.InjOn f (A : Set _) := by
    intro a ha b hb eq
    simp only [f,Prod.mk.injEq] at eq
    exact reduce eq.1.1 eq.1.2 (h a ha).1 (h a ha).2.2 (h b hb).2.2 hm eq.2
  simpa only [card_product,card_range] using card_le_card_of_injOn f hmap hin

theorem residue_count {j e : ℕ} (hm : 0<M) (hd : j ≤ D)
    (h : ∀ a ∈ A, a.j=j ∧ a.e=e ∧ a.r ≤ M) :
    A.card ≤ (D+1) * (A.image (fun a => a.x%M)).card := by
  let f := fun a : Node v => ((a.x/M)%(D+1),a.x%M)
  have hmap : Set.MapsTo f (A : Set _) (↑(range (D+1) ×ˢ A.image (fun a => a.x%M))) := by
    intro a ha
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),mem_image_of_mem _ ha⟩
  have hin : Set.InjOn f (A : Set _) := by
    intro a ha b hb eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨aj,ae,ar⟩ := h a ha
    obtain ⟨bj,be,br⟩ := h b hb
    refine reduce (aj.trans bj.symm) (ae.trans be.symm) (aj.le.trans hd) ar br hm ?_
    have hm' : a.x/M ≡ b.x/M [MOD D+1] := eq.1
    have g := (hm'.mul_left' (c:=M)).add_left (a.x%M)
    rw [Nat.mod_add_div,eq.2,Nat.mod_add_div,mul_comm M (D+1)] at g
    exact g
  simpa only [card_product,card_range] using card_le_card_of_injOn f hmap hin

#print axioms total
#print axioms residue_count
end R119
end
