import Target
open R91 Finset
noncomputable section
namespace R92
lemma selectStep (D : ℕ) (hd : 0 < D) (f : X D → ℂ) (x : X (D+2)) (a : ℝ)
    (h : a < (T D f x).re) : ∃ j, a < (f (nextIndex D x j)).re := by
  by_contra! bad
  have t := sum_le_sum (s := univ) (fun i _ => bad i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t
  change a < ((∑ j, f (nextIndex D x j)) / ((32*D:ℕ):ℂ)).re at h
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum, lt_div_iff₀
    (by exact_mod_cast (show 0 < 32*D by omega)), mul_comm] at h
  exact h.not_ge t

theorem selectPath (D : ℕ) (hd : 0 < D) (f : X D → ℂ) (n : ℕ)
    (x : X (D+2*n)) (a : ℝ) (h : a < (chain D f n x).re) :
    ∃ y, reaches D n x y ∧ a < (f y).re := by
  induction n with
  | zero => exact ⟨x,rfl,h⟩
  | succ n ih =>
    obtain ⟨j,t⟩ := selectStep (D+2*n) (by omega) (chain D f n) x a h
    obtain ⟨y,r,v⟩ := ih _ t
    exact ⟨y,⟨j,r⟩,v⟩

lemma negCost (z : ℂ) (h : z.re ≤ -(19/50)) : (19/50:ℝ)^2 ≤ ‖z‖^2 := by
  have t := Complex.re_le_norm (-z)
  rw [Complex.neg_re, norm_neg] at t
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

theorem count (d : ℕ) (f g : X d → ℂ) (mf : mean d f = 0) (mg : mean d g = 0)
    (vf : variance d f ≤ 1/2^50 * 84000^2)
    (vg : variance d g ≤ 1/2^50 * 84000^2) :
    ∃ S : Finset (X d), 9999*(3:ℕ)^d < 10000*S.card ∧
      ∀ x ∈ S, -(19/50) < (f x).re ∧ -(19/50) < (g x).re := by
  classical
  let S := univ.filter (fun x => -(19/50) < (f x).re ∧ -(19/50) < (g x).re)
  refine ⟨S,?_,fun x hx => (mem_filter.mp hx).2⟩
  have cost : ∀ x ∈ Sᶜ, (19/50:ℝ)^2 ≤ ‖f x‖^2 + ‖g x‖^2 := by
    intro x hx
    have hx' := mem_compl.mp hx
    by_cases e : -(19/50) < (f x).re
    · have v : (g x).re ≤ -(19/50) := le_of_not_gt (fun u =>
        hx' (mem_filter.mpr ⟨mem_univ _, e, u⟩))
      exact le_add_of_nonneg_of_le (sq_nonneg _) (negCost _ v)
    exact le_add_of_le_of_nonneg (negCost _ (le_of_not_gt e)) (sq_nonneg _)
  have t := (sum_le_sum cost).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at t
  simp only [variance, mf, mg, sub_zero, energyMean, div_le_iff₀ (by positivity :
    (0:ℝ) < 3^d)] at vf vg
  have size : (Sᶜ.card : ℝ) + S.card = 3^d := by
    exact_mod_cast (card_compl_add_card S).trans (ZMod.card _)
  have goal : 9999*(3:ℝ)^d < 10000*S.card := by
    linarith only [t,vf,vg,size,show (0:ℝ) < 3^d by positivity]
  exact_mod_cast goal

lemma hit_of_avg (D n : ℕ) (hd : 0 < D) (f : X D → ℂ) (base : X D → ℝ)
    (b : ∀ y, 233/500 ≤ base y) (x : X (D+2*n))
    (v : -(19/50) < (chain D f n x).re) : Hit D n f base x := by
  obtain ⟨y,h,a⟩ := selectPath D hd f n x _ v
  exact ⟨y,h,by linarith [b y]⟩

theorem fromBounds (D n : ℕ) (hd : 0 < D) (f g : X D → ℂ) (p q : X D → ℝ)
    (mf : mean D f = 0) (mg : mean D g = 0)
    (vf : variance (D+2*n) (chain D f n) ≤ 1/2^50 * 84000^2)
    (vg : variance (D+2*n) (chain D g n) ≤ 1/2^50 * 84000^2)
    (bp : ∀ y, 233/500 ≤ p y) (bq : ∀ y, 233/500 ≤ q y) :
    ∃ S : Finset (X (D+2*n)), 9999*(3:ℕ)^(D+2*n) < 10000*S.card ∧
      ∀ x ∈ S, Hit D n f p x ∧ Hit D n g q x := by
  obtain ⟨S,size,h⟩ := count _ _ _ ((meanChain D hd f n).trans mf)
    ((meanChain D hd g n).trans mg) vf vg
  exact ⟨S,size,fun x hx => ⟨hit_of_avg D n hd f p bp x (h x hx).1,
    hit_of_avg D n hd g q bq x (h x hx).2⟩⟩

lemma sufficient (D n : ℕ) (hd : 0 < D)
    (v : ∀ f : X D → ℂ, variance (D+2*n) (chain D f n) ≤ 1/2^50 * variance D f) :
    Guarantee D n := by
  intro f g p q mf mg vf vg bp bq
  exact fromBounds D n hd f g p q mf mg
    ((v f).trans (mul_le_mul_of_nonneg_left vf (by norm_num)))
    ((v g).trans (mul_le_mul_of_nonneg_left vg (by norm_num))) bp bq

theorem joint : Guarantee D₀ steps := sufficient D₀ steps (by decide) atR90
#print axioms joint
end R92
