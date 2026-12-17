module

public import Level.Count.Main.Finish
public import Level.Count.Transform.RelaxBounds
public import Level.Count.Transform.RelaxGrid
public import Level.Count.Transform.RelaxRenewal
public import Level.Count.Comparison.ErrorPackReal
public import Level.Count.Transform.RelaxCharges

/-!
# From the primitive transform bounds to the early comparison

The packed rows provide upward estimates for every term of the finite
renewal certificate. The only transform input is a bound at primitive
frequencies of the residual trit groups.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax.Assessment
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Paid

private theorem hit_check (c : ℕ) (hc : Coeff c) (d : ℕ) (hd : d ≤ height c) :
    HeadRow.hitP (2 ^ c) (height c) d ≤ (Batch.digit (hit c) d : ℝ) / 2 ^ 48 := by
  have ht : (Pack.packed c (height c)).t = hit c := by
    rcases hc with rfl | rfl | rfl
    · exact hit_two
    · exact hit_four
    · exact hit_twelve
  have he : (Pack.scale : ℝ) = 2 ^ 48 := by norm_num [Pack.scale]
  have h := Pack.hit_le hc.pos (height_bound c) hd
  simp only [Pack.readHead, ht, he] at h
  exact h

private theorem moment_increase {s n : ℕ} (hs : s ≤ n) (H : ℕ) (T : Finset BWord) (d : ℕ) :
    countMoment s H T d ≤ countMoment n H T d := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ?_) (by positivity)
  exact add_le_add_left (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hs) (by positivity)) _

private theorem price_energy (hp : Profile) (a : Atom)
    (hb : (∑ d ∈ Icc a.l a.r,
      rate (a.m + 1 - d) * √(packedQ a.c a.H a.n d)) ≤ a.e / (2 : ℝ) ^ 60)
    (hc : Coeff a.c) (hh : a.H ≤ height a.c) (hr : a.r ≤ a.H) (hm : a.r < a.m)
    (q s : ℕ) (h₁ : a.m ≤ s) (h₂ : s ≤ a.n) (hq : s ≤ q)
    (T : Finset BWord) (ht : T ⊆ safeHeads (2 ^ a.c) a.H)
    (hi : ∀ w ∈ T, ones w ∈ Icc a.l a.r) :
    residueAvg q (fun x => detail a.m s (refHead q T) x ^ 2) ≤
      (a.e / (2 : ℝ) ^ 60) ^ 2 := by
  have hw (d : ℕ) (hd : d ∈ Icc a.l a.r) : d ≤ a.r := (mem_Icc.mp hd).2
  have hT : T ⊆ allWords a.H := fun _ hv => mem_allWords.mpr (mem_safeHeads.mp (ht hv)).1
  have hz (d : ℕ) (_ : d ∈ Icc a.l a.r) : 0 ≤ rate (a.m + 1 - d) := Real.sqrt_nonneg _
  have hband := ref_head_energy h₁ hq hT hi
    (fun d hd => (hw d hd).trans hm.le) hz
    (fun k hk _ d _ x hx => rate_upper hp (by omega : a.m + 1 - d ≤ k - d) x hx)
  refine hband.trans (pow_le_pow_left₀
    (sum_nonneg fun d hd => mul_nonneg (hz d hd) (Real.sqrt_nonneg _))
    (le_trans ?_ hb) _)
  refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (hz d hd)
  exact (moment_increase h₂ _ _ _).trans
    (Pack.moment_le hc.pos (hh.trans (height_bound _)) ((hw d hd).trans hr) ht _)

theorem verify (hp : Profile) : Verify := by
  refine ⟨hit_check, ?_⟩
  intro i hi
  dsimp only
  intro hc hh hh' hl hr hm hw
  refine ⟨?_, price_energy hp (atom i) (Paid.bound i hi) hc hh' hr hm⟩
  rw [charge]
  split
  · rename_i he
    obtain ⟨h₁,h₂,h₃⟩ := hw he
    rw [h₁, h₂]
    exact Pack.outside_window _ hh h₃
  · exact (Pack.omitted_le hc.pos (hh'.trans (height_bound _)) hl).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Paid.checked i hi).2) (by positivity))

open Active in
theorem priced_law (hp : Profile) {V : ℕ → ℝ} (hv : Ledger V)
    {c j : ℕ} {E b : ℝ} (hc : Coeff c) (hj : j < 67)
    (h : Priced V c (curQ j) (nextQ j) (d (j + look j) - d j) E b) (S : ℕ) :
    BandBound (curQ j) (nextQ j) (law j (look j) (nextQ j) S) E (2 * b) :=
  priced_law_of_verify (verify hp) hv hc hj h S

end CollatzLocal.Narrow.Relax.Assessment
end

/-!
# The two deadlines from the unmarked estimate through 145

The first 67 comparisons use the retuned conductor bands. Later
generations use the existing fifth-power bound and physical clock.
The same time-arc receipts are required for the initial selection.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active LiftReplay

set_option exponentiation.threshold 2500
set_option maxRecDepth 6144
attribute [local irreducible] upperFine restrictNative fine

theorem Profile.fifth (h : Profile) : ForecastPower.Primitive := by
  intro s hs x hx
  have he := pow_le_pow_left₀ (norm_nonneg _) (h.primitive s x hx) 2
  rw [div_pow,one_pow] at he
  exact he.trans ((unmarkedWeight_fifths hs).2.trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

private theorem step {A : Finset BWord} {α : BWord → ℝ} {t j : ℕ}
    (h : Profile) (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) (hj : j < 144) :
    |total A α t (j+1) - total A α t j| ≤
      Scalar.coeff j * √(B A α t j) + Scalar.fixed j := by
  rcases lt_or_ge j 67 with hl | hl
  · obtain ⟨c,hc,E,b,he,hr,hf⟩ := Account.generation hl
    have hb (S : ℕ) (_ : S ∈ window j) :=
      Assessment.priced_law h Account.ledger hc hl he S
    rw [total_diff]
    have hd := deletion_loss hA hα ht (by omega : j < 256)
    refine error_step (cur_le_next (by omega : j < 256)) (fun S _ x =>
      ⟨hist_nonneg hα (by omega : j ≤ 256) t (nextQ j) S x,
        hist_cap hA hα ht (by omega : j < 256) le_rfl S x⟩)
      hb (B_hist hA α t (by omega : j ≤ 256) (nextQ j))
      (M_hist hA α t (by omega : j < 256)) ?_ hr ((add_le_add_right hd _).trans hf)
    rw [sub_sub_cancel]
  rw [(Scalar.later hl).1,(Scalar.later hl).2]
  exact ForecastPower.total_step hA hα ht (by omega) (ForecastPower.power_price h.fifth hl hj)

theorem Profile.initiate (h : Profile) : ForecastInitiation := by
  intro A α t hA hα hm ht
  have q : Scalar.Input (total A α t) (B A α t) :=
    ⟨fun _ hj => delay_total hA hα hm t hj, fun _ hj => step h hA hα ht hj⟩
  exact ⟨q.delay,q.start,q.cap⟩

theorem Profile.offers (h : Profile) : ForecastGoal Offers := by
  apply offer_of_forecast
  intro A α t hA hα ht ha hs
  exact forecast_apply_of_init h.initiate hA hα ht ha hs

theorem profile (hp : Early) : Profile := (Tile.initial hp).extend

end CollatzLocal.Narrow.Relax
end
