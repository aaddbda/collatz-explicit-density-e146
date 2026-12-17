import Direction2.FullProof
import Level.Count.Tree.TreeCut
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Zero-recheck bridge from `Direction2.Full.principal` to `CollatzLocal.Narrow.Capacity`

Imports the precompiled 81-shard `Direction2.FullProof` theorem (`19,683` strips of `3^17`)
and lifts it cleanly into upstream `CollatzLocal.Narrow.Capacity` at exponent `113/125`.
-/

namespace CollatzLocal.Narrow.Direction2Bridge

open Real

theorem second_of_d2 {x y : ℕ} (h : Direction2.Second x y) :
    CollatzLocal.Narrow.Second x y :=
  h

theorem capacity_of_d2 {X : ℕ} {w : ℕ → ℝ} {B : ℝ}
    (h : Direction2.Capacity X w B) : CollatzLocal.Narrow.Capacity X w B := by
  refine ⟨h.root, h.crossing, fun x hx hlt => ?_⟩
  rcases h.step x hx hlt with hs | ⟨y, q, hs, hq1, hq2, hleft, hright⟩
  · exact Or.inl hs
  · exact Or.inr ⟨y, q, second_of_d2 hs, hq1, hq2, hleft, hright⟩

private theorem crossing_pow :
    (20 : ℕ) ^ 113 * 20 ^ 125 ≤ 301 ^ 125 := by decide +kernel

private theorem crossing_410694 {X x : ℕ} (hx : 0 < x) (hX : 0 < X) (h : X ≤ 4 * x) :
    Direction2.scaleAt x ≤
      (301 / 20 : ℝ) / exp ((113 / 125 : ℝ) * log X) := by
  have hh : (X : ℝ) ≤ 4 * x := by exact_mod_cast h
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at ht
  have hc : ((20 : ℝ) ^ 113) * (20 : ℝ) ^ 125 ≤ (301 : ℝ) ^ 125 := by
    exact_mod_cast crossing_pow
  have h20 : log (20 : ℝ) = log 4 + log 5 := by
    rw [show (20 : ℝ) = 4 * 5 by norm_num, log_mul (by positivity) (by positivity)]
  have hl := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow] at hl
  push_cast at hl
  rw [Direction2.scaleAt, le_div_iff₀ (exp_pos _), ← exp_add]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp, log_div (by positivity) (by positivity)]
  linarith only [ht, hl, h20]

private theorem capacity_410694 {X : ℕ} {v : ℕ → ℕ}
    (c : Direction2.RowTable v) (hX : 0 < X) :
    CollatzLocal.Narrow.Capacity X (Direction2.densityWeight v)
      ((8729 / 10 : ℝ) / exp ((113 / 125 : ℝ) * log X)) := by
  have h := capacity_of_d2 (c.cap hX)
  refine ⟨h.root, ?_, h.step⟩
  intro x _ hx
  have hx' : 0 < x := by omega
  have hh : (Direction2.raw v x : ℝ) ≤ Direction2.hRatio * Direction2.raw v 5 := by
    exact_mod_cast c.bound x
  have hs := crossing_410694 hx' hX hx
  have hv : 0 < (Direction2.raw v 5 : ℝ) := Nat.cast_pos.mpr c.tip
  have hBeq : (8729 / 10 : ℝ) =
      (Direction2.hRatio : ℝ) * (301 / 20 : ℝ) := by
    unfold Direction2.hRatio
    norm_num
  rw [Direction2.densityWeight, div_le_iff₀ hv, hBeq]
  have he : 0 < Direction2.scaleAt x := exp_pos _
  refine (mul_le_mul hh hs he.le (by positivity)).trans_eq ?_
  ring

theorem principal_capacity_410694 {X : ℕ} (hX : 0 < X) :
    ∃ w : ℕ → ℝ, CollatzLocal.Narrow.Capacity X w
      ((8729 / 10 : ℝ) / exp ((113 / 125 : ℝ) * log X)) := by
  obtain ⟨v, hv⟩ := Direction2.Full.principal
  exact ⟨Direction2.densityWeight v, capacity_410694 hv hX⟩

end CollatzLocal.Narrow.Direction2Bridge
