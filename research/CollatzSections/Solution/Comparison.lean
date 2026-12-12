import Square
import Parity
import OneBarrier

/-! Explicit inverse paths and applications to finite counting. -/
open Finset CollatzPosDens CollatzPosDens.TwoStep CollatzPosDens.TwoStep.Cascade
set_option exponentiation.threshold 400

theorem one_edge_density {t : ℕ} (ht : 0 < t) (h3 : ¬ 3 ∣ t) :
    let q : ℕ := ⌈(1668728 : ℚ) * (101 / 100) ^ (9853 : ℕ)⌉₊
    let L : ℕ := 3 ^ (q - 220)
    ∃ G : Finset ℕ, G ⊆ range L ∧ L < G.card * 2 ^ 119 ∧
      ∀ i ∈ G, ∀ N : ℕ, let u : ℕ := t + 3 ^ 221 * i
        ⌊(N : ℝ) / ((u : ℝ) ^ (25/11 : ℝ) * ((2 ^ (2 ^ 353) : ℕ) : ℝ))⌋₊ ≤
          #{n ∈ range N | Odd n ∧
            ReachWithin collatz u n ⌊(1046/100 : ℝ) * Real.log ((n : ℝ) / u)⌋₊ ∧
            ReachWithin collatzAccel (u / 2 ^ padicValNat 2 u) n
              ⌊(34881/10000 : ℝ) * Real.log ((n : ℝ) / u)⌋₊} := by
  have h := one_221 ht h3
  unfold liftResult densityFor at h
  rw [conductor_def, generationThreshold_def, double_eq] at h
  exact h

theorem two_edge_density {t : ℕ} (ht : 0 < t) (h3 : ¬ 3 ∣ t) :
    let q : ℕ := ⌈(1668728 : ℚ) * (101 / 100) ^ (9853 : ℕ)⌉₊
    let L : ℕ := 3 ^ (q - 328)
    ∃ G : Finset ℕ, G ⊆ range L ∧ L < G.card * 2 ^ 119 ∧
      ∀ i ∈ G, ∀ N : ℕ, let u : ℕ := t + 3 ^ 330 * i
        ⌊(N : ℝ) / ((u : ℝ) ^ (25/11 : ℝ) * ((2 ^ (2 ^ 353) : ℕ) : ℝ))⌋₊ ≤
          #{n ∈ range N | Odd n ∧
            ReachWithin collatz u n ⌊(1046/100 : ℝ) * Real.log ((n : ℝ) / u)⌋₊ ∧
            ReachWithin collatzAccel (u / 2 ^ padicValNat 2 u) n
              ⌊(34881/10000 : ℝ) * Real.log ((n : ℝ) / u)⌋₊} := by
  have h := two_330 ht h3
  unfold liftResult densityFor at h
  rw [conductor_def, generationThreshold_def, double_eq] at h
  exact h

theorem two_edge_density_329 {t : ℕ} (ht : 0 < t) (h3 : ¬ 3 ∣ t) :
    let q : ℕ := ⌈(1668728 : ℚ) * (101 / 100) ^ (9853 : ℕ)⌉₊
    let L : ℕ := 3 ^ (q - 327)
    ∃ G : Finset ℕ, G ⊆ range L ∧ L < G.card * 2 ^ 119 ∧
      ∀ i ∈ G, ∀ N : ℕ, let u : ℕ := t + 3 ^ 329 * i
        ⌊(N : ℝ) / ((u : ℝ) ^ (25/11 : ℝ) * ((2 ^ (2 ^ 353) : ℕ) : ℝ))⌋₊ ≤
          #{n ∈ range N | Odd n ∧
            ReachWithin collatz u n ⌊(1046/100 : ℝ) * Real.log ((n : ℝ) / u)⌋₊ ∧
            ReachWithin collatzAccel (u / 2 ^ padicValNat 2 u) n
              ⌊(34881/10000 : ℝ) * Real.log ((n : ℝ) / u)⌋₊} := by
  have h := two_329 ht h3
  unfold liftResult densityFor at h
  rw [conductor_def, generationThreshold_def, double_eq] at h
  exact h

theorem missing_class {t : ℕ} (ht : 0 < t) (h3 : ¬ 3 ∣ t) :
    ∃ r : ℕ, r ≡ 6275 [MOD 3^8] ∧
      ∀ a ≤ 2^350, ∀ y : ℕ, 3*y+1 = 2^a*t → ¬ y ≡ r [MOD 3^221] := by
  exact one_gap ht h3

theorem general_sections {k t : ℕ} (hk : 3 ≤ k) (ht : 0 < t) (hu : ¬ 3 ∣ t) :
    ∃ f g : ℕ → ℕ, (∀ r s, f r ≠ g s) ∧
      ∀ F ∈ [f,g], ∀ r : ℕ, F r ≡ r [MOD 3^(3*k+1)] ∧
        ∃ x a b : ℕ, 0 < a ∧ 0 < b ∧ 3*x+1 = 2^a*t ∧ 3*F r+1 = 2^b*x ∧
          66180 ≤ a+b ∧ a+b < 132358 + 2*(3^k+10*3^(2*k)) := by
  obtain ⟨E,f,g,hf,hg,hne⟩ := uniform_sections hk ht hu
  refine ⟨fun r => f r, fun r => g r, fun _ _ => hne _ _, ?_⟩
  intro F hF r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hF
  rcases hF with rfl|rfl
  · obtain ⟨he,p,-⟩ := hf r
    have lo := p.floor
    rw [seedShift_eq] at lo
    have hi := p.budget
    unfold sectionBound at hi
    exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp he,p.x,p.a,p.b,p.first_pos,p.second_pos,
      p.first,p.second,lo,by omega⟩
  · obtain ⟨he,p,-⟩ := hg r
    have lo := p.floor
    rw [seedShift_eq] at lo
    have hi := p.budget
    unfold sectionBound at hi
    exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp he,p.x,p.a,p.b,p.first_pos,p.second_pos,
      p.first,p.second,lo,by omega⟩

private theorem append_edge {t x d e a y : ℕ} (h : walk t x d e)
    (ha : 0 < a) (he : 3 * y + 1 = 2 ^ a * x) : walk t y (d + 1) (e + a) := by
  obtain ⟨f,g,h0,hx,hs,hg⟩ := h
  refine ⟨fun i => if i = d+1 then y else f i,fun i => if i = d then a else g i,
    by simp [h0],by simp,?_,?_⟩
  · rw [sum_range_succ,ite_eq_left rfl,← hs]
    congr 1
    exact sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne
  · intro i hi
    by_cases h : i = d
    · subst i
      simpa [hx] using And.intro ha he
    · simp only [ite_eq_right h,ite_eq_right (by omega : i+1 ≠ d+1),ite_eq_right
        (by omega : i ≠ d+1)]
      exact hg i (by omega)

private theorem chain_walk {t y j e : ℕ} (h : Chain t y j e) : walk t y (2*j) e := by
  induction h with
  | pair p =>
    have h0 : walk t t 0 0 :=
      ⟨fun _ => t,fun _ => 0,rfl,rfl,by simp,fun i hi => by omega⟩
    simpa using append_edge (append_edge h0 p.first_pos p.first) p.second_pos p.second
  | snoc _ p ih =>
    rw [Nat.mul_succ,← add_assoc _ p.a]
    exact append_edge (append_edge ih p.first_pos p.first) p.second_pos p.second


private theorem localWalk {t j m B : ℕ} (h : Covers t j m B) (r : ℕ) :
    ∃ y e : ℕ, y ≡ r [MOD 3^m] ∧ e ≤ B ∧ walk t y (2*j) e := by
  obtain ⟨y,e,hy,he,hc⟩ := h r
  exact ⟨y,e,hy,he,chain_walk hc⟩


theorem uniform_square_root_sections {m : ℕ} (hm : 15 ≤ m) :
    ∃ j : ℕ, 1 ≤ j ∧ 2^j ≤ m ∧ ∀ {t : ℕ}, 0 < t → ¬ 3 ∣ t → ∀ r : ℕ,
      ∃ y e : ℕ, y ≡ r [MOD 3^m] ∧ e ≤ 24*3^((m+8)/2) ∧ walk t y (2*j) e := by
  obtain ⟨j,hj,h⟩ := uniformFast m hm
  obtain ⟨_,_,-,-,p⟩ := h 1 (by decide) (by decide) 0
  exact ⟨j,p.depth,hj,fun {_} ht hu => localWalk (h _ ht hu)⟩

theorem four_edge_cover {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) :
    ∀ r : ℕ, ∃ y e : ℕ, y ≡ r [MOD 3^380] ∧ e ≤ 2^350 ∧ walk t y 4 e := by
  exact localWalk (cover380 ht hu)

theorem deep_cover {t l : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) (hl : l ≤ 2 ^ 329) :
    ∀ r : ℕ, ∃ y e : ℕ, y ≡ r [MOD 3^433] ∧ e ≤ 2^350 ∧ walk t y (18+2*l) e := by
  rw [show 18+2*l = 2*(9+l) by ring]
  exact localWalk (deep ht hu hl)

theorem four_edge_density {t : ℕ} (ht : 0 < t) (h3 : ¬ 3 ∣ t) :
    let q : ℕ := ⌈(1668728 : ℚ) * (101 / 100) ^ (9853 : ℕ)⌉₊
    let L : ℕ := 3 ^ (q - 380)
    ∃ G : Finset ℕ, G ⊆ range L ∧ L < G.card * 2 ^ 119 ∧
      ∀ i ∈ G, ∀ N : ℕ, let u : ℕ := t + 3 ^ 384 * i
        ⌊(N : ℝ) / ((u : ℝ) ^ (25/11 : ℝ) * ((2 ^ (2 ^ 353) : ℕ) : ℝ))⌋₊ ≤
          #{n ∈ range N | Odd n ∧
            ReachWithin collatz u n ⌊(1046/100 : ℝ) * Real.log ((n : ℝ) / u)⌋₊ ∧
            ReachWithin collatzAccel (u / 2 ^ padicValNat 2 u) n
              ⌊(34881/10000 : ℝ) * Real.log ((n : ℝ) / u)⌋₊} := by
  have h := dense380 ht h3
  unfold liftResult densityFor at h
  rw [conductor_def, generationThreshold_def, double_eq] at h
  exact h

theorem deep_density {t l : ℕ} (ht : 0 < t) (h3 : ¬ 3 ∣ t) (hl : l ≤ 2 ^ 329) :
    let q : ℕ := ⌈(1668728 : ℚ) * (101 / 100) ^ (9853 : ℕ)⌉₊
    let L : ℕ := 3 ^ (q - 433)
    ∃ G : Finset ℕ, G ⊆ range L ∧ L < G.card * 2 ^ 119 ∧
      ∀ i ∈ G, ∀ N : ℕ, let u : ℕ := t + 3 ^ (451+2*l) * i
        ⌊(N : ℝ) / ((u : ℝ) ^ (25/11 : ℝ) * ((2 ^ (2 ^ 353) : ℕ) : ℝ))⌋₊ ≤
          #{n ∈ range N | Odd n ∧
            ReachWithin collatz u n ⌊(1046/100 : ℝ) * Real.log ((n : ℝ) / u)⌋₊ ∧
            ReachWithin collatzAccel (u / 2 ^ padicValNat 2 u) n
              ⌊(34881/10000 : ℝ) * Real.log ((n : ℝ) / u)⌋₊} := by
  have h := dense433 ht h3 hl
  unfold liftResult densityFor at h
  rw [conductor_def, generationThreshold_def, double_eq] at h
  rw [show 433+2*(9+l) = 451+2*l by ring] at h
  exact h
