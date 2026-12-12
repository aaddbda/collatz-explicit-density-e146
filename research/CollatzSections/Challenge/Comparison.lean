import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Choose.Basic
open Finset
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
def collatzAccel (n : ℕ) : ℕ := (3*n+1) / 2 ^ padicValNat 2 (3*n+1)
@[reducible] def ReachWithin {α : Type*} (f : α → α) (target n : α) (steps : ℕ) : Prop :=
  ∃ r ≤ steps, f^[r] n = target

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
  sorry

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
  sorry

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
  sorry

theorem missing_class {t : ℕ} (ht : 0 < t) (h3 : ¬ 3 ∣ t) :
    ∃ r : ℕ, r ≡ 6275 [MOD 3^8] ∧
      ∀ a ≤ 2^350, ∀ y : ℕ, 3*y+1 = 2^a*t → ¬ y ≡ r [MOD 3^221] := by
  sorry

theorem general_sections {k t : ℕ} (hk : 3 ≤ k) (ht : 0 < t) (hu : ¬ 3 ∣ t) :
    ∃ f g : ℕ → ℕ, (∀ r s, f r ≠ g s) ∧
      ∀ F ∈ [f,g], ∀ r : ℕ, F r ≡ r [MOD 3^(3*k+1)] ∧
        ∃ x a b : ℕ, 0 < a ∧ 0 < b ∧ 3*x+1 = 2^a*t ∧ 3*F r+1 = 2^b*x ∧
          66180 ≤ a+b ∧ a+b < 132358 + 2*(3^k+10*3^(2*k)) := by
  sorry

def walk (t y d e : ℕ) : Prop :=
  ∃ x a : ℕ → ℕ, x 0 = t ∧ x d = y ∧ (∑ i ∈ range d, a i) = e ∧
    ∀ i < d, 0 < a i ∧ 3*x (i+1)+1 = 2^(a i)*x i

theorem parity_obstruction {t m d B : ℕ}
    (h : ∀ r : ℕ, ∃ y e : ℕ, y ≡ r [MOD 3^m] ∧ e ≤ B ∧ walk t y d e) :
    3^m ≤ Nat.choose ((B+d)/2) d := by
  sorry

theorem uniform_square_root_sections {m : ℕ} (hm : 15 ≤ m) :
    ∃ j : ℕ, 1 ≤ j ∧ 2^j ≤ m ∧ ∀ {t : ℕ}, 0 < t → ¬ 3 ∣ t → ∀ r : ℕ,
      ∃ y e : ℕ, y ≡ r [MOD 3^m] ∧ e ≤ 24*3^((m+8)/2) ∧ walk t y (2*j) e := by
  sorry

theorem four_edge_cover {t : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) :
    ∀ r : ℕ, ∃ y e : ℕ, y ≡ r [MOD 3^380] ∧ e ≤ 2^350 ∧ walk t y 4 e := by
  sorry

theorem deep_cover {t l : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t) (hl : l ≤ 2 ^ 329) :
    ∀ r : ℕ, ∃ y e : ℕ, y ≡ r [MOD 3^433] ∧ e ≤ 2^350 ∧ walk t y (18+2*l) e := by
  sorry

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
  sorry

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
  sorry
