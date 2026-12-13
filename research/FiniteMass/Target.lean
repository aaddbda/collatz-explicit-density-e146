import Certificate
open R91 Finset
noncomputable section
namespace R92

def nextIndex (D : ℕ) (x : X (D+2)) (j : Fin (32*D)) : X D :=
  scale D (32*D) (split D x).2 + (c (32*D) (split D x).1 j.val : X D)

def reaches (D : ℕ) : (n : ℕ) → X (D+2*n) → X D → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ j, reaches D n (nextIndex (D+2*n) x j) y

def Hit (D n : ℕ) (f : X D → ℂ) (base : X D → ℝ) (x : X (D+2*n)) : Prop :=
  ∃ y, reaches D n x y ∧ 43/500 < base y + (f y).re

def Guarantee (D n : ℕ) : Prop :=
  ∀ (f g : X D → ℂ) (p q : X D → ℝ),
    mean D f = 0 → mean D g = 0 →
    variance D f ≤ 84000^2 → variance D g ≤ 84000^2 →
    (∀ y, 233/500 ≤ p y) → (∀ y, 233/500 ≤ q y) →
    ∃ S : Finset (X (D+2*n)), 9999*(3:ℕ)^(D+2*n) < 10000*S.card ∧
      ∀ x ∈ S, Hit D n f p x ∧ Hit D n g q x
end R92
