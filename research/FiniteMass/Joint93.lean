import Route
import Peeling
open R91 Finset
noncomputable section
namespace R93

def baseline (D h k : ℕ) (K : Kernel (X (D)) (X (h+k))) (f : X (h+k) → ℝ) :=
  K.run (proj (splitD h k) f)

def success (D h k n : ℕ) (K : Kernel (X (D)) (X (h+k))) (f : X (h+k) → ℝ) (x : X (D+2*n)) :=
  ∃ (y : X (D)) (z : X (h+k)), R92.reaches (D) n x y ∧ K.path y z ∧ 43/500 < f z

lemma realization (D h k n : ℕ) (K : Kernel (X (D)) (X (h+k))) (f : X (h+k) → ℝ) (x : X (D+2*n))
    (hit : R92.Hit (D) n (tailF K (splitD h k) f) (baseline D h k K f) x) :
    success D h k n K f x := by
  obtain ⟨y,p,t⟩ := hit
  unfold tailF baseline at t
  rw [Complex.ofReal_re] at t
  have u : 43/500 < K.run f y := by linarith
  obtain ⟨z,v,w⟩ := K.attainable _ _ _ u
  exact ⟨y,z,p,v,w⟩

def Both (D h k n : ℕ) (P : Branch → Kernel (X D) (X (h+k))) (f : X (h+k) → ℝ) :=
  ∃ S : Finset (X (D+2*n)), 9999*(3:ℕ)^(D+2*n) < 10000*S.card ∧
    ∀ x ∈ S, success D h k n (P .first2) f x ∧ success D h k n (P .first4) f x

def Low (D h k : ℕ) (P : Branch → Kernel (X D) (X (h+k))) (f : X (h+k) → ℝ) :=
  ∀ (b : Branch) (y : X (D)), 233/500 ≤ baseline D h k (P b) f y

theorem link (D h k n : ℕ) (P : Branch → Kernel (X D) (X (h+k))) (f : X (h+k) → ℝ) (g : R92.Guarantee (D) n)
    (m : avg (fun x => f x^2) ≤ 84000^2) (l : Low D h k P f) : Both D h k n P f := by
  have a := transfer (P .first2) (splitD h k) f
  have b := transfer (P .first4) (splitD h k) f
  obtain ⟨S,size,t⟩ := g _ _ _ _ a.1 b.1 (a.2.trans m) (b.2.trans m)
    (l .first2) (l .first4)
  exact ⟨S,size,fun x hx => ⟨realization D h k n _ f x (t x hx).1,
    realization D h k n _ f x (t x hx).2⟩⟩

def high : ℕ := 3518810501581751276887196528
def actual (h k : ℕ) := fieldX (h+k) (3*grid 0) (grid 0 - 5)
def Claim (h k n : ℕ) := Inputs (actual h k) → Low (h+k+22) h k (route (h+k)) (actual h k) → Both (h+k+22) h k n (route (h+k)) (actual h k)

lemma assembly (h k n : ℕ) (g : R92.Guarantee (h+k+22) n) : Claim h k n := by
  intro P l
  exact link (h+k+22) h k n (route (h+k)) _ g (moment _ _ _ (peel P)).le l

lemma depths : high+408+2 = grid 0 ∧ high+408+22 = D₀ := by decide

theorem conditioned : Claim high 408 steps :=
  assembly high 408 steps (by rw [depths.2]; exact R92.joint)
#print axioms conditioned
end R93
