import Finish99
open R91 R93 R96 R99
noncomputable section
namespace Audit99

-- Verify the public claims directly against the original R93 objects.
def shared (D h k n : ℕ) (K : Branch → Kernel (X D) (X (h+k))) :=
  ∃ S : Finset (X (D+2*n)), 9999*(3:ℕ)^(D+2*n) < 10000*S.card ∧
    ∀ x ∈ S, ∀ b : Branch, ∃ (y : X D) (z : X (h+k)),
      R92.reaches D n x y ∧ (K b).path y z ∧ 43/500 < actual h k z

lemma unpack {D h k n : ℕ} {K : Branch → Kernel (X D) (X (h+k))}
    (a : Both D h k n K (actual h k)) : shared D h k n K := by
  obtain ⟨S,size,hits⟩ := a
  refine ⟨S,size,fun x hx b => ?_⟩
  cases b with
  | first2 => exact (hits x hx).1
  | first4 => exact (hits x hx).2

theorem joint : shared (high+408+22) high 408 steps (route (high+408)) :=
  unpack done99

theorem height : high+408+22+2*steps = 2^167 := by rw [depths.2,endDepth]

def uniform (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k))) :=
  ∀ b x, (521:ℝ)/1000 ≤ (K b).run (proj (splitD h k) (actual h k)) x

theorem projected : uniform (high+408+22) high 408 (route (high+408)) := boost99
#print axioms joint
#print axioms height
#print axioms projected
#print shared
#print uniform
