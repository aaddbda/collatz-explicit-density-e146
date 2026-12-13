import Draw95
open R93 R91
namespace R95

def Second (h k : ℕ) := avg (fun x => actual h k x ^ 2) < 84000^2

theorem secondMoment : Second high 408 := result _ _ depths.1

def Remaining (h k n : ℕ) :=
  Low (h+k+22) h k (route (h+k)) (actual h k) →
    Both (h+k+22) h k n (route (h+k)) (actual h k)

lemma finish (h k n : ℕ) (g : R92.Guarantee (h+k+22) n) (s : Second h k) :
    Remaining h k n := fun l => link _ _ _ _ _ _ g (le_of_lt s) l

theorem onlyLow : Remaining high 408 steps :=
  finish high 408 steps (by rw [depths.2]; exact R92.joint) secondMoment
#print axioms secondMoment
#print axioms onlyLow
