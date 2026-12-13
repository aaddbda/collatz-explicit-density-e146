import Rotation
import Transfer93
open R91
noncomputable section
namespace R93
lemma splitVal (h k : ℕ) (u : X (h+k)) :
    u.val = (splitD h k u).1.val + 3^k*(splitD h k u).2.val := by
  let p := finProdFinEquiv.symm (finCongr (pow_add 3 h k) ((ZMod.finEquiv _).symm u))
  have e := finProdFinEquiv_apply_val p
  unfold p at e
  rw [Equiv.apply_symm_apply] at e
  change ((ZMod.finEquiv _).symm u).val = p.2.val + 3^k*p.1.val at e
  change u.val = p.2.val + 3^k*((ZMod.finEquiv _) p.1).val
  rw [valFin, ← e, ← valFin, RingEquiv.apply_symm_apply]

lemma actualDigit {q : ℕ} (P : Turn q) (r z t e s : ℕ) (b : Fin q) :
    (4^(s+b.val)*(1+3*(t+2^e*(r+q*z))))%(3*q)=4 ↔ s+b.val = j P (t+2^e*r) s := by
  have a : 4^(s+b.val)*(1+3*(t+2^e*(r+q*z))) =
      4^(s+b.val)*(1+3*(t+2^e*r)) + (3*q)*(4^(s+b.val)*2^e*z) := by ring
  rw [a, Nat.add_mul_mod_self_left, (pick q _ s P.allowed).choose_spec]
  simp [j,Fin.ext_iff]

lemma affineVal (h a b : ℕ) (x : X h) :
    affine h a b x = ((2^a*x.val+b : ℕ) : X h) := by
  change (↑(2^a:ℕ) : X h)*x+b = _
  simp

def anchorK (h m : ℕ) : Kernel (X (h+2)) (X h) :=
  layer h 2 (fun (w : Fin (m+1) × Fin (m+1)) r =>
    affine h (anchorExp r (w.1.val+w.2.val)) (anchorLow r (w.1.val+w.2.val)))

def rotateK {q : ℕ} [NeZero q] (P : Turn q) (h e t m : ℕ) :
    Kernel (X (h+P.k)) (X h) :=
  layer h P.k (fun (w : Fin (m+1) × Fin (q*(m+1))) r =>
    let y := t+2^e*r.val
    let s := q*w.1.val+w.2.val
    affine h (2*j P y s+e) (out P y s))

-- A coordinate v denotes an allowed y = 1+9v at the anchor,
-- and y = 1+3v after every nonterminal conditioning.
inductive Branch | first2 | first4
def fstE : Branch → ℕ | .first2 => 4 | .first4 => 5
def fstT : Branch → ℕ | .first2 => 1 | .first4 => 3

lemma firstPair (v : ℕ) (b : Branch) :
    ∃ w : ℕ, 3*w+1 = 2^(if b matches .first2 then 2 else 4)*(1+9*v) ∧
      3*(fstT b+2^fstE b*v)+1 = 2^(if b matches .first2 then 2 else 1)*w := by
  cases b with
  | first2 => exact ⟨1+12*v,by norm_num [fstT,fstE]; ring,by norm_num [fstT,fstE]; ring⟩
  | first4 => exact ⟨5+48*v,by norm_num [fstT,fstE]; ring,by norm_num [fstT,fstE]; ring⟩

def repeatK (h m : ℕ) : (n : ℕ) → Kernel (X (h+n)) (X h)
  | 0 => sample (fun (_ : Unit) x => x) (fun _ _ => rfl)
  | n+1 => combine (rotateK one (h+n) 2 1 m) (repeatK h m n)

-- Each m stores the predecessor of the number of complete digit blocks.
def I0 := 5*3^212-1
def J0 := 17*3^212-1
def M0 := 3^213-1

theorem widths : I0+1=5*3^215/27 ∧ 3*(J0+1)=17*3^215/9 ∧ 9*(M0+1)=3^215 := by decide

def route (h : ℕ) (b : Branch) : Kernel (X (h+22)) (X h) :=
  combine (anchorK (h+20) I0)
    (combine (rotateK one (h+19) (fstE b) (fstT b) J0)
      (combine (repeatK (h+2) J0 17) (rotateK two h 2 1 M0)))

def residual (h k : ℕ) (b : Branch) (f : X (h+k) → ℝ) :=
  tailF (route (h+k) b) (splitD h k) f

theorem routeTransfer (h k : ℕ) (b : Branch) (f : X (h+k) → ℝ) :
    mean (h+k+22) (residual h k b f) = 0 ∧
    variance (h+k+22) (residual h k b f) ≤ avg (fun x => f x ^ 2) :=
  transfer (route (h+k) b) (splitD h k) f

#print axioms routeTransfer
end R93
