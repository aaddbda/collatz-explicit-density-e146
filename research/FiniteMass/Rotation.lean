import FiniteAvg
open R91
noncomputable section
namespace R93

lemma mod4 (j : ℕ) : 4^j % 3 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ, Nat.mul_mod, ih]

lemma chooseDigit (q w : ℕ) (hq : q = 3 ∨ q = 9) (hw : w%3=1) :
    ∃ b : Fin q, ∀ i : Fin q, (4^i.val*w)%(3*q) = 4 ↔ i=b := by
  rcases hq with rfl|rfl
  · have h : ∀ v : Fin 9, v.val%3=1 → ∃ b : Fin 3, ∀ i : Fin 3,
        (4^i.val*v.val)%9 = 4 ↔ i=b := by decide
    obtain ⟨b,t⟩ := h ⟨w%9,by omega⟩ (by simp; omega)
    refine ⟨b, fun i => ?_⟩
    specialize t i
    change (4^i.val*(w%9))%9 = 4 ↔ i=b at t
    rw [Nat.mul_mod, Nat.mod_mod] at t
    rw [Nat.mul_mod]
    exact t
  · have h : ∀ v : Fin 27, v.val%3=1 → ∃ b : Fin 9, ∀ i : Fin 9,
        (4^i.val*v.val)%27 = 4 ↔ i=b := by decide
    obtain ⟨b,t⟩ := h ⟨w%27,by omega⟩ (by simp; omega)
    refine ⟨b, fun i => ?_⟩
    specialize t i
    change (4^i.val*(w%27))%27 = 4 ↔ i=b at t
    rw [Nat.mul_mod, Nat.mod_mod] at t
    rw [Nat.mul_mod]
    exact t

structure Turn (q : ℕ) where
  k : ℕ
  width : 3^k = q
  allowed : q = 3 ∨ q = 9

def one : Turn 3 := ⟨1,rfl,Or.inl rfl⟩
def two : Turn 9 := ⟨2,rfl,Or.inr rfl⟩

lemma pick (q y s : ℕ) (hq : q = 3 ∨ q = 9) :
    ∃ b : Fin q, ∀ i : Fin q, (4^(s+i.val)*(1+3*y))%(3*q)=4 ↔ i=b := by
  have h : 4^s*(1+3*y)%3=1 := by rw [Nat.mul_mod, mod4]; omega
  obtain ⟨b,t⟩ := chooseDigit q _ hq h
  refine ⟨b,fun i => ?_⟩
  rw [pow_add, mul_comm (4^s), mul_assoc]
  exact t i

variable {q : ℕ}
def j (P : Turn q) (y s : ℕ) := s + (pick q y s P.allowed).choose.val
def out (P : Turn q) (y s : ℕ) := (4^(j P y s)*(1+3*y))/(3*q)

lemma rotation (P : Turn q) (y s : ℕ) :
    4^(j P y s)*(1+3*y) = 4+3*q*out P y s := by
  have h : 4^(j P y s)*(1+3*y)%(3*q)=4 :=
    ((pick q y s P.allowed).choose_spec _).mpr rfl
  unfold out
  exact (Nat.mod_add_div _ _).symm.trans (by rw [h])

lemma rotatedHigh (P : Turn q) (e r t s z : ℕ) :
    let y := t+2^e*r
    4^(j P y s)*(1+3*(t+2^e*(r+q*z))) =
      4+3*q*(out P y s + 2^(2*j P y s+e)*z) := by
  dsimp only
  rw [pow_add 2, pow_mul, show (2:ℕ)^2=4 by decide]
  have h := rotation P (t+2^e*r) s
  generalize 4^j P (t+2^e*r) s = a at *
  nlinarith only [h]

lemma anchorChoice : ∀ r : Fin 9, ∃ a : Fin 9, (4^(a.val+1)*(1+3*r.val))%27=4 := by decide
def anchorExp (r : Fin 9) (i : ℕ) := 2*((anchorChoice r).choose.val+1)+18*i
def anchorLow (r : Fin 9) (i : ℕ) := 2^anchorExp r i*(1+3*r.val)/27

lemma anchor (r : Fin 9) (i z : ℕ) :
    2^anchorExp r i*(1+3*(r.val+9*z)) =
      4+27*(anchorLow r i+2^anchorExp r i*z) := by
  have a : 2^anchorExp r i*(1+3*r.val)%27=4 := by
    unfold anchorExp
    rw [pow_add, pow_mul, pow_mul, show (2:ℕ)^2=4 by decide]
    have b : (2^18)^i % 27 = 1 := by
      induction i with
      | zero => decide
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; decide
    have h := (anchorChoice r).choose_spec
    rw [Nat.mul_mod] at h
    rw [Nat.mul_mod, Nat.mul_mod _ ((2^18)^i), b, mul_one, Nat.mod_mod]
    exact h
  have t := Nat.mod_add_div (2^anchorExp r i*(1+3*r.val)) 27
  rw [a] at t
  unfold anchorLow
  nlinarith only [t]
end R93
