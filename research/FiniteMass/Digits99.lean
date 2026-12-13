import Finish98
open R98 ZMod Finset
noncomputable section
namespace R99
variable {s : ℕ}
def red (s : ℕ) : G (s+1) →+* G s := ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ s)) _
lemma redVal (x : G (s+1)) : red s x = (x.val:G s) := by
  rw [← map_natCast (red s),natCast_zmod_val]

lemma descend (x : G (s+1)) : red (s+1) (exp4 (s+1) x) = exp4 s (red s x) := by
  rw [redVal x,expNat]
  unfold exp4
  simp only [map_pow,map_ofNat]

lemma compatF (p : Param) (x : G (s+1)) : red s (p.F (s+1) x) = p.F s (red s x) := by
  apply expInj
  rw [← descend,redVal x,← natCast_zmod_val x,Param.logNat]
  simp only [natCast_zmod_val, map_natCast]
  rw [Param.logNat]

lemma childVal (v : G s) : (child v).val = 1+3*v.val := by
  have a : child v = ↑(1+3*v.val:ℕ) := by unfold child; push_cast; rfl
  rw [a,val_natCast_of_lt]
  have := v.val_lt
  rw [pow_succ 3 s]
  omega

lemma childInj : Function.Injective (@child s) := by
  intro x y h
  have a := congrArg ZMod.val h
  rw [childVal,childVal] at a
  apply ZMod.val_injective
  omega

lemma childOf (x : G (s+1)) (h : x.val%3=1) :
    x = child (↑(x.val/3):G s) := by
  have t : x.val < 3^s*3 := lt_of_lt_of_eq x.val_lt (pow_succ _ _)
  apply ZMod.val_injective
  rw [childVal,val_natCast_of_lt (by omega : x.val/3 < 3^s)]
  omega

lemma childRed (x : G (s+1)) : red (s+1) (child x) = child (red s x) := by
  rw [redVal (child x),childVal,child]
  push_cast
  rw [lift3 s x.val (red s x).val (by rw [natCast_zmod_val,redVal x])]

lemma remRed (x : G (s+2)) : (red (s+1) x).val%3 = x.val%3 := by
  rw [redVal,val_natCast,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

def gate (f : G s → ℂ) (x : G (s+1)) :=
  if x.val%3=1 then 3*f (later.F s ↑(x.val/3)) else 0

lemma onChild (f : G s → ℂ) (v : G s) : gate f (child v) = 3*f (later.F s v) := by
  unfold gate
  rw [childVal,ite_eq_left (by omega),show (1+3*v.val)/3=v.val by omega,natCast_zmod_val]

lemma gateRed (f : G s → ℂ) (x : G (s+2)) :
    gate (fun y => f (red s y)) x = gate f (red (s+1) x) := by
  by_cases h : x.val%3=1
  · obtain ⟨v,rfl⟩ : ∃ v, x = child v := ⟨_,childOf x h⟩
    rw [childRed,onChild,onChild,compatF]
  · simp [gate,remRed,h]

lemma asSum (f : G s → ℂ) (x : G (s+1)) :
    gate f x = 3*∑ v, if x=child v then f (later.F s v) else 0 := by
  by_cases h : x.val%3=1
  · obtain ⟨v,rfl⟩ : ∃ v, x = child v := ⟨_,childOf x h⟩
    simp [onChild,childInj.eq_iff]
  · have a (v : G s) : x ≠ child v := by intro e; rw [e,childVal] at h; omega
    simp [gate,h,a]
