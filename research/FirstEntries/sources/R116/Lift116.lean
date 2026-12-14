module
public import Level.Count.Tree.Range
public import Level.Five.Sweep
@[expose] public section
namespace R116
open Finset CollatzLocal.Narrow
open scoped Classical
set_option maxHeartbeats 1600000
variable {M L D : ℕ} {F : Finset ℕ}

private theorem expand (A : Finset ℕ) (small : ∀ i ∈ A, i < M)
    (prec : 3*(M*L) = D) (hm : 0 < M) (_hl : 0 < L) :
    ∃ S : Finset (ZMod D), S.card = A.card*L ∧
      ∀ x : ℕ, (x : ZMod D) ∈ S → ∃ i ∈ A, 1+3*i ≡ x [MOD 3*M] := by
  have : NeZero D := ⟨by rw [←prec]; positivity⟩
  let f (p : ℕ × ℕ) := 1+3*(p.1+M*p.2)
  let g (p : ℕ × ℕ) := (f p : ZMod D)
  have val (p : ℕ × ℕ) (hp : p ∈ A ×ˢ range L) : (g p).val = f p := by
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    have h := Nat.mul_le_mul_left M (mem_range.mp hj)
    rw [Nat.mul_succ] at h
    have := small _ hi
    unfold g f
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  refine ⟨(A ×ˢ range L).image g,?_,?_⟩
  · rw [card_image_of_injOn,card_product,card_range]
    intro p hp q hq e
    have eq : f p = f q := by rw [←val p hp,←val q hq,e]
    unfold f at eq
    have e' : p.1+M*p.2 = q.1+M*q.2 := by omega
    have i := small _ (mem_product.mp hp).1
    have j := small _ (mem_product.mp hq).1
    have ie := congrArg (· % M) e'
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt i,Nat.mod_eq_of_lt j] at ie
    exact Prod.ext ie (Nat.eq_of_mul_eq_mul_left hm (by omega))
  · intro x hx
    obtain ⟨p,hp,he⟩ := mem_image.mp hx
    refine ⟨p.1,(mem_product.mp hp).1,?_⟩
    have h : f p ≡ x [MOD D] := by
      change f p % D = x % D
      rw [← ZMod.val_natCast,← ZMod.val_natCast]
      exact congrArg ZMod.val he
    have hd : 3*M ∣ D := ⟨L,by rw [prec.symm, mul_assoc]⟩
    refine Nat.ModEq.trans ?_ (h.of_dvd hd)
    unfold f Nat.ModEq
    rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem allowance {a b m : ℕ} (total : a+b=M) (small : b*2^398 ≤ M)
    (h : 16*2^m ≤ 15*(M*L)) :
    2*(M*L)+2^30*2^m ≤ 2^30*(a*L) := by
  have hb : b*32 ≤ M := (Nat.mul_le_mul_left b
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 398))).trans small
  have e := congrArg (· * L) total
  rw [Nat.add_mul] at e
  have r := Nat.mul_le_mul_right L hb
  rw [Nat.mul_comm b, Nat.mul_assoc] at r
  norm_num only [show (2:ℕ)^30=1073741824 by decide]
  omega

theorem labels {q : ℕ} (hq : q = 99652) (loss : bad F 2400 2402 313304 1 * 2^398 ≤ 3^4801) :
    ∃ S : Finset (ZMod (3^q)), 2*Route.P q+2^30*2^157943 ≤ 2^30*S.card ∧
      ∀ x : ℕ, (x : ZMod (3^q)) ∈ S → Routed F 2400 2402 313304 x := by
  let A := (range (3^4801)).filter (fun i => Routed F 2400 2402 313304 (1+3*i))
  have total : A.card + bad F 2400 2402 313304 1 = 3^4801 :=
    (card_filter_add_card_filter_not (s := range (3^4801))
      (fun i => Routed F 2400 2402 313304 (1+3*i))).trans (card_range _)
  have e : 3^4801*3^94850 = Route.P q := by rw [hq,←pow_add]; rfl
  have prec : 3*(3^4801*3^94850) = 3^q := by rw [hq,←pow_add,←pow_succ']
  obtain ⟨S,hs,hx⟩ := expand A (fun _ hi => mem_range.mp (mem_filter.mp hi).1)
    prec (by positivity) (by positivity)
  refine ⟨S,?_,?_⟩
  · rw [hs,←e]
    exact allowance total loss (by decide +kernel)
  · intro x h
    obtain ⟨i,hi,he⟩ := hx x h
    have z : (3:ℕ)*3^4801 = 3^(2400+2402) := by rw [←pow_succ']
    rw [z] at he
    exact (mem_filter.mp hi).2.congr he

#print axioms labels
end R116
end
