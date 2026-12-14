module
public import Receiver116
public import Lift116
public import Transfer116
@[expose] public section
namespace R116
open Finset CollatzLocal.Five CollatzLocal.Narrow FourRoute CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1800000
variable {u v N : ℕ} {F : Finset ℕ}

theorem entries {q : ℕ} (hq : q = 99652) (hv : 0 < v) (h3 : ¬3 ∣ v)
    (loss : bad F 2400 2402 313304 1 * 2^398 ≤ 3^4801) :
    ∃ A : Finset ℕ, 2^157943 ≤ A.card ∧ ∀ x ∈ A,
      Trace v x 5791673 3752023969 ∧ Routed F 2400 2402 313304 x := by
  classical
  obtain ⟨S,hb,good⟩ := labels hq loss
  let R := fun a : ZMod (3^q) => ∃ x : ℕ, Trace v x 5791673 3752023969 ∧ (x : ZMod (3^q)) = a
  have hit (U : Finset (ZMod (3^q))) (hU : 2*Route.P q ≤ 2^30*U.card) : ∃ a ∈ U, R a := by
    obtain ⟨x,hx,_,h⟩ := route_to_set hq U hU hv h3
    exact ⟨_,h,x,hx,rfl⟩
  have count := SynchronizedPaths.many S R _ _ _ hit hb
  have obtainX : ∀ a ∈ S.filter R, R a := fun _ ha => (mem_filter.mp ha).2
  unfold R at obtainX
  choose! f hf using obtainX
  refine ⟨(S.filter R).image f,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact count.le
    intro a ha b hb' e
    exact (hf a ha).2.symm.trans ((congrArg (fun x : ℕ => (x : ZMod (3^q))) e).trans (hf b hb').2)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact ⟨(hf a ha).1, good _ (by rw [(hf a ha).2]; exact (mem_filter.mp ha).1)⟩

private theorem cancel {b k r l z : ℕ} (hc : k+b=l+r)
    (h : 2^l*N ≤ 2^k*(2^b*u)*z) : N ≤ 2^r*u*z := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^l)
  rw [←mul_assoc,←pow_add,hc,pow_add,mul_assoc,mul_assoc] at h
  rwa [mul_assoc _ u z]

theorem fromProfile (loss : bad F 2400 2402 313304 1 * 2^398 ≤ 3^4801)
    (offers : ∀ y ∈ F, Offers y) (h3 : ¬3 ∣ u) (hN : 2^3743553810*u ≤ N) :
    N ≤ 2^3742996211*u*(band u N).card := by
  classical
  have hu : 0 < u := Nat.pos_of_ne_zero (fun e => h3 (e ▸ dvd_zero _))
  obtain ⟨v,d,a,p,hd,ha,hs,hv⟩ := anchor hu h3
  obtain ⟨A,hA,good⟩ := entries rfl p.pos hv loss
  have fam := fun x hx => family hu p hd ha hs hN offers (good x hx).1 (good x hx).2
  choose! B c using fam
  have sn : ∀ i : ℕ, 0 < i → tmap^[i] v ≠ v := fun i hi e => hs ⟨i,hi,e⟩
  have sum := SynchronizedPaths.sum_bound tmap sn A (band u N) B 3752023969 N
    (2^266*(2^3743153888*u)) (fun x hx => trace_leads (good x hx).1)
    (fun x hx => (c x hx).2.1) (fun x hx => (c x hx).2.2) (fun x hx => (c x hx).1)
  exact cancel (b := 3743153888) (k := 266) (l := 157943) (by decide)
    ((Nat.mul_le_mul_right N hA).trans sum)

#print axioms entries
#print axioms fromProfile
end R116
end
