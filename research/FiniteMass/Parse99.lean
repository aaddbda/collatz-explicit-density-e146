import Block99
open R98 Finset ZMod
open scoped FourierTransform Classical
noncomputable section
namespace R99
variable {s : ℕ}

def up (x : G s) : G (s+1) := 3*(x.val:G (s+1))
lemma upInj : Function.Injective (@up s) := by
  intro x y h
  apply childInj
  exact congrArg (fun z => 1+z) h

lemma upSet (s : ℕ) :
    (univ.image (@up s)) = univ.filter (fun x : G (s+1) => ¬ IsUnit x) := by
  ext x
  simp only [mem_image,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨v,rfl⟩ hu
    apply topNe s
    apply hu.mul_right_eq_zero.mp
    unfold up
    rw [mul_right_comm, mul_comm (3:G (s+1)),kill,zero_mul]
  · intro h
    have d : 3 ∣ x.val := by
      by_contra a
      apply h
      have t : IsUnit (x.val:G (s+1)) := by
        rw [isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega),Nat.coprime_comm,
          Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
        exact a
      rwa [natCast_zmod_val] at t
    obtain ⟨v,e⟩ := d
    refine ⟨v,?_⟩
    rw [up,lift3 s _ v (natCast_zmod_val _),← Nat.cast_ofNat (R:=G (s+1)) (n:=3),
      ← Nat.cast_mul,← e,natCast_zmod_val]

def total (p : G s → ℂ) := ∑ l, ‖freq p l‖^2
lemma splitEnergy (p : G (s+1) → ℂ) :
    total p = band p + ∑ l : G s, ‖freq p (up l)‖^2 := by
  unfold total band
  rw [← sum_filter,← sum_image (f:=fun l => ‖freq p l‖^2) upInj.injOn,upSet]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma projectFreq (p : Param) (I J n k m : ℕ) (l : G (k+1)) :
    freq (law p I J n (k+1) m) (up l) = freq (law p I J n k m) l := by
  have e := project p I J n k m (fun x => stdAddChar (x*l))
  unfold freq
  simp_rw [mul_comm (up l),mul_comm l]
  unfold obs at e
  simp_rw [mul_comm (law _ _ _ _ _ _ _)] at e
  simp_rw [redVal,show ∀ x : G (k+2), stdAddChar ((x.val:G (k+1))*l) = stdAddChar (x*up l) from
    fun x => compat x l] at e
  exact e

lemma bottom (p : G 1 → ℂ) (h : obs p (fun _ => 1)=1) :
    total p = band p + 1 := by
  rw [splitEnergy]
  have a : ∀ x : G 0, up x = 0 := by
    intro x
    have e := x.val_lt
    change x.val < 1 at e
    simp [up,show x.val=0 by omega]
  simp only [obs,mul_one] at h
  simp [a,freq,h,ZMod.card]

lemma partialEnergy (p : Param) (I J n k m : ℕ) (hi : 0<I) (hj : 0<J) (hm : 0<m) :
    total (law p I (3*J) n k m) =
    (∑ j ∈ range (k+1), band (law p I (3*J) n j m)) + 1 := by
  induction k with
  | zero => simpa using bottom _ (mass p I J n 0 m hi hj hm)
  | succ k ih =>
    rw [splitEnergy]
    simp_rw [projectFreq]
    rw [sum_range_succ _ (k+1)]
    unfold total at ih
    rw [ih]
    ring

lemma parse (p : G s → ℂ) : total p = (3:ℝ)^s * ∑ x, ‖p x‖^2 := by
  have t (k : G s) : freq p k = 𝓕 p (-k) := by
    simp only [freq,dft_apply,smul_eq_mul,mul_neg,neg_neg]
    simp [mul_comm]
  unfold total
  simp_rw [t]
  refine (Equiv.sum_comp (Equiv.neg (G s)) (fun k => ‖𝓕 p k‖^2)).trans ?_
  rw [R91.energy]
  push_cast
  rfl

lemma centered (p : G s → ℂ) (h : obs p (fun _ => 1)=1) :
    ∑ x, ‖(3:ℂ)^s*p x-1‖^2 = (3:ℝ)^s * (total p - 1) := by
  simp only [obs,mul_one] at h
  have a (x : G s) : ‖(3:ℂ)^s*p x-1‖^2 =
      ((3:ℝ)^s)^2*‖p x‖^2 + 1 - 2*((3:ℝ)^s*(p x).re) := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,norm_mul,norm_pow,mul_pow]
    simp [← Complex.ofReal_ofNat,← Complex.ofReal_pow]
  simp_rw [a]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Complex.re_sum,h,parse]
  simp [ZMod.card]
  ring
#print axioms centered
