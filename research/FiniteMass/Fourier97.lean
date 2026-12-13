import Spectrum
open Finset ZMod AddChar
open scoped ComplexConjugate
noncomputable section
namespace R97
variable {N : ℕ} [NeZero N]
def wave (f : ZMod N → ZMod N) := ∑ v, stdAddChar (f v)
def diff (f : ZMod N → ZMod N) (j v : ZMod N) := f (v+j) - f v

lemma cancel (f : ZMod N → ZMod N) (t c : ZMod N) (hc : c ≠ 0)
    (ht : ∀ v, diff f t v = c) : wave f = 0 := by
  have a : wave f = wave f * stdAddChar c := by
    unfold wave
    rw [sum_mul]
    refine (Equiv.sum_comp (Equiv.addRight t) (fun v => stdAddChar (f v))).symm.trans ?_
    apply sum_congr rfl
    intro v _
    rw [← map_add_eq_mul]
    change stdAddChar (f (v+t)) = _
    have := ht v
    unfold diff at this
    rw [sub_eq_iff_eq_add.mp this,add_comm c]
  have b : stdAddChar c ≠ 1 := fun h => hc (injective_stdAddChar (by simpa using h : stdAddChar c = stdAddChar 0))
  exact (mul_eq_zero.mp (show wave f * (stdAddChar c-1) = 0 by rw [mul_sub,mul_one,← a,sub_self])).resolve_right (sub_ne_zero.mpr b)

lemma corr (f : ZMod N → ZMod N) :
    (↑(‖wave f‖^2 : ℝ) : ℂ) = ∑ j, wave (diff f j) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  unfold wave diff
  rw [map_sum,mul_sum,sum_comm (f := fun j v => stdAddChar (f (v+j)-f v))]
  apply sum_congr rfl
  intro v _
  rw [sum_mul]
  refine (Equiv.sum_comp (Equiv.addLeft v) (fun u => stdAddChar (f u) * conj (stdAddChar (f v)))).symm.trans ?_
  simp only [Equiv.coe_addLeft,sub_eq_add_neg,map_add_eq_mul,map_neg_eq_conj]

def Curved (F : ZMod N → ZMod N) (r A : ZMod N) : Prop :=
  (∀ v, diff F r v = A*r) ∧
  ∀ j ∉ ({0,r,r+r} : Finset (ZMod N)), ∃ t c, c ≠ 0 ∧ ∀ v, diff (diff F j) t v = c

theorem flat (F : ZMod N → ZMod N) (r A b l : ZMod N) (h : Curved F r A)
    (hr : r ≠ 0) (hr2 : r+r ≠ 0) (hb : IsUnit b) :
    ‖wave (fun v => b*F v-l*v)‖^2 = if (b*A-l)*r = 0 then 3*(N:ℝ) else 0 := by
  let f := fun v => b*F v-l*v
  have shift (v : ZMod N) : diff f r v = (b*A-l)*r := by
    have e := h.1 v
    unfold diff at *
    unfold f
    rw [sub_eq_iff_eq_add.mp e]
    ring
  split
  next hz =>
    have e (v) : f (v+r) = f v := sub_eq_zero.mp ((shift v).trans hz)
    have a : (∑ j, wave (diff f j)) = ∑ j ∈ ({0,r,r+r} : Finset (ZMod N)), wave (diff f j) := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      obtain ⟨t,c,hc,u⟩ := h.2 j hj
      apply cancel _ t (b*c) (fun he => hc (hb.mul_right_eq_zero.mp he))
      intro v
      rw [← u v]
      unfold diff f
      ring
    apply Complex.ofReal_injective
    rw [corr f,a]
    have q : r ≠ r+r := by simpa using hr
    rw [sum_insert (by simp [hr.symm,hr2.symm]),sum_insert (by simp [q]),sum_singleton]
    simp [wave,diff,← add_assoc,e,ZMod.card]
    ring
  next hz =>
    rw [cancel f r _ hz shift,norm_zero,zero_pow (by decide : 2 ≠ 0)]

lemma orth (z c : ZMod N) (hz : z ≠ 0) :
    (∑ l : ZMod N, stdAddChar (l*z+c)) = 0 := by
  exact cancel (fun l => l*z+c) 1 z hz (fun v => by unfold diff; ring)

lemma comb (x : ZMod N) (hx : 3*x = 0) :
    1 + stdAddChar x + stdAddChar (x+x) = if x = 0 then 3 else 0 := by
  split
  next e => simp [e]; norm_num
  next ne =>
    have a : stdAddChar x ≠ 1 := fun h => ne (injective_stdAddChar (by simpa using h : stdAddChar x = stdAddChar 0))
    have t : stdAddChar x ^ 3 = 1 := by
      rw [show stdAddChar x ^3 = stdAddChar (x+x+x) by simp only [map_add_eq_mul]; ring,
        show x+x+x = 0 by linear_combination hx,map_zero_eq_one]
    rw [map_add_eq_mul]
    apply (mul_eq_zero.mp (show (1 + stdAddChar x + stdAddChar x * stdAddChar x) * (stdAddChar x-1) = 0 by linear_combination t)).resolve_right (sub_ne_zero.mpr a)

lemma diagonal (r c : ZMod N) (hr : 3*r = 0) (non : r ≠ 0) (i j : ℕ)
    (hi : 3*i < N) (hj : 3*j < N) :
    (∑ l : ZMod N, if (c-l)*r = 0 then (3:ℂ)*stdAddChar (l*(i-j : ZMod N)) else 0) =
      if i=j then (N:ℂ) else 0 := by
  let d : ZMod N := i-j
  have step (l : ZMod N) :
      (if (c-l)*r = 0 then (3:ℂ)*stdAddChar (l*d) else 0) =
        stdAddChar (l*d) + stdAddChar (l*(d-r)+c*r) + stdAddChar (l*(d-(r+r))+c*(r+r)) := by
    have h := comb ((c-l)*r) (by rw [mul_left_comm,hr,mul_zero])
    rw [show l*(d-r)+c*r = (c-l)*r+l*d by ring,
      show l*(d-(r+r))+c*(r+r) = (c-l)*r+(c-l)*r+l*d by ring,
      map_add_eq_mul,map_add_eq_mul _ (_+_) (l*d),← one_add_mul,← add_mul _ _ (stdAddChar (l*d)),h]
    split <;> simp
  change (∑ l : ZMod N, if (c-l)*r = 0 then (3:ℂ)*stdAddChar (l*d) else 0) = _
  simp_rw [step]
  rw [sum_add_distrib,sum_add_distrib]
  have inj (hd : 3*d = 0) : i=j := by
    have h : ((↑(3*i:ℕ)):ZMod N) = ↑(3*j:ℕ) := by
      push_cast
      exact sub_eq_zero.mp (by rw [← mul_sub]; exact hd)
    have t := congrArg ZMod.val h
    rw [val_natCast_of_lt hi,val_natCast_of_lt hj] at t
    omega
  by_cases e : i=j
  · subst j
    have non2 : r+r ≠ 0 := by intro h; apply non; linear_combination hr - h
    rw [orth _ _ (by simpa [d] using non), orth _ _ (by simpa only [d,sub_self,zero_sub,neg_ne_zero] using non2)]
    simp [d,ZMod.card]
  · have a : d ≠ 0 := fun h => e (inj (by rw [h,mul_zero]))
    have b : d-r ≠ 0 := fun h => e (inj (by rw [sub_eq_zero.mp h,hr]))
    have g : d-(r+r) ≠ 0 := fun h => e (inj (by rw [sub_eq_zero.mp h,mul_add,hr,add_zero]))
    rw [orth _ _ b,orth _ _ g,ite_eq_right e]
    simpa using orth d 0 a

def boxSum (m : ℕ) (l : ZMod N) := ∑ i ∈ range m, stdAddChar (l*(i:ZMod N))

theorem boxEnergy (r c : ZMod N) (hr : 3*r = 0) (non : r ≠ 0)
    (m : ℕ) (hm : 3*m ≤ N) :
    3 * (∑ l : ZMod N, if (c-l)*r = 0 then ‖boxSum m l‖^2 else 0) = (m:ℝ)*N := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,Complex.ofReal_sum,
    apply_ite Complex.ofReal,Complex.ofReal_zero,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  rw [mul_sum]
  have expand (l : ZMod N) :
      3*(if (c-l)*r = 0 then boxSum m l * conj (boxSum m l) else 0) =
        ∑ i ∈ range m, ∑ j ∈ range m, if (c-l)*r = 0 then (3:ℂ)*stdAddChar (l*(i-j : ZMod N)) else 0 := by
    split
    next h =>
      simp only [boxSum,map_sum,sum_mul_sum]
      simp only [mul_sum,mul_add,mul_neg,sub_eq_add_neg,
        map_add_eq_mul,map_neg_eq_conj]
    next => simp
  simp_rw [expand]
  rw [sum_comm]
  trans ∑ _i ∈ range m, (N:ℂ)
  · apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    have a := mem_range.mp hi
    trans ∑ j ∈ range m, if i=j then (N:ℂ) else 0
    · exact sum_congr rfl fun j hj => diagonal r c hr non i j (by omega) (by have := mem_range.mp hj; omega)
    · simp [hi]
  · simp
#print axioms flat
#print axioms boxEnergy

def tri (m : ℕ) (l : ZMod N) := (boxSum m l / (m:ℂ))^2
def coeff (F : ZMod N → ZMod N) (b l : ZMod N) :=
  wave (fun v => b*F v-l*v) / (N:ℂ)

theorem oneLayer (F : ZMod N → ZMod N) (r A b : ZMod N) (h : Curved F r A)
    (hr : r ≠ 0) (hr3 : 3*r = 0) (hb : IsUnit b)
    (m : ℕ) (hm : 3*m ≤ N) (pos : 0 < m) :
    ∑ l, ‖coeff F b l * tri m l‖ = Real.sqrt (3/(N:ℝ)) * (N/(3*(m:ℝ))) := by
  have hr2 : r+r ≠ 0 := by intro e; apply hr; linear_combination hr3 - e
  have p : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have q : (0:ℝ) < m := by exact_mod_cast pos
  have a (l : ZMod N) :
      ‖coeff F b l * tri m l‖ =
      Real.sqrt (3/(N:ℝ)) / m^2 * (if (b*A-l)*r = 0 then ‖boxSum m l‖^2 else 0) := by
    have u : ‖coeff F b l‖^2 = if (b*A-l)*r = 0 then 3/(N:ℝ) else 0 := by
      rw [coeff,norm_div,Complex.norm_natCast,div_pow,flat F r A b l h hr hr2 hb]
      split
      · field_simp
      · simp
    have t := congrArg Real.sqrt u
    rw [Real.sqrt_sq (norm_nonneg _)] at t
    rw [norm_mul,t,tri,norm_pow,norm_div,Complex.norm_natCast,div_pow]
    split <;> simp
    ring
  simp_rw [a]
  rw [← mul_sum]
  have v := boxEnergy r (b*A) hr3 hr m hm
  rw [show (∑ l : ZMod N, if (b*A-l)*r = 0 then ‖boxSum m l‖^2 else 0) = (m:ℝ)*N/3 by linarith only [v]]
  field_simp
#print axioms oneLayer

theorem invert (F : ZMod N → ZMod N) (b x : ZMod N) :
    stdAddChar (b*F x) = ∑ l, coeff F b l * stdAddChar (l*x) := by
  have q : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [coeff,wave,div_mul_eq_mul_div,← sum_div,sum_mul,← map_add_eq_mul]
  rw [sum_comm, sum_eq_single x]
  · simp [q,ZMod.card]
  · intro y _ ne
    have e (l : ZMod N) : b*F y-l*y+l*x = l*(x-y)+b*F y := by ring
    simp_rw [e]
    exact orth _ _ (sub_ne_zero.mpr ne.symm)
  · simp

def triangleAvg (m : ℕ) (f : ZMod N → ℂ) :=
  (∑ i ∈ range m, ∑ j ∈ range m, f ((i:ZMod N)+(j:ZMod N))) / (m:ℂ)^2

theorem triFourier (F : ZMod N → ZMod N) (b : ZMod N) (m : ℕ) :
    triangleAvg m (fun x => stdAddChar (b*F x)) = ∑ l, coeff F b l * tri m l := by
  unfold triangleAvg
  simp_rw [invert F b]
  rw [show (∑ i ∈ range m, ∑ j ∈ range m, ∑ l, coeff F b l * stdAddChar (l*((i:ZMod N)+(j:ZMod N)))) =
      ∑ l, ∑ i ∈ range m, ∑ j ∈ range m, coeff F b l * stdAddChar (l*((i:ZMod N)+(j:ZMod N))) by
        rw [sum_comm (s := univ)]
        exact sum_congr rfl (fun _ _ => sum_comm),sum_div]
  apply sum_congr rfl
  intro l _
  rw [tri,div_pow,← mul_div_assoc,pow_two (boxSum m l),boxSum,sum_mul_sum]
  simp only [mul_sum,mul_add,map_add_eq_mul]

theorem firstBound (F : ZMod N → ZMod N) (r A b : ZMod N) (h : Curved F r A)
    (hr : r ≠ 0) (hr3 : 3*r = 0) (hb : IsUnit b)
    (m : ℕ) (hm : 3*m ≤ N) (pos : 0 < m) :
    ‖triangleAvg m (fun x => stdAddChar (b*F x))‖ ≤
      Real.sqrt (3/(N:ℝ)) * (N/(3*(m:ℝ))) := by
  rw [triFourier, ← oneLayer F r A b h hr hr3 hb m hm pos]
  exact norm_sum_le _ _
#print axioms firstBound
