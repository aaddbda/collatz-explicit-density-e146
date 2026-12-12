import Phase
import QuadraticLift

/-! Uniform ternary sections from two inverse edges. -/
namespace CollatzPosDens.TwoStep

/-- Twice the first-edge iterate, truncated modulo 9 H³.
The factor two clears the quadratic denominator. -/
private theorem affine_expansion (H c x : ℤ) (f : ℕ → ℤ) (h0 : f 0 = x)
    (hs : ∀ j, f (j + 1) = (1 + 3 * H * c) * f j + H * c) (n : ℕ) :
    let j : ℤ := n
    let s := 3*c*x+c
    9*H^3 ∣ 2*f n - (2*x+2*j*H*s+j*(j-1)*3*H^2*c*s) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(1+3*H*c)*k+c^2*(n:ℤ)*(n-1)*(3*c*x+c),?_⟩
    dsimp at hk ⊢
    rw [hs]
    linear_combination (1+3*H*c)*hk

/-- Twice the multiplicative comparison orbit. The cubic term uses H = 3 h. -/
private def poly (H h d x j : ℤ) :=
  2*x+2*j*H*d*x+j*(j-1)*H^2*d^2*x+j*(j-1)*(j-2)*H^2*h*d^3*x

set_option maxHeartbeats 800000 in
-- The polynomial expansion uses large ring certificates.
private theorem power_expansion (H h d x : ℤ) (hh : H = 3 * h) (hh' : 9 ∣ h) (n : ℕ) :
    9*H^3 ∣ 2*(1+H*d)^n*x - poly H h d x n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := hh'
    refine ⟨(1+H*d)*k+(n:ℤ)*(n-1)*(n-2)*l*d^4*x,?_⟩
    rw [Nat.cast_succ,pow_succ]
    unfold poly at *
    subst H
    subst h
    linear_combination (1+3*(9*l)*d)*hk


private theorem small_power (H L : ℤ) (hh : 9 ∣ H) (n : ℕ) :
    9*H^3 ∣ (1+H^2*L)^n - (1+H^2*L*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := hh
    refine ⟨k*(1+H^2*L)+l*L^2*n,?_⟩
    rw [pow_succ,Nat.cast_succ]
    subst H
    linear_combination (1+(9*l)^2*L)*hk

/-- Difference after division by H², including the reserved phase K z. -/
private def residual (H h c d x e L z j : ℤ) :=
  2*j*e + j*(j-1)*(3*c*(3*c*x+c)-d^2*x) -
    j*(j-1)*(j-2)*h*d^3*x - 2*L*x*z*(1+j*H*d)

set_option maxHeartbeats 1500000 in
-- The polynomial expansion uses large ring certificates.
private theorem propagate (H h c d x e L : ℤ) (hh : H = 3 * h) (hh' : 9 ∣ h)
    (he : 3 * c * x + c - d * x = H * e)
    (f : ℕ → ℤ) (h0 : f 0 = x) (hs : ∀ j, f (j + 1) = (1 + 3 * H * c) * f j + H * c)
    (n z : ℕ) (hr : 9 * H ∣ residual H h c d x e L z n) :
    9*H^3 ∣ 2*f n - 2*((1+H*d)^n*(1+H^2*L)^z*x) := by
  obtain ⟨a,ha⟩ := affine_expansion H c x f h0 hs n
  obtain ⟨b,hb⟩ := power_expansion H h d x hh hh' n
  obtain ⟨v,hv⟩ := hh'
  obtain ⟨k,hk⟩ := small_power H L (by exact ⟨3*v,by omega⟩) z
  obtain ⟨r,hr⟩ := hr
  unfold poly at hb
  unfold residual at hr
  let j : ℤ := n
  refine ⟨a-b*(1+H^2*L*z)-2*(1+H*d)^n*x*k+r-
    (3*v)*L*z*(j*(j-1)*d^2*x+j*(j-1)*(j-2)*h*d^3*x),?_⟩
  dsimp [j]
  have hvv : H = 9*(3*v) := by omega
  linear_combination ha - (1+H^2*L*z)*hb - 2*(1+H*d)^n*x*hk + H^2*hr +
    2*n*H*he - H^3*L*z*(n*(n-1)*d^2*x+n*(n-1)*(n-2)*h*d^3*x)*hvv

private theorem digit_for (a b l r : ℤ) (hl : ¬ 3 ∣ l) :
    ∃ c : ℕ, ∀ z : ℕ, z%3 = c%3 → (a*r^2+b*r-l*z)%3 = 0 := by
  let y := a*r^2+b*r
  have hc : ∃ c : ℕ, (y-l*c)%3 = 0 := by
    rcases (show l%3 = 1 ∨ l%3 = 2 by omega) with h|h <;>
      rcases (show y%3 = 0 ∨ y%3 = 1 ∨ y%3 = 2 by omega) with u|u|u
    all_goals first | exact ⟨0,by norm_num; omega⟩
                    | exact ⟨1,by norm_num; omega⟩
                    | exact ⟨2,by norm_num; omega⟩
  obtain ⟨c,hc⟩ := hc
  refine ⟨c,fun z hz => ?_⟩
  change (y-l*z)%3 = 0
  rw [Int.sub_emod, Int.mul_emod, show (z:ℤ)%3 = (c:ℤ)%3 by omega]
  rwa [Int.sub_emod, Int.mul_emod] at hc

private theorem roots (a b : ℤ) (ha : ¬ 3 ∣ a) :
    ∃ r s : ℤ, r ≠ s ∧ (0 ≤ r ∧ r < 3 ∧ (2*a*r+b)%3 ≠ 0) ∧
      (0 ≤ s ∧ s < 3 ∧ (2*a*s+b)%3 ≠ 0) := by
  by_cases h : b%3 = 0
  · exact ⟨1,2,by decide,⟨by decide,by decide,by omega⟩,by decide,by decide,by omega⟩
  by_cases h' : (2*a+b)%3 = 0
  · exact ⟨0,2,by decide,⟨by decide,by decide,by omega⟩,by decide,by decide,by omega⟩
  exact ⟨0,1,by decide,⟨by decide,by decide,by omega⟩,by decide,by decide,by omega⟩

private theorem solve_rows (H h c d x e L : ℤ) (hh : H = 3 * h) (hh' : 3 ∣ h)
    (hd : ¬ 3 ∣ d) (hx : ¬ 3 ∣ x) (hl : ¬ 3 ∣ L) (n : ℕ) (hp : 9 * H = 3 ^ (n + 1)) :
    ∃ r s : ℤ, r ≠ s ∧ ∀ i ∈ [r,s], ∃ digit : ℕ, ∀ z : ℕ, z%3 = digit%3 →
      ∃ j : ℕ, j < 3^(n+1) ∧ (j:ℤ)%3 = i ∧ 9*H ∣ residual H h c d x e L z j := by
  let a := 3*c*(3*c*x+c)-d^2*x
  have pr : Prime (3:ℤ) := by norm_num; decide
  have ha : ¬ 3 ∣ a := by
    intro bad
    have h := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right 3 c) (3*c*x+c)) bad
    unfold a at h
    rw [sub_sub_cancel] at h
    exact (pr.not_dvd_mul (by rw [pow_two]; exact pr.not_dvd_mul hd hd) hx) h
  obtain ⟨r₁,r₂,hne,h₁,h₂⟩ := roots a (2*e-a) ha
  refine ⟨r₁,r₂,hne,?_⟩
  intro r hrm
  have hr0 : 0 ≤ r ∧ r < 3 ∧ (2*a*r+(2*e-a))%3 ≠ 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrm
    rcases hrm with rfl|rfl
    · exact h₁
    · exact h₂
  obtain ⟨hr,hr',hder⟩ := hr0
  obtain ⟨digit,hc⟩ := digit_for a (2*e-a) (2*L*x) r
    (pr.not_dvd_mul (pr.not_dvd_mul (by decide) hl) hx)
  refine ⟨digit,fun z hz => ?_⟩
  obtain ⟨k,hk⟩ := hh'
  let b := 2*e-a
  let t := -k*d^3*x
  let u := -2*L*x*z*h*d
  let f := fun j : ℤ => residual H h c d x e L z j
  have eq (j : ℤ) : f j = a*j^2+b*j-2*L*x*z+3*(t*j*(j-1)*(j-2)+u*j) := by
    unfold f residual b a t u
    rw [hh,hk]
    ring
  have shift (j m : ℤ) (hm : 3 ∣ m) : 3*m ∣ f (j+m)-f j-m*(2*a*j+b) := by
    obtain ⟨l,rfl⟩ := hm
    refine ⟨a*l+t*(3*j^2+3*j*(3*l)+(3*l)^2-6*j-3*(3*l)+2)+u,?_⟩
    simp only [eq]; ring
  have hf : f r % 3 = 0 := by
    rw [eq,Int.add_mul_emod_self_left]; exact hc z hz
  obtain ⟨j,hj,hj',hjr,hfj⟩ := lift_regular f a b r ⟨hr,hr'⟩ hf hder shift n
  lift j to ℕ using hj
  rw [← hp] at hfj
  exact ⟨j,by exact_mod_cast hj',hjr,hfj⟩

/-- Solve (d − 3 c) x = c modulo H before choosing the first candidate. -/
private theorem aligned_start {t H k : ℕ} (hk : 3 ≤ k) [NeZero H] (ht : 0 < t) (hu : ¬ 3 ∣ t)
    (hH : H = 3 ^ k) (c d : ℤ) (hc : ¬ 3 ∣ c) (hd : ¬ 3 ∣ d) :
    ∃ v < H, ¬ 3 ∣ seedCandidate t v ∧ ∃ e : ℤ,
      3*c*seedCandidate t v+c-d*seedCandidate t v = H*e := by
  have h3 : (3:ℤ) ∣ H := by
    have h : 3 ∣ H := hH.symm ▸ dvd_pow_self 3 (by omega : k ≠ 0)
    exact_mod_cast h
  have hu' : IsUnit ((d-3*c : ℤ) : ZMod H) := by
    rw [hH]
    apply (isResidueUnit_iff_isUnit (q:=k) (by omega) _).mp
    intro bad
    have hz := (residueReduction_eq_zero_iff (show 1 ≤ k by omega) _).mpr bad
    rw [residueReduction_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact hd (by norm_num at hz; omega)
  obtain ⟨u,he⟩ := hu'
  obtain ⟨v, -, hv, hcast⟩ := exists_seedCandidate_cast_eq ht hu 0 k
    ((↑u⁻¹ : ZMod H)*c : ZMod H).val
  have hvx := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  rw [← hH] at hvx
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hvx
  rw [ZMod.natCast_zmod_val] at hz
  have hm : (H:ℤ) ∣ 3*c*seedCandidate t v+c-d*seedCandidate t v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,show 3*c*(seedCandidate t v:ℤ)+c-d*seedCandidate t v =
      c-(d-3*c)*seedCandidate t v by ring, Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      hz,← he,← mul_assoc,Units.mul_inv,one_mul,sub_self]
  refine ⟨v,by omega,fun h => ?_,hm⟩
  have hdiv : (3:ℤ) ∣ seedCandidate t v := by exact_mod_cast h
  have h1 := h3.trans hm
  apply hc
  have := dvd_mul_of_dvd_right hdiv d
  have := dvd_mul_of_dvd_left (dvd_mul_right (3:ℤ) c) (seedCandidate t v:ℤ)
  omega

private theorem periodic {M : ℕ} (h : 4 ^ M ≡ 1 [MOD 3 * M]) {a b : ℕ} (he : a ≡ b [MOD M]) :
    4^a ≡ 4^b [MOD 3*M] := by
  have reduce (n : ℕ) : 4^n ≡ 4^(n%M) [MOD 3*M] := by
    conv_lhs => rw [← Nat.mod_add_div n M,pow_add,pow_mul]
    simpa using (h.pow (n/M)).mul_left (4^(n%M))
  exact (reduce a).trans ((show a%M = b%M from he) ▸ (reduce b).symm)

set_option exponentiation.threshold 352 in
/-- Return to natural-number residues before dividing the second edge by three. -/
private theorem realize {t H D K M v : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t)
    (hrat : H = 3 * D) (hdiv : 9 ∣ D) (hM : 3 * M = 9 * H ^ 3) (cop : Nat.Coprime (3 * M) 2)
    (c d L : ℕ) (e : ℤ) (ha : 4 ^ H = 1 + 3 * H * c) (hd : 4 ^ D = 1 + H * d)
        (hl : 4 ^ K = 1 + H ^ 2 * L)
    (he : 3 * (c : ℤ) * seedCandidate t v + c - d * seedCandidate t v = H * e)
    (i z : ℕ) (hr : 9 * (H : ℤ) ∣ residual H D c d (seedCandidate t v) e L z i) :
    seedCandidate t (v+i*H) ≡ 4^(i*D+K*z)*seedCandidate t v [MOD 3*M] := by
  let f := fun j : ℕ => (seedCandidate t (v+j*H) : ℤ)
  have hs (j : ℕ) : f (j+1) = (1+3*(H:ℤ)*c)*f j+H*c := by
    unfold f
    rw [Nat.succ_mul, ← add_assoc,seed_stride ht hu,ha]
    rw [Nat.add_sub_cancel_left, mul_assoc 3 H c,Nat.mul_div_cancel_left _ (by decide)]
    push_cast; ring
  have hp := propagate H D c d (seedCandidate t v) e L (by exact_mod_cast hrat)
    (by exact_mod_cast hdiv) he f (by simp [f]) hs i z hr
  apply Nat.ModEq.cancel_left_of_coprime cop
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd, hM,
    pow_add, mul_comm i D,pow_mul,pow_mul 4 K]
  rw [hd,hl]
  unfold f at hp
  push_cast
  exact hp

private theorem reserve328 (K P D H u c : ℕ) (hK : 0 < K) (hP : 3 ∣ P)
    (hD : P * D = 9 * K) (hle : D ≤ H) :
    ∃ z < P, z%3 = c%3 ∧ ∀ j < P, ∃ w, j*H+w < P*H+3*K ∧
      j*D+w+K*z ≡ u [MOD K*P] := by
  obtain ⟨p,hp⟩ := hP
  have pp : 0 < P := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at hD; omega)
  have hp' : 0 < p := by omega
  let t := P*D+K*c
  let n := u+K*P*t-t
  have ht : t ≤ u+K*P*t := le_trans (Nat.le_mul_of_pos_left t (Nat.mul_pos hK pp)) (by omega)
  let l := n/(3*K)
  let δ := n%(3*K)
  have hδ : δ < 3*K := Nat.mod_lt _ (by omega)
  have hn : δ+3*K*l = n := Nat.mod_add_div _ _
  refine ⟨(c+3*l)%P,Nat.mod_lt _ pp,?_,?_⟩
  · rw [Nat.mod_mod_of_dvd _ (show 3 ∣ P from ⟨p,hp⟩),Nat.add_mul_mod_self_left]
  intro j hj
  refine ⟨δ+(P-j)*D,?_,?_⟩
  · have hl := Nat.mul_le_mul_left (P-j) hle
    rw [Nat.sub_mul _ _ H] at hl
    have := Nat.mul_le_mul_right H hj.le
    omega
  have hm : K*((c+3*l)%P) ≡ K*(c+3*l) [MOD K*P] :=
    Nat.ModEq.mul_left' _ (Nat.mod_mod _ _)
  refine (hm.add_left _).trans ?_
  have he : j*D+(δ+(P-j)*D)+K*(c+3*l) = u+K*P*t := by
    rw [Nat.sub_mul]
    have hle := Nat.mul_le_mul_right D hj.le
    have htn : n+t = u+K*P*t := Nat.sub_add_cancel ht
    rw [← hn] at htn
    have htval : t = P*D+K*c := by unfold t; ring
    have hsub := Nat.sub_add_cancel hle
    rw [Nat.mul_add K c, show K*(3*l) = 3*K*l by ring]
    omega
  rw [he]
  exact Nat.add_mul_mod_self_left _ _ _


private theorem factorPower {n m : ℕ} (he : n = 3 ^ m) :
    ∃ c : ℕ, 4^n = 1 + 3^(m+1)*c ∧ ¬ 3 ∣ c := by
  subst n
  exact factor (by positivity) (dvd_refl _)
    (Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega)))

private theorem rows_all {t H D K M k : ℕ} [NeZero H] (ht : 0 < t) (hu : ¬ 3 ∣ t)
    (hk : 3 ≤ k) (hH : H = 3 ^ k) (hD : D = 3 ^ (k - 1)) (hK : K = 3 ^ (2 * k - 1))
    (hM : M = 3 ^ (3 * k + 1)) :
    ∃ v < H, ¬ 3 ∣ seedCandidate t v ∧ ∃ r s : ℤ, r ≠ s ∧ ∀ b ∈ [r,s], ∀ u : ℕ,
      ∃ i w a : ℕ, (i:ℤ)%3 = b ∧ i*H+w < 10*3^(2*k) ∧
        seedCandidate t (v+i*H) ≡ 4^a*seedCandidate t v [MOD 3*M] ∧
        a+w ≡ u [MOD M] := by
  have hrat : H = 3*D := by
    rw [hH,hD,← pow_succ', Nat.sub_add_cancel (by omega)]
  have hdiv : 9 ∣ D := by
    rw [hD]
    exact pow_dvd_pow 3 (by omega : 2 ≤ k-1)
  have hp : 9*H = 3^(k+1+1) := by rw [hH,pow_succ',pow_succ' 3 k]; ring
  have hp' : 3^(k+1+1)*D = 9*K := by
    rw [hD,hK,← pow_add,show (9:ℕ) = 3^2 by decide,← pow_add,
      show k+1+1+(k-1) = 2+(2*k-1) by omega]
  have hmk : M = K*3^(k+1+1) := by
    rw [hM,hK,← pow_add,show 2*k-1+(k+1+1) = 3*k+1 by omega]
  have hfull : 3*M = 9*H^3 := by
    rw [hH,hM,pow_succ',← pow_mul, Nat.mul_comm k 3]; ring
  have hcost : 3^(k+1+1)*H+3*K = 10*3^(2*k) := by
    rw [← hp,hH,hK,← pow_succ',Nat.sub_add_cancel (by omega),
      show 3^(2*k) = (3^k:ℕ)^2 by rw [Nat.mul_comm 2 k,pow_mul]]
    ring
  have hpos : 0 < K := by rw [hK]; positivity
  have cop : Nat.Coprime (3*M) 2 := by
    rw [hM,← pow_succ']
    exact (by decide : Nat.Coprime 3 2).pow_left _
  obtain ⟨c,ha,hc⟩ := factorPower hH
  obtain ⟨d,hd,hd3⟩ := factorPower hD
  obtain ⟨L,hl,hl3⟩ := factorPower hK
  rw [pow_succ',← hH] at ha
  rw [Nat.sub_add_cancel (by omega),← hH] at hd
  rw [Nat.sub_add_cancel (by omega),Nat.mul_comm 2 k,pow_mul,← hH] at hl
  obtain ⟨v,hv,hx,e,he⟩ := aligned_start hk ht hu hH c d (by exact_mod_cast hc)
      (by exact_mod_cast hd3)
  obtain ⟨r,s,hne,solve⟩ := solve_rows H D c d (seedCandidate t v) e L
    (by exact_mod_cast hrat) (by exact_mod_cast (show 3 ∣ D from dvd_trans
        (by decide : 3 ∣ 9) hdiv))
    (by exact_mod_cast hd3) (by exact_mod_cast hx) (by exact_mod_cast hl3)
        (k+1) (by exact_mod_cast hp)
  refine ⟨v,hv,hx,r,s,hne,?_⟩
  intro b hb u
  obtain ⟨digit,hsol⟩ := solve b hb
  obtain ⟨z,-,hz,hw⟩ := reserve328 K (3^(k+1+1)) D H u digit hpos
    (dvd_pow_self _ (by omega)) hp' (by omega)
  obtain ⟨i,hi,hi',hr⟩ := hsol z hz
  obtain ⟨w,hw',hpw⟩ := hw i hi
  rw [hcost] at hw'
  refine ⟨i,w,i*D+K*z,hi',hw',realize ht hu hrat hdiv hfull cop c d L e ha hd hl he i z hr,?_⟩
  rw [add_right_comm,hmk]
  exact hpw

private theorem match_phase {x z a w u M : ℕ} (hx : ¬ 3 ∣ x) (hz : 0 < z)
    (hr : z ≡ 4 ^ a * x [MOD 3 * M]) (hp : a + w ≡ u [MOD M]) (hm : 4 ^ M ≡ 1 [MOD 3 * M]) :
    seedCandidate z w ≡ seedCandidate x u [MOD M] := by
  have h₁ := reach (j:=1) (D:=a) (w:=w) hx hz (by simpa using hr : z ≡ (4^a)^1*x [MOD 3*M])
  rw [one_mul] at h₁
  apply h₁.trans
  have hx0 := Nat.pos_of_ne_zero (fun he : x = 0 => hx (he ▸ dvd_zero 3))
  apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
  apply Nat.ModEq.add_right_cancel' 1
  rw [three_mul_seedCandidate_add_one hx0 hx,three_mul_seedCandidate_add_one hx0 hx,
    pow_add,pow_add 2 (seedExponent x) (2*u),pow_mul,pow_mul 2 2 u]
  exact ((periodic hm hp).mul_left _).mul_right _

def sectionBound (k : ℕ) := 132358 + 2*(3^k + 10*3^(2*k))

/-- Both images are sections. All paths have cost strictly below sectionBound. -/
theorem uniform_sections {k t : ℕ} (hk : 3 ≤ k) (ht : 0 < t) (hu : ¬ 3 ∣ t) :
    ∃ (E : ℕ) (f g : ResidueGroup (3*k+1) → ℕ),
      (∀ r, (f r : ResidueGroup (3*k+1)) = r ∧ (∃ p : Path t (f r)
          (sectionBound k - 1), 2^(p.a+p.b) ≡ 2^E [MOD 3])) ∧
      (∀ r, (g r : ResidueGroup (3*k+1)) = r ∧ (∃ p : Path t (g r)
          (sectionBound k - 1), 2^(p.a+p.b) ≡ 2^E [MOD 3])) ∧
      (∀ r s, f r ≠ g s) := by
  let H := 3^k
  have hH : 0 < H := by unfold H; positivity
  have : NeZero H := ⟨hH.ne'⟩
  obtain ⟨v,hv,hx,b₁,b₂,hne,rows⟩ := rows_all (H:=H) ht hu hk rfl rfl rfl rfl
  have hx0 := Nat.pos_of_ne_zero (fun h : seedCandidate t v = 0 => hx (h ▸ dvd_zero 3))
  have period (M : ℕ) (hM : M = 3^(3*k+1)) : 4^M ≡ 1 [MOD 3*M] := by
    obtain ⟨c,hc,-⟩ := factorPower hM
    rw [hc,pow_succ',← hM]
    exact Nat.add_mul_mod_self_left _ _ _
  let E := seedExponent t + seedExponent (seedCandidate t v)
  have group (g : ℤ) (hg : g ∈ [b₁,b₂]) (r : ResidueGroup (3*k+1)) :
      ∃ y i : ℕ, (i:ℤ)%3 = g ∧ (y : ResidueGroup (3*k+1)) = r ∧
        (∃ p : Path t (y) (sectionBound k - 1), 2^(p.a+p.b) ≡ 2^E
            [MOD 3]) ∧ collatzAccel y = seedCandidate t (v+i*H) := by
    obtain ⟨u,-,-,hr⟩ := exists_seedCandidate_cast_eq hx0 hx 0 (3*k+1) r
    obtain ⟨i,w,a,hi,hw,ha,hp⟩ := rows g hg u
    let z := seedCandidate t (v+i*H)
    have hf := three_mul_seedCandidate_add_one ht hu (v+i*H)
    have h₁ := seedExponent_bounds t
    have h₂ := seedExponent_bounds z
    rw [seedShift_eq] at h₁ h₂
    have ho : Odd z := by
      obtain ⟨k,he⟩ : ∃ k, seedExponent t+2*(v+i*H) = k+1 :=
        ⟨seedExponent t+2*(v+i*H)-1,by omega⟩
      rw [he,pow_succ',mul_assoc] at hf
      unfold z
      rw [Nat.odd_iff]; omega
    have h4 : 4 ≡ 1 [MOD 3] := by decide
    have he : z ≡ seedCandidate t v [MOD 3] := by
        simpa [z] using (ha.of_dvd (dvd_mul_right 3 (3^(3*k+1)))).trans ((h4.pow a).mul_right _)
    have hz : ¬ 3 ∣ z := fun h => hx (Nat.modEq_zero_iff_dvd.mp
        (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    have hs := three_mul_seedCandidate_add_one ho.pos hz w
    refine ⟨seedCandidate z w,i,hi,?_,?_,collatzAccel_eq_of_three_mul_add_one_eq hs ho⟩
    · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (match_phase hx ho.pos ha
        hp (period _ rfl))).trans hr
    · refine ⟨⟨z,seedExponent t+2*(v+i*H),seedExponent z+2*w,hf,hs,
        by omega,by omega,by rw [seedShift_eq]; omega,?_⟩,?_⟩
      · unfold sectionBound
        change v < 3^k at hv
        omega
      change 2^(seedExponent t+2*(v+i*H)+(seedExponent z+2*w)) ≡ 2^E [MOD 3]
      have heq : seedExponent z = seedExponent (seedCandidate t v) := by
        unfold seedExponent
        rw [show z%3 = seedCandidate t v%3 from he]
      rw [heq,show seedExponent t+2*(v+i*H)+(seedExponent (seedCandidate t v)+2*w) =
        E + 2*(v+i*H+w) by unfold E; ring,pow_add,pow_mul]
      simpa using (h4.pow (v+i*H+w)).mul_left (2^E)
  choose f i hi using group b₁ (by simp)
  choose g j hj using group b₂ (by simp)
  refine ⟨E,f,g,fun r => ⟨(hi r).2.1,(hi r).2.2.1⟩,
    fun r => ⟨(hj r).2.1,(hj r).2.2.1⟩,?_⟩
  intro r s he
  have eq := (seedCandidate_strictMono ht hu).injective
    ((hi r).2.2.2.symm.trans ((congrArg collatzAccel he).trans (hj s).2.2.2))
  have hij := Nat.eq_of_mul_eq_mul_right (by omega : 0 < H) (Nat.add_left_cancel eq)
  exact hne ((hi r).1.symm.trans (hij.symm ▸ (hj s).1))

end CollatzPosDens.TwoStep
