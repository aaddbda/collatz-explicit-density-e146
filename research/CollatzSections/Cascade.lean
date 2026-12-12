import UniformSections

/-! Prefix-conditioned lifting. A prescribed prefix residue suffices for
a full block of high digits. Adapted from the R60 window construction. -/
namespace CollatzPosDens.TwoStep.Cascade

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
    (n z : ℕ) (P : ℤ) (hp : P ∣ 9 * H) (hr : P ∣ residual H h c d x e L z n) :
    P*H^2 ∣ 2*f n - 2*((1+H*d)^n*(1+H^2*L)^z*x) := by
  obtain ⟨a,ha⟩ := affine_expansion H c x f h0 hs n
  obtain ⟨b,hb⟩ := power_expansion H h d x hh hh' n
  obtain ⟨v,hv⟩ := hh'
  obtain ⟨k,hk⟩ := small_power H L (by exact ⟨3*v,by omega⟩) z
  have err : 9*H^3 ∣ 2*f n - 2*((1+H*d)^n*(1+H^2*L)^z*x) -
      H^2*residual H h c d x e L z n := by
    unfold poly at hb
    unfold residual
    let j : ℤ := n
    refine ⟨a-b*(1+H^2*L*z)-2*(1+H*d)^n*x*k-
      (3*v)*L*z*(j*(j-1)*d^2*x+j*(j-1)*(j-2)*h*d^3*x),?_⟩
    dsimp [j]
    have hvv : H = 9*(3*v) := by omega
    linear_combination ha - (1+H^2*L*z)*hb - 2*(1+H*d)^n*x*hk +
      2*n*H*he - H^3*L*z*(n*(n-1)*d^2*x+n*(n-1)*(n-2)*h*d^3*x)*hvv
  rw [show 9*H^3 = 9*H*H^2 by ring] at err
  have e₁ := dvd_trans (mul_dvd_mul_right hp (H^2)) err
  have e₂ := mul_dvd_mul_left (H^2) hr
  rw [mul_comm (H^2) P] at e₂
  simpa using dvd_add e₁ e₂

/-- Solve (d − 3 c) x = c modulo H before choosing the first candidate. -/
private theorem aligned_start {t H : ℕ} [NeZero H] (ht : 0 < t) (hu : ¬ 3 ∣ t)
    (g : ℕ) (hg : 1 ≤ g) (hH : H = 3 ^ g) (c d : ℤ) (hc : ¬ 3 ∣ c) (hd : ¬ 3 ∣ d) :
    ∃ v < H, ¬ 3 ∣ seedCandidate t v ∧ ∃ e : ℤ,
      3*c*seedCandidate t v+c-d*seedCandidate t v = H*e := by
  have h3 : (3:ℤ) ∣ H := by rw [hH]; exact_mod_cast (dvd_pow_self 3 (by omega : g ≠ 0))
  have hu' : IsUnit ((d-3*c : ℤ) : ZMod H) := by
    rw [hH]
    apply (isResidueUnit_iff_isUnit (q:=g) hg _).mp
    intro bad
    have hz := (residueReduction_eq_zero_iff (show 1 ≤ g from hg) _).mpr bad
    rw [residueReduction_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    exact hd (by norm_num at hz; omega)
  obtain ⟨u,he⟩ := hu'
  obtain ⟨v, -, hv, hcast⟩ := exists_seedCandidate_cast_eq ht hu 0 g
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

set_option exponentiation.threshold 352 in
/-- Return to natural-number residues before dividing the second edge by three. -/
private theorem realize {t H D K M v : ℕ} (ht : 0 < t) (hu : ¬ 3 ∣ t)
    (n : ℕ) (hH : H = 3 * D) (hD : 9 ∣ D) (hP : 3 ^ (n + 1) ∣ H)
    (hM : 3 * M = 3 ^ (n + 1) * H ^ 2) (cop : Nat.Coprime (3 * M) 2)
    (c d L : ℕ) (e : ℤ) (ha : 4 ^ H = 1 + 3 * H * c) (hd : 4 ^ D = 1 + H * d)
        (hl : 4 ^ K = 1 + H ^ 2 * L)
    (he : 3 * (c : ℤ) * seedCandidate t v + c - d * seedCandidate t v = H * e)
    (i z : ℕ) (hr : (3 : ℤ) ^ (n + 1) ∣ residual H D c d (seedCandidate t v) e L z i) :
    seedCandidate t (v+i*H) ≡ 4^(i*D+K*z)*seedCandidate t v [MOD 3*M] := by
  let f := fun j : ℕ => (seedCandidate t (v+j*H) : ℤ)
  have hs (j : ℕ) : f (j+1) = (1+3*(H:ℤ)*c)*f j+H*c := by
    unfold f
    rw [Nat.succ_mul, ← add_assoc,seed_stride ht hu,ha]
    rw [Nat.add_sub_cancel_left, mul_assoc 3 H c,Nat.mul_div_cancel_left _ (by decide)]
    push_cast; ring
  have hp := propagate H D c d (seedCandidate t v) e L (by exact_mod_cast hH)
    (by exact_mod_cast hD) he f (by simp [f]) hs i z ((3:ℤ)^(n+1))
    (dvd_mul_of_dvd_right (by exact_mod_cast hP) _) hr
  apply Nat.ModEq.cancel_left_of_coprime cop
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd, hM,
    pow_add 4, mul_comm i D,pow_mul,pow_mul 4 K]
  rw [hd,hl]
  unfold f at hp
  push_cast
  exact hp

set_option exponentiation.threshold 450

private theorem fac (m : ℕ) :
    ∃ c : ℕ, 4^(3^m) = 1+3^(m+1)*c ∧ ¬ 3 ∣ c :=
  factor (by positivity) (dvd_refl _) (Nat.not_dvd_of_pos_of_lt (by positivity)
    (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem index_dvd {x a b m : ℕ} (hx : 0 < x) (hu : ¬ 3 ∣ x) (hab : a ≤ b)
    (he : seedCandidate x b ≡ seedCandidate x a [MOD 3 ^ m]) : 3 ^ m ∣ b - a := by
  by_cases h : b = a
  · rw [h,Nat.sub_self]; exact dvd_zero _
  have hn : 0 < b-a := by omega
  have h1 := (he.mul_left' 3).add_right 1
  rw [three_mul_seedCandidate_add_one hx hu,three_mul_seedCandidate_add_one hx hu,
    ← pow_succ',show seedExponent x+2*b = 2*(b-a)+(seedExponent x+2*a) by omega,
    pow_add 2,pow_mul,mul_assoc] at h1
  have cop : Nat.Coprime (3^(m+1)) (2^(seedExponent x+2*a)*x) :=
    (((by decide : Nat.Coprime 3 2).pow_right _).mul_right
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hu)).pow_left _
  have hf : 1 ≡ 4^(b-a) [MOD 3^(m+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime cop
    rw [mul_one,mul_comm _ (4^(b-a))]
    exact h1.symm
  have hp : 1 < 4^(b-a) := one_lt_pow₀ (by decide) hn.ne'
  have hd : 3^(m+1) ∣ 4^(b-a)-1 := by
    rw [← Int.natCast_dvd_natCast,Int.ofNat_sub hp.le]
    exact Nat.ModEq.dvd hf
  have hv : padicValNat 3 (4^(b-a)-1) = 1+padicValNat 3 (b-a) := by
    simpa using (padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1)
      (by decide) (by decide) (by decide) (by decide) hn.ne')
  rw [padicValNat_dvd_iff_le (Nat.sub_pos_of_lt hp).ne',hv] at hd
  rw [padicValNat_dvd_iff_le hn.ne']
  omega


private theorem zero_branch (H h c d x e L : ℤ) (hh : H = 3 * h) (hh' : 3 ∣ h)
    (hd : ¬ 3 ∣ d) (hx : ¬ 3 ∣ x) (n z : ℕ) (hz : 3 ∣ z) :
    ∃ j : ℕ, j < 3^(n+1) ∧ (3:ℤ)^(n+1) ∣ residual H h c d x (3*e) L z j := by
  let a := 3*c*(3*c*x+c)-d^2*x
  have pr : Prime (3:ℤ) := by norm_num; decide
  have ha : ¬ 3 ∣ a := by
    intro bad
    have h := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right 3 c) (3*c*x+c)) bad
    unfold a at h
    rw [sub_sub_cancel] at h
    exact (pr.not_dvd_mul (by rw [pow_two]; exact pr.not_dvd_mul hd hd) hx) h
  have hder : (2*a*0+(2*(3*e)-a))%3 ≠ 0 := by omega
  obtain ⟨k,hk⟩ := hh'
  let b := 2*(3*e)-a
  let t := -k*d^3*x
  let u := -2*L*x*(z:ℤ)*h*d
  let f := fun j : ℤ => residual H h c d x (3*e) L z j
  have eq (j : ℤ) : f j = a*j^2+b*j-2*L*x*(z:ℤ)+3*(t*j*(j-1)*(j-2)+u*j) := by
    unfold f residual b a t u
    rw [hh,hk]
    ring
  have shift (j m : ℤ) (hm : 3 ∣ m) : 3*m ∣ f (j+m)-f j-m*(2*a*j+b) := by
    obtain ⟨l,rfl⟩ := hm
    refine ⟨a*l+t*(3*j^2+3*j*(3*l)+(3*l)^2-6*j-3*(3*l)+2)+u,?_⟩
    simp only [eq]; ring
  have hf : f 0 % 3 = 0 := by
    rw [eq]
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,zero_sub]
    exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr (dvd_mul_of_dvd_right (by exact_mod_cast hz) _))
  obtain ⟨j,hj,hj',-,hfj⟩ := lift_regular f a b 0 ⟨le_rfl,by decide⟩ hf hder shift n
  lift j to ℕ using hj
  exact ⟨j,by exact_mod_cast hj',hfj⟩

/-- A prescribed first intermediate point modulo 3 times the square scale
can be imposed by specifying two more digits at the input. -/
private theorem pin (k X : ℕ) :
    ∃ R : ℕ, ∀ s : ℕ, s ≡ R [MOD 3^(2*k+2)] →
      0 < s ∧ ¬ 3 ∣ s ∧ seedCandidate s 0 ≡ X [MOD 3*3^(2*k)] := by
  let m := 3^(2*k+2)
  have hm : 1 < m := one_lt_pow₀ (by decide) (by omega)
  have cp0 (l : ℕ) : Nat.Coprime (2^l) m :=
    Nat.Coprime.pow_left l (Nat.Coprime.pow_right (2*k+2) (by decide : Nat.Coprime 2 3))
  have cp := cp0 66178
  obtain ⟨a,-,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime cp hm
  have hi : 2^(66178:ℕ)*a ≡ 1 [MOD m] := ha.trans (Nat.mod_eq_of_lt hm).symm
  refine ⟨a*(3*X+1),fun s hs => ?_⟩
  have he : 2^(66178:ℕ)*s ≡ 3*X+1 [MOD m] := by
    apply (hs.mul_left _).trans
    rw [← mul_assoc]
    simpa only [one_mul] using hi.mul_right (3*X+1)
  have h3 := he.of_dvd (show 3 ∣ m from dvd_pow_self _ (by omega))
  have hs1 : s % 3 = 1 := by
    change (2^(66178:ℕ)*s)%3 = (3*X+1)%3 at h3
    have hp : 2^(66178:ℕ) ≡ 1 [MOD 3] := by
      rw [show 66178 = 2*33089 by rfl,pow_mul,show (2:ℕ)^2 = 4 by decide]
      simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow 33089
    rw [Nat.mul_mod,show (2:ℕ)^66178%3 = 1 from hp,
      one_mul,Nat.mod_mod,Nat.mul_add_mod] at h3
    exact h3
  have hpos : 0 < s := by omega
  have hu : ¬ 3 ∣ s := by omega
  refine ⟨hpos,hu,?_⟩
  apply Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
  apply Nat.ModEq.add_right_cancel' 1
  rw [three_mul_seedCandidate_add_one hpos hu,
    show seedExponent s = 66178 by unfold seedExponent; rw [hs1,seedShift_eq]; rfl,
    mul_zero,add_zero,← pow_succ',← pow_succ']
  exact he

private theorem prepare (k n r c d : ℕ) (hk : 3 ≤ k) (hc : ¬ 3 ∣ c) (hd : ¬ 3 ∣ d)
    (offset : ℕ) :
    ∃ R δ : ℕ, δ < 3^k ∧ ∀ s : ℕ, s ≡ R [MOD 3^(2*k+2)] →
      0 < s ∧ ¬ 3 ∣ s ∧ ¬ 3 ∣ seedCandidate s 0 ∧
      (∃ e : ℤ, 3*(c:ℤ)*seedCandidate s 0+c-d*seedCandidate s 0 = (3:ℤ)^k*(3*e)) ∧
      ∃ z : ℕ, 3 ∣ z ∧ seedCandidate (seedCandidate s 0) (offset+δ+3^(2*k-1)*z)
        ≡ r [MOD 3^(2*k+n)] := by
  obtain ⟨v,-,hx,e,he⟩ := aligned_start (t:=1) (by decide) (by decide)
    (k+1) (by omega) rfl c d (by exact_mod_cast hc) (by exact_mod_cast hd)
  let x := seedCandidate 1 v
  have hx0 : 0 < x := by unfold x; omega
  obtain ⟨u,hu,-,hr⟩ := exists_seedCandidate_cast_eq hx0 hx offset (2*k+n) r
  have hr' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
  let δ := (u-offset)%3^k
  let a := 3^k*((u-offset)/3^k)
  have ha : a+(offset+δ) = u := by
    have h := Nat.mod_add_div (u-offset) (3^k)
    unfold a δ
    omega
  obtain ⟨R,hR⟩ := pin k (4^a*x)
  refine ⟨R,δ,Nat.mod_lt _ (by positivity),fun s hs => ?_⟩
  obtain ⟨h0,hs3,hnew⟩ := hR s hs
  let y := seedCandidate s 0
  have hpow : 4^a ≡ 1 [MOD 3^(k+1)] := by
    obtain ⟨l,hl,-⟩ := fac k
    have hm : 4^(3^k) ≡ 1 [MOD 3^(k+1)] := by rw [hl]; exact Nat.add_mul_mod_self_left _ _ _
    unfold a
    rw [pow_mul]
    simpa only [one_pow] using hm.pow ((u-offset)/3^k)
  have hy : y ≡ x [MOD 3^(k+1)] := by
    have hdiv : 3^(k+1) ∣ 3*3^(2*k) := by rw [← pow_succ']; exact pow_dvd_pow 3 (by omega)
    exact (hnew.of_dvd hdiv).trans (by simpa only [one_mul] using hpow.mul_right x)
  have hy3 : ¬ 3 ∣ y := by
    have h := hy.of_dvd (show 3 ∣ 3^(k+1) from dvd_pow_self 3 (by omega))
    exact fun bad => hx (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)))
  have hy0 : 0 < y := by omega
  refine ⟨h0,hs3,hy3,?_,?_⟩
  · have hh := hy.symm.dvd
    push_cast at hh
    obtain ⟨l,hl⟩ := hh
    refine ⟨e+(3*(c:ℤ)-d)*l,?_⟩
    rw [pow_succ] at he hl
    unfold y x at *
    push_cast at he
    linear_combination he + (3*(c:ℤ)-d)*hl
  have hlow : seedCandidate y (offset+δ) ≡ r [MOD 3^(2*k)] := by
    have h := reach (D:=a) (j:=1) (w:=offset+δ) hx hy0 (by simpa only [pow_one] using hnew :
      y ≡ (4^a)^1*x [MOD 3*3^(2*k)])
    rw [one_mul,ha] at h
    exact h.trans (hr'.of_dvd (pow_dvd_pow 3 (by omega)))
  obtain ⟨w,hw,-,hw'⟩ := exists_seedCandidate_cast_eq hy0 hy3 (offset+δ) (2*k+n) r
  have hw'' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hw'
  obtain ⟨l,hl⟩ := index_dvd hy0 hy3 hw
    ((hw''.of_dvd (pow_dvd_pow 3 (by omega : 2*k ≤ 2*k+n))).trans hlow.symm)
  refine ⟨3*l,dvd_mul_right _ _,?_⟩
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega),← hl,Nat.add_sub_of_le hw]
  exact hw''

def cost (k n : ℕ) := 132358 + 2*(3^k + 3^(n+1+k))

/-- Any starting integer in one prescribed prefix class can reach the given
residue with two new edges. The offset absorbs the decreasing second exponent. -/
theorem extend (k n r : ℕ) (hk : 3 ≤ k) (hn : n + 1 ≤ k) :
    ∃ R : ℕ, ∀ t : ℕ, t ≡ R [MOD 3^(2*k+2)] →
      ∃ y : ℕ, y ≡ r [MOD 3^(2*k+n)] ∧ Nonempty (Path t y (cost k n)) := by
  let H := 3^k
  let D := 3^(k-1)
  let K := 3^(2*k-1)
  let P := 3^(n+1)
  let M := 3^(2*k+n)
  have hH : H = 3*D := by unfold H D; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hD : 9 ∣ D := pow_dvd_pow 3 (by omega : 2 ≤ k-1)
  have hP : P ∣ H := pow_dvd_pow 3 hn
  have hM : 3*M = P*H^2 := by
    unfold M P H
    rw [← pow_succ',← pow_mul,← pow_add,show 2*k+n+1 = n+1+k*2 by omega]
  have hPH : P*H = 3^(n+1+k) := (pow_add 3 _ _).symm
  have cop : Nat.Coprime (3*M) 2 := by
    unfold M
    rw [← pow_succ']
    exact (by decide : Nat.Coprime 3 2).pow_left _
  obtain ⟨c,ha,hc⟩ := fac k
  obtain ⟨d,hd,hd3⟩ := fac (k-1)
  obtain ⟨L,hl,-⟩ := fac (2*k-1)
  rw [pow_succ' 3 k] at ha
  rw [Nat.sub_add_cancel (by omega)] at hd
  rw [Nat.sub_add_cancel (by omega), show (3:ℕ)^(2*k) = (3^k)^2 by rw
      [Nat.mul_comm 2 k,pow_mul]] at hl
  obtain ⟨R,u,hu',h⟩ := prepare k n r c d hk hc hd3 (P*D)
  refine ⟨R,fun t hR => ?_⟩
  obtain ⟨ht,hu,hx,⟨e,he⟩,z,hz',hr⟩ := h t hR
  let x := seedCandidate t 0
  obtain ⟨i,hi,hsol⟩ := zero_branch H D c d x e L (by exact_mod_cast hH)
    (by exact_mod_cast dvd_trans (by decide : 3 ∣ 9) hD)
    (by exact_mod_cast hd3) (by exact_mod_cast hx) n z hz'
  have hz := realize (v:=0) (K:=K) ht hu n hH hD hP hM cop c d L (3*e) ha hd hl
    he i z hsol
  let y := seedCandidate t (0+i*H)
  have hfirst := three_mul_seedCandidate_add_one ht hu (0+i*H)
  have h₁ := seedExponent_bounds t
  have h₂ := seedExponent_bounds y
  rw [seedShift_eq] at h₁ h₂
  have hy : Odd y := by
    obtain ⟨l,hl⟩ : ∃ l, seedExponent t+2*(0+i*H) = l+1 :=
      ⟨seedExponent t+2*(0+i*H)-1,by omega⟩
    rw [hl,pow_succ',mul_assoc] at hfirst
    unfold y
    rw [Nat.odd_iff]; omega
  have hy3 : ¬ 3 ∣ y := by
    have h4 : 4 ≡ 1 [MOD 3] := by decide
    have hem : y ≡ x [MOD 3] := by
      simpa [x,y] using (hz.of_dvd (dvd_mul_right 3 M)).trans ((h4.pow (i*D+K*z)).mul_right _)
    exact fun h0 => hx (Nat.modEq_zero_iff_dvd.mp (hem.symm.trans (Nat.modEq_zero_iff_dvd.mpr h0)))
  let w := u+(P-i)*D
  change i < P at hi
  have bound : i*H+w ≤ u+3^(n+1+k) := by
    have le := Nat.mul_le_mul_left (P-i) (by omega : D ≤ H)
    rw [Nat.sub_mul P i H,hPH] at le
    have hi' := Nat.mul_le_mul_right H hi.le
    unfold w
    omega
  refine ⟨seedCandidate y w,?_,⟨⟨y,seedExponent t+2*(0+i*H),seedExponent y+2*w,
    hfirst,three_mul_seedCandidate_add_one hy.pos hy3 w,by omega,by omega,
    by rw [seedShift_eq]; omega,by unfold cost; omega⟩⟩⟩
  have hm := reach (D:=i*D+K*z) (j:=1) (w:=w) hx hy.pos
    (by simpa only [pow_one] using hz : y ≡ (4^(i*D+K*z))^1*x [MOD 3*M])
  have hh : i*D+K*z+w = P*D+u+K*z := by
    unfold w
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right D hi.le
    omega
  rw [one_mul,hh] at hm
  exact hm.trans hr

end CollatzPosDens.TwoStep.Cascade
