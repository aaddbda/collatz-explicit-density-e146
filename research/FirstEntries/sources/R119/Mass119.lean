module
public import Table119
public import Select119
/- Coefficient comparison adapted from Banthia, Level/Count/Tree/TreeNewGrowth
   (Apache-2.0). The variable is now a relative slope rather than a height. -/
@[expose] public section
namespace R119
open CollatzLocal.Narrow NewTree Real
set_option maxHeartbeats 1500000
noncomputable section
variable {v : ℕ} {W : ℕ → ℕ}
def cap (W : ℕ → ℕ) (x : ℕ) (r : ℝ) := (raw W x : ℝ) * exp (-0.9016 * log r)
def Node.left (a : Node v) : Node v :=
  ⟨_,_,_,_,_,a.path.main⟩

structure Side (a b : Node v) (d : ℕ) : Prop where
  hd : 1 ≤ d
  hu : d ≤ 2
  word : b.word=d::a.word
  j : b.j=a.j+1
  e : b.e=a.e+d
  r : b.r=max 1 ((2:ℝ)^d*a.r/3)

private theorem coeff {b f g : ℕ} {r s : ℝ}
    (hb : 0 < b) (hf : 0 < f) (hg : 0 < g) (hr : 0<r) (hs : 0<s)
    (h : b ^ 1250 * f ^ 1127 ≤ 268435456 ^ 1250 * g ^ 1127)
    (hxy : g * s ≤ f * r) :
    (b : ℝ) * exp (-0.9016 * log r) ≤ 268435456 * exp (-0.9016 * log s) := by
  have hc : (b : ℝ) ^ 1250 * (f : ℝ) ^ 1127 ≤ 268435456 ^ 1250 * (g : ℝ) ^ 1127 :=
    by exact_mod_cast h
  have h₁ := log_le_log (by positivity) hc
  have h₂ := log_le_log (by positivity) hxy
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at h₁
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h₂
  push_cast at h₁
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_exp]
  linarith only [h₁,h₂]

theorem at_one (hw : ∀ i, 1 ≤ W i ∧ W i < 2^27) (x : ℕ) : 1 ≤ cap W x 1 := by
  simp only [cap,log_one,mul_zero,exp_zero,mul_one]
  exact_mod_cast (hw (x/3)).1

theorem split (c : RowTable W) (hw : ∀ i, 1 ≤ W i ∧ W i < 2^27)
    (a : Node v) (hx : 2 < a.x) {m : ℝ} (hm : 0<m) (hu : m ≤ 1)
    (hc : m ≤ cap W a.x a.r) :
    m ≤ cap W a.left.x a.left.r ∨
    ∃ (b : Node v) (d : ℕ) (q : ℝ), Side a b d ∧ 1/220 ≤ q ∧ q < 1 ∧
      m*q ≤ cap W a.left.x a.left.r ∧ m*(1-q) ≤ cap W b.x b.r := by
  have hr : 0<a.r := zero_lt_one.trans_le a.path.interval.1
  have hmain : 76917044 * exp (-0.9016 * log a.r) ≤
      268435456 * exp (-0.9016 * log (4*a.r)) := by
    exact_mod_cast coeff (b:=76917044) (f:=4) (g:=1) (by decide) (by decide) (by decide)
      hr (by positivity : 0<4*a.r) (by decide +kernel) (by norm_num)
  have hp := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (raw W (4*a.x)))
  rcases c.expand a.path.trace.2 with h|⟨h₁,y,b,f,sy,hy,hf,hb,hbf,h₂⟩
  · left
    have g : 268435456 * (raw W a.x : ℝ) ≤ 76917044 * raw W (4*a.x) := by exact_mod_cast h
    apply hc.trans
    simp only [cap,Node.left]
    linarith only [hp,mul_le_mul_of_nonneg_right g (exp_pos (-0.9016 * log a.r)).le]
  obtain ⟨d,hd,du,p⟩ := a.path.branch sy
  let z : Node v := ⟨_,_,_,_,_,p⟩
  have side : Side a z d := ⟨hd,du,rfl,rfl,rfl,rfl⟩
  have hf' : 2^d ≤ f := by
    obtain ⟨my,t,i,hi,ho,ht,ey⟩ := sy
    have eq : d=1+i := by
      have parity {w x j e r i} (l : Path v w x j e r) (t : w=i::a.word)
          (u : 1 ≤ i) : x%2=2-i := by
        cases l <;> simp at t <;> (try simp only [Nat.odd_iff] at *) <;> omega
      have hp' := parity p rfl hd
      rw [Nat.odd_iff] at ho
      interval_cases i <;> norm_num at ey <;> omega
    rw [eq]
    by_contra! bad
    have l := Nat.mul_le_mul_right a.x (Nat.succ_le_of_lt bad)
    rw [Nat.succ_mul] at l
    interval_cases i <;> norm_num at ey l <;> omega
  have hz := coeff hb hf (by decide : 0<3) hr
    (by positivity : 0<(2:ℝ)^d*a.r/3) hbf (by
      have u := mul_le_mul_of_nonneg_right (show (2:ℝ)^d ≤ f by exact_mod_cast hf') hr.le
      push_cast; linarith)
  have h3 : 268435456*(raw W a.x:ℝ) ≤ 220*(76917044*raw W (4*a.x)) := by exact_mod_cast h₁
  have h4 : 268435456*(raw W a.x:ℝ) ≤ 76917044*raw W (4*a.x)+b*raw W y := by exact_mod_cast h₂
  have lo : m ≤ 220*cap W a.left.x a.left.r := by
    simp only [cap,Node.left] at hc ⊢
    linarith only [hc,hp,mul_le_mul_of_nonneg_right h3 (exp_pos (-0.9016 * log a.r)).le]
  by_cases ge : m ≤ cap W a.left.x a.left.r
  · exact Or.inl ge
  let q := cap W a.left.x a.left.r / m
  have hq : 1/220 ≤ q := (le_div_iff₀ hm).2 (by linarith)
  have mq : m*q=cap W a.left.x a.left.r := mul_div_cancel₀ _ hm.ne'
  refine Or.inr ⟨z,d,q,side,hq,(div_lt_one hm).2 (lt_of_not_ge ge),mq.le,?_⟩
  rw [mul_sub,mul_one,mq,side.r]
  rcases le_total ((2:ℝ)^d*a.r/3) 1 with k|k
  · rw [max_eq_left k]
    exact le_trans (by linarith only [hu,lo,hm]) (at_one hw _)
  rw [max_eq_right k]
  change m-cap W (4*a.x) (4*a.r) ≤ cap W y _
  unfold cap at hc ⊢
  linarith only [hc,hp,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (raw W y)),
    mul_le_mul_of_nonneg_right h4 (exp_pos (-0.9016*log a.r)).le]

#print axioms split
end
end R119
end
