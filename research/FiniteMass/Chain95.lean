import Law
open CollatzPosDens Finset R94 R93
noncomputable section
namespace R95
variable {d m n : ℕ}
theorem nested (hn : 2^55 ≤ n) (hm : 2^55 ≤ m) (h : m ≤ n) (x : G n) :
    fiberAvg h (Q n) x ≤ Q m (residueReduction h x) + D m (residueReduction h x) := by
  rw [law hn,law hm]
  exact nestedD h x

def sep (n i : ℕ) := (2:ℝ)^55 ≤ (n:ℝ)*(95/100)^i
def budget95 (i : ℕ) := ∑ k ∈ range i, (20500000:ℝ)*(863/1000)^k
structure Stage (j : n ≤ d+2) where
  i : ℕ
  z : G n → ℝ
  err : G d → ℝ
  spread : 0 < i → sep n (i-1)
  major : ∀ x, lift j (Q n) x + lift j (D n) x ≤ 6767925125 + lift j z x + err x
  energy : avg (fun x => lift j z x ^ 2) ≤ budget95 i
  nonneg : ∀ x, 0 ≤ err x
  rare : avg err ≤ (i+1:ℝ)*(9/2^133)

lemma tailError (j : n ≤ d+2) (hn : 2^55 ≤ n) :
    avg (lift j (D n)) ≤ 9/2^133 := by
  apply (upper j (by omega) _ (fun x => by unfold D dens; positivity)).trans
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (badBound hn) (by norm_num)

def start (j : n ≤ d+2) (hn : 2^55 ≤ n) (he : n ≤ 2^55) : Stage j where
  i := 0
  z := fun _ => 0
  err := lift j (D n)
  spread := by simp
  major x := by
    simp only [lift,add_zero]
    exact add_le_add_left (coarseAt hn he _) _
  energy := by simp [lift,avg,budget95]
  nonneg x := by unfold lift D dens; positivity
  rare := by simpa using tailError j hn

lemma growth (hn : 2^55 ≤ n) (hs : 0 < i → sep (v n) (i-1))
    (hi : 0 < i → 2^55 < v n) : sep n i := by
  cases i with
  | zero => simpa [sep] using (show (2:ℝ)^55 ≤ n by exact_mod_cast hn)
  | succ i =>
    have u := hs (Nat.succ_pos _)
    have z := hi (Nat.succ_pos _)
    have hv : (v n:ℝ)*100 ≤ 95*n := by
      exact_mod_cast (show v n *100 ≤ 95*n by unfold v at *; omega)
    unfold sep at *
    rw [pow_succ (95/100:ℝ) i,mul_comm _ (95/100),← mul_assoc]
    exact u.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

lemma combineSq (f g : G d → ℝ) (a : avg (fun x => f x * g x) = 0) :
    avg (fun x => (f x+g x)^2) = avg (fun x => f x^2) + avg (fun x => g x^2) := by
  unfold avg at *
  simp only [add_sq',mul_assoc,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  linarith

def step (j : n ≤ d+2) (hn : 2^55 ≤ n) (s : Stage ((vm hn).trans j))
    (hs : sep n s.i) : Stage j where
  i := s.i+1
  z y := s.z (residueReduction (vm hn) y) + Z hn y
  err x := s.err x + lift j (D n) x
  spread _ := hs
  major x := by
    have p := s.major x
    have a := nested hn (show 2^55 ≤ v n by unfold v; omega) (vm hn)
      (residueReduction j (embed x))
    unfold lift at *
    unfold Z R94.band
    simp only [residueReduction_residueReduction] at a ⊢
    linarith only [a,p]
  energy := by
    have r := orth (vm hn) j (by unfold v; omega) (Q n) s.z
    have e : lift j (fun y => s.z (residueReduction (vm hn) y) + Z hn y) =
        fun x => lift ((vm hn).trans j) s.z x + lift j (Z hn) x := by
      funext x
      simp only [lift,residueReduction_residueReduction]
    rw [e,combineSq _ (lift j (Z hn)) r,budget95,sum_range_succ]
    exact add_le_add s.energy (R93.decay _ _ _ (by exact_mod_cast (show 0 < n by omega)) hs (cost j hn))
  nonneg x := add_nonneg (s.nonneg x) (by unfold lift D dens; positivity)
  rare := by
    have a := s.rare
    have b := tailError j hn
    unfold avg at *
    rw [sum_add_distrib,add_div]
    push_cast
    linarith

theorem build (j : n ≤ d+2) (hn : 2^55 ≤ n) :
    ∃ s : Stage j, 0 < s.i → 2^55 < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases a : n ≤ 2^55
    · exact ⟨start j hn a, by simp [start]⟩
    obtain ⟨s,hs⟩ := ih (v n) (by unfold v; omega) ((vm hn).trans j) (by unfold v; omega)
    exact ⟨step j hn s (growth hn s.spread hs), fun _ => by omega⟩

set_option exponentiation.threshold 2000 in
lemma count (j : n ≤ d+2) (s : Stage j) (hn : n ≤ grid 0) : s.i ≤ 494 := by
  by_contra! e
  have a := s.spread (by omega)
  have r : (95/100:ℝ)^(s.i-1) ≤ (95/100:ℝ)^494 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have b := mul_le_mul (show (n:ℝ) ≤ grid 0 by exact_mod_cast hn) r
    (by positivity) (by positivity)
  exact (a.trans b).not_gt (by norm_num [grid])

theorem collapse (j : n ≤ d+2) (hn : 2^55 ≤ n) (he : n ≤ grid 0) :
    ∃ z e : G d → ℝ,
    (∀ x, lift j (Q n) x + lift j (D n) x ≤ 6767925125 + z x + e x) ∧
    avg (fun x => z x ^ 2) ≤ 150000000 ∧
    (∀ x, 0 ≤ e x) ∧ avg e ≤ 495*(9/2^133) := by
  obtain ⟨s,_⟩ := build j hn
  refine ⟨_,_,s.major,s.energy.trans (total s.i),s.nonneg,s.rare.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (by linarith [show (s.i:ℝ) ≤ 494 by exact_mod_cast count j s he]) (by positivity)

theorem moment95 (d N k : ℕ) (hn : 2^55 ≤ d+2) (he : d+2 ≤ grid 0)
    (top : ∀ x, fieldX d N k x ≤ Q (d+2) (embed x) + D (d+2) (embed x))
    (cap : ∀ x, fieldX d N k x ≤ 2^60) :
    avg (fun x => fieldX d N k x ^ 2) < 84000^2 := by
  obtain ⟨z,e,h,l,p,b⟩ := collapse (d := d) le_rfl hn he
  let f := fieldX d N k
  have t (x : G d) : f x ≤ 6767925125 + z x + e x := by
    apply (top x).trans
    simpa only [lift,residueReduction_self] using h x
  have a := mono (fun x => young (f x) (z x) (e x) (positive _ _ _ x) (t x))
  have r := mono (fun x => mul_le_mul_of_nonneg_right (cap x) (p x))
  have m := massMean d N k
  unfold f at a
  unfold avg at a l m r b ⊢
  simp only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc] at a r
  linarith only [a,l,m,r,b]
#print axioms collapse
#print axioms moment95
