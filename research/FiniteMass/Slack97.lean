import Final97
open R91 R93 R95 R96 Finset
noncomputable section
namespace R97

def Relaxed (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k))) :=
  ∀ b x, avg (fun i => (rho D h k (K b) x i-1)^2) ≤ 29/1000000

theorem slack (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k))) (hd : h+k+2 = grid 0) (hk : k+2=410) (mix : ∀ b, Mix (K b)) (e : Relaxed D h k K) :
    Low D h k K (actual h k) := by
  intro b x
  refine le_trans ?_ (lower _ h k hd _ (mix b) x)
  let p := marg h k
  let r := rho D h k (K b) x
  have u (i : I k) : (4880-322)*p i - 2440^2*(r i-1)^2 ≤ 4880*(r i*p i) := by
    have t : p i ≤ 322 := boundSub h hk _
    have v : 0 ≤ p i := posSub _ _
    nlinarith only [mul_le_mul_of_nonneg_right t v,sq_nonneg (p i + 2440*(r i-1))]
  have a := mono u
  have l : 53734/100000 ≤ avg p := by
    unfold p
    rw [meanSub,hd]
    linarith only [charge,cert7]
  have z : avg (fun i => (r i-1)^2) ≤ 29/1000000 := e b x
  change 233/500 ≤ avg (fun i => r i*p i)
  unfold avg at a l z ⊢
  simp only [sum_sub_distrib, ← mul_sum,sub_div,mul_div_assoc] at a
  linarith only [a,l,z]

theorem relaxedGoal (e : Relaxed (high+408+22) high 408 (route (high+408))) : Goal high 408 :=
  onlyLow (slack _ _ _ _ depths.1 rfl (routing _) e)

-- Normalized band budget, counted down from conductor 410.
def cap (i : ℕ) : ℝ := (2 * 3^80 / (25 * 17^36)) * (1 / 3^20)^i

lemma capSum (n : ℕ) : ∑ i ∈ range n, cap i ≤ 6 / 100000000 := by
  have h : ∑ i ∈ range n, cap i ≤ (6 / 100000000:ℝ) * (1 - (1/3^20)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,cap,pow_succ _ n]
      have t : (0:ℝ) ≤ (1/3^20)^n := by positivity
      linarith only [ih,t]
  exact h.trans (by have t : (0:ℝ) ≤ (1/3^20)^n := by positivity
                    linarith only [t])

theorem fromBands (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k)))
    (decomp : ∀ b x, ∃ E : ℕ → ℝ,
      avg (fun i => (rho D h k (K b) x i-1)^2) ≤
        9 * ∑ i ∈ range 195, E i ∧ ∀ i < 195, E i ≤ cap i) : Energy D h k K := by
  intro b x
  obtain ⟨E,a,u⟩ := decomp b x
  have t := (sum_le_sum (s := range 195) (fun i hi => u i (mem_range.mp hi))).trans (capSum 195)
  exact a.trans (by linarith only [t])
#print axioms slack
#print axioms relaxedGoal
#print axioms fromBands
