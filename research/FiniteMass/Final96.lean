import Window96
open CollatzPosDens R91 R93 R95 Finset
open scoped ENNReal Classical
noncomputable section
namespace R96

def raw (w : Word) := beta ((nums w).take (grid 24)) ≤ 1 ∧ pair w
def baseMass : ℝ := 9*(P (grid 0) raw).toReal

lemma charge : baseMass ≤ 9*(P (grid 0) selectW).toReal + 37/100000 := by
  let b := fun w : Word => ¬ clocks (nums w)
  let z := fun w : Word => miss (w.take 410)
  have m : P (grid 0) z ≤ ENNReal.ofReal (2/50000) := by
    unfold z
    rw [front (show 410 ≤ grid 0 by decide)]
    exact window
  have s : P (grid 0) raw ≤ P (grid 0) (fun w => selectW w ∨ b w ∨ z w) := by
    unfold P
    apply ENNReal.tsum_le_tsum
    intro w
    have h : raw w.val → selectW w.val ∨ b w.val ∨ z w.val := by
      unfold raw selectW accept b z miss
      tauto
    split
    · rename_i t
      rw [ite_eq_left (h t)]
    · exact bot_le
  have u := s.trans ((unionP _ _ _).trans (add_le_add le_rfl
    ((unionP _ b z).trans (add_le_add clocks96 m))))
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _,ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩) u
  rw [ENNReal.toReal_add (fin _ _) (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at r
  unfold baseMass
  linarith

theorem oldMass (a : 478/1000 ≤ baseMass) : Mass := by unfold Mass; linarith [charge]

theorem strong (D h k : ℕ) (hd : h+k+2 = grid 0) (hk : k+2=410)
    (K : Branch → Kernel (X D) (X (h+k))) (mix : ∀ b, Mix (K b))
    (m : 5315/10000 ≤ baseMass) (e : Energy D h k K) (b : Branch) (x : X D) :
    521/1000 ≤ baseline D h k (K b) (actual h k) x := by
  apply le_trans _ (lower D h k hd _ (mix b) x)
  let p := marg h k
  let r := rho D h k (K b) x
  have u (i : I k) : (34000-322)*p i - 17000^2*(r i-1)^2 ≤ 34000*(r i*p i) := by
    have t : p i ≤ 322 := boundSub h hk _
    have b : 0 ≤ p i := posSub _ _
    nlinarith only [mul_le_mul_of_nonneg_right t b,sq_nonneg (p i + 17000*(r i-1))]
  have a := mono u
  have l : 531/1000 ≤ avg p := by
    unfold p
    rw [meanSub,hd]
    linarith [charge]
  have z : avg (fun i => (r i-1)^2) ≤ 54/100000000 := e b x
  change 521/1000 ≤ avg (fun i => r i*p i)
  unfold avg at a l z ⊢
  simp only [sum_sub_distrib, ← mul_sum,sub_div,mul_div_assoc] at a
  linarith only [a,l,z]

def Guarantee (D h k : ℕ) (K : Branch → Kernel (X D) (X (h+k))) :=
  ∀ b x, 521/1000 ≤ baseline D h k (K b) (actual h k) x

theorem boosted (h k : ℕ) (hd : h+k+2=grid 0) (hk : k+2=410) :
    5315/10000 ≤ baseMass → PathBound h k →
      Guarantee (h+k+22) h k (route (h+k)) :=
  strong _ h k hd hk (route (h+k)) (routing (h+k))

def Goal (h k : ℕ) := Both (h+k+22) h k steps (route (h+k)) (actual h k)
theorem done96 (m : 478/1000 ≤ baseMass) (e : PathBound high 408) : Goal high 408 :=
  onlyLow (low _ _ depths.1 rfl (oldMass m) e)
#print axioms charge
#print axioms boosted
#print axioms done96
