import Mix96
open CollatzPosDens Finset R91 R93 R95
noncomputable section
namespace R96
variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

def rho (D h k : ℕ) (K : Kernel (X D) (X (h+k))) (x : X D) (i : I k) :=
  (Fintype.card (I k):ℝ) * K.run
    (fun v => if (splitD h k v).1 = i then 1 else 0) x

theorem represent (D h k : ℕ) (K : Kernel (X D) (X (h+k))) (mix : Mix K) (x : X D) :
    K.run (fun v => marg h k (splitD h k v).1) x =
    avg (fun i => rho D h k K x i * marg h k i) := by
  let f := fun i : I k => fun v => if (splitD h k v).1 = i then (1:ℝ) else 0
  have p := mix k (marg h k) f x
  simp only [f,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true] at p
  rw [p]
  unfold avg rho
  simp only [mul_assoc,← mul_sum]
  rw [mul_div_cancel_left₀ _ (by positivity)]
  apply sum_congr rfl
  intros; exact mul_comm _ _

lemma km {K : Kernel U V} {f g : V → ℝ} (u : ∀ x, f x ≤ g x) (x : U) :
    K.run f x ≤ K.run g x := by
  by_contra! h
  obtain ⟨y,_,p⟩ := K.attainable (fun z => f z - g z) x 0 (by rw [K.sub]; linarith)
  exact (sub_nonpos.mpr (u y)).not_gt p

lemma lower (D h k : ℕ) (hd : h+k+2 = grid 0) (K : Kernel (X D) (X (h+k))) (mix : Mix K) (x : X D) :
    avg (fun i => rho D h k K x i * marg h k i) ≤
      baseline D h k K (actual h k) x := by
  rw [← represent _ _ _ K mix]
  apply km
  intro v
  unfold marg proj actual
  apply mono
  exact fun y => retain hd _ _ (by have : 5 ≤ grid 0 := by decide
                                   omega)

lemma young96 {k : ℕ} (r p : I k → ℝ) (lo : ∀ i, 0 ≤ p i) (hi : ∀ i, p i ≤ 322)
    (mass : 477/1000 ≤ avg p) (en : avg (fun i => (r i-1)^2) ≤ 54/100000000) :
    467/1000 ≤ avg (fun i => r i * p i) := by
  have u (i : I k) : (34000-322)*p i - 17000^2*(r i-1)^2 ≤ 34000*(r i*p i) := by
    nlinarith only [mul_le_mul_of_nonneg_right (hi i) (lo i),sq_nonneg (p i + 17000*(r i-1))]
  have a := mono u
  unfold avg at *
  simp only [sum_sub_distrib, ← mul_sum,sub_div,mul_div_assoc] at a
  linarith only [a,en,mass]

def Mass := 477/1000 ≤ 9*(P (grid 0) selectW).toReal
def Energy (D h k : ℕ) (P : Branch → Kernel (X D) (X (h+k))) := ∀ b x, avg (fun i => (rho D h k (P b) x i-1)^2) ≤ 54/100000000
theorem branch (D h k : ℕ) (hd : h+k+2 = grid 0) (hk : k+2=410)
    (P : Branch → Kernel (X D) (X (h+k))) (mix : ∀ b, Mix (P b))
    (m : Mass) (e : Energy D h k P) (b : Branch) (x : X D) :
    467/1000 ≤ baseline D h k (P b) (actual h k) x := by
  apply le_trans _ (lower D h k hd _ (mix b) x)
  apply young96 _ _ (posSub h) (boundSub h hk) _ (e b x)
  rw [meanSub,hd]
  exact m

theorem routeLow (D h k : ℕ) (hd : h+k+2 = grid 0) (hk : k+2=410)
    (P : Branch → Kernel (X D) (X (h+k))) (mix : ∀ b, Mix (P b))
    (m : Mass) (e : Energy D h k P) : Low D h k P (actual h k) := by
  intro b x
  exact le_trans (by norm_num : (233:ℝ)/500 ≤ 467/1000)
    (branch D h k hd hk P mix m e b x)

def PathBound (h k : ℕ) := Energy (h+k+22) h k (route (h+k))
theorem low (h k : ℕ) (hd : h+k+2 = grid 0) (hk : k+2=410) :
    Mass → PathBound h k → Low (h+k+22) h k (route (h+k)) (actual h k) :=
  routeLow _ h k hd hk (route (h+k)) (routing (h+k))
#print axioms low
