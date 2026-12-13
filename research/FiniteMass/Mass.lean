import Transfer93
open R91 Finset
noncomputable section
namespace R93
def beta : List ℕ → ℚ
  | [] => 0
  | i::w => (1+3*beta w)/2^i

lemma betaPos (w : List ℕ) : 0 ≤ beta w := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => rw [beta]; positivity

lemma betaTake (w v : List ℕ) (k : ℕ) (h : w.length ≤ k) :
    beta w ≤ beta ((w++v).take k) := by
  induction w generalizing k with
  | nil => exact betaPos _
  | cons i w ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.cons_append,List.take_succ_cons,beta]
      have := ih k (by simpa using h)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

-- The 25 grid endpoints g₀,...,g₂₄ are read in decreasing order.
def grid : ℕ → ℕ
  | 0 => 3518810501581751276887196938
  | n+1 => 9*grid n/10
lemma firstCut : 5 ≤ grid 24 := by decide

def clock (w : List ℕ) (l r : ℕ) : Prop :=
  let n := r-l
  let t := ((w.drop l).take n).sum
  ((t:ℤ)-2*n)^2 ≤ 400*(n:ℤ)
def clocks (w : List ℕ) : Prop :=
  clock w 0 (grid 24) ∧ ∀ i : Fin 24, clock w (grid (i.val+1)) (grid i.val)

def residue (d : ℕ) : List ℕ → X d
  | [] => 0
  | i::w => (↑(ZMod.unitOfCoprime (2^i)
      ((show Nat.Coprime 2 3 by decide).pow i d))⁻¹ : X d) * (1+3*residue d w)

open scoped Classical in
def atom (h : ℕ) (w : List ℕ) (x : X h) : ℝ :=
  if beta (w.take (grid 24)) ≤ 1 ∧ clocks w ∧ (residue (h+2) w).val % 9 = 1 ∧
      x = ((residue (h+2) w).val / 9 : ℕ) then (3:ℝ)^(h+2) else 0

lemma atomBound (h : ℕ) (w : List ℕ) : avg (atom h w) ≤ 9 := by
  classical
  let a : X h := ↑((residue (h+2) w).val / 9 : ℕ)
  have t : ∀ x, atom h w x ≤ if x = a then (3:ℝ)^(h+2) else 0 := by
    intro x
    unfold atom a
    split_ifs with e b <;> first | exact le_rfl | solve | positivity | exact (b e.2.2.2).elim
  apply (mono t).trans
  unfold avg
  rw [sum_ite_eq', ite_eq_left (mem_univ _), ZMod.card, pow_add]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]
  norm_num

variable {A : Type} [Fintype A] [Nonempty A]
def draw (r : ℝ) : ℕ → (ℕ → A → ℝ) → A → ℝ
  | 0, _, _ => 0
  | n+1, f, x => (1-r)*f 0 x + r*draw r n (fun i => f (i+1)) x

lemma drawStep (r : ℝ) (n : ℕ) (f : ℕ → A → ℝ) :
    avg (draw r (n+1) f) = (1-r)*avg (f 0)+r*avg (draw r n (fun i => f (i+1))) := by
  simpa only [draw, add_zero] using
    linear (f 0) (draw r n (fun i => f (i+1))) (1-r) r 0

lemma drawCap (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) (f : ℕ → A → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ i, avg (f i) ≤ b) : avg (draw r n f) ≤ b := by
  induction n generalizing f with
  | zero => simpa [avg,draw] using hb
  | succ n ih =>
    rw [drawStep]
    have a := ih (fun i => f (i+1)) (fun _ => h _)
    nlinarith only [mul_le_mul_of_nonneg_left a hr,
      mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.mpr hr')]

def tail (h N : ℕ) : ℕ → List ℕ → X h → ℝ
  | 0, w => atom h w
  | n+1, w => draw (1/2) N (fun i => tail h N n (w++[i+1]))

lemma capTail (h N n : ℕ) (w : List ℕ) : avg (tail h N n w) ≤ 9 := by
  induction n generalizing w with
  | zero => exact atomBound _ _
  | succ n ih =>
    rw [tail]
    exact drawCap _ (by norm_num) (by norm_num) _ _ _ (by norm_num) (fun _ => ih _)

lemma dead (h N n : ℕ) (w : List ℕ) (l : w.length ≤ 5) (b : 1 < beta w)
    (v : List ℕ := []) : avg (tail h N n (w++v)) ≤ 0 := by
  induction n generalizing v with
  | zero =>
    have t := b.trans_le (betaTake w v _ (l.trans firstCut))
    simp [tail,atom,t.not_ge,avg]
  | succ n ih =>
    rw [tail]
    apply drawCap _ (by norm_num) (by norm_num) _ _ _ le_rfl
    intro i
    rw [List.append_assoc]
    exact ih _

lemma cap3 (h N n : ℕ) (w : List ℕ) (a b c : ℝ)
    (ha : avg (tail h (N+3) n (w++[1])) ≤ a)
    (hb : avg (tail h (N+3) n (w++[2])) ≤ b)
    (hc : avg (tail h (N+3) n (w++[3])) ≤ c) :
    avg (tail h (N+3) (n+1) w) ≤ (4*a+2*b+c+9)/8 := by
  rw [tail, drawStep, drawStep, drawStep]
  have t := drawCap (1/2) (by norm_num) (by norm_num) N
    (fun i => tail h (N+3) n (w++[i+1+1+1+1])) 9 (by norm_num) (fun _ => capTail _ _ _ _)
  linarith only [t,ha,hb,hc]

lemma sharpen (h N n : ℕ) : avg (tail h (N+3) (n+3) [2,2]) ≤ 9-243/64 := by
  have a := cap3 h N n [2,2,1,2] 0 0 0
    (dead _ _ _ [2,2,1,2,1] (by decide) (by norm_num [beta]) [])
    (dead _ _ _ [2,2,1,2,2] (by decide) (by norm_num [beta]) [])
    (dead _ _ _ [2,2,1,2,3] (by decide) (by norm_num [beta]) [])
  have b := cap3 h N n [2,2,2,1] 0 9 9
    (dead _ _ _ [2,2,2,1,1] (by decide) (by norm_num [beta]) [])
    (capTail _ _ _ _) (capTail _ _ _ _)
  have c := cap3 h N (n+1) [2,2,1] 0 _ 9
    (dead _ _ _ [2,2,1,1] (by decide) (by norm_num [beta]) []) a (capTail _ _ _ _)
  have d := cap3 h N (n+1) [2,2,2] _ 9 9 b (capTail _ _ _ _) (capTail _ _ _ _)
  exact (cap3 h N (n+2) [2,2] _ _ 9 c d (capTail _ _ _ _)).trans (by norm_num)

def fieldX (h N n : ℕ) (x : X h) : ℝ :=
  1/12 * draw (1/4) (N+3) (fun i => tail h (N+3) (n+3) [2,2+2*i]) x +
  1/24 * draw (1/4) (N+3) (fun i => tail h (N+3) (n+3) [4,1+2*i]) x

theorem massMean (h N n : ℕ) : avg (fieldX h N n) ≤ 909/1024 := by
  let f := fun i => tail h (N+3) (n+3) [2,2+2*i]
  let g := fun i => tail h (N+3) (n+3) [4,1+2*i]
  have t := linear (draw (1/4) (N+3) f) (draw (1/4) (N+3) g) (1/12) (1/24) 0
  simp only [add_zero] at t
  unfold fieldX
  rw [t,drawStep]
  have a : avg (f 0) ≤ 9-243/64 := sharpen _ _ _
  have b := drawCap (1/4) (by norm_num) (by norm_num) (N+2)
    (fun i => f (i+1)) 9 (by norm_num) (fun _ => capTail _ _ _ _)
  have c := drawCap (1/4) (by norm_num) (by norm_num) (N+3) g 9 (by norm_num)
    (fun _ => capTail _ _ _ _)
  linarith only [a,b,c]
#print axioms massMean
end R93
