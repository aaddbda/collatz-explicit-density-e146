import Law99
open R98 R97 R93 ZMod Finset
noncomputable section
namespace R99
variable {s : ℕ}

lemma blocks (q n : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (q*n), f i = ∑ a ∈ range n, ∑ b : Fin q, f (q*a+b.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun b => f (q*n+b)) q).symm

lemma blocked (q n : ℕ) (_hq : 0<q) (F : ℕ → ℂ) (f : G s → ℂ) (z : G s)
    (h : ∀ a, ∑ b : Fin q, f (z+↑(a+b.val:ℕ)) = q*F a) :
    shift (q*n) f z =
      (∑ a ∈ range n, ∑ d ∈ range (q*n), F (q*a+d))/((n:ℂ)*(q*n)) := by
  unfold shift triangleAvg
  rw [blocks q n]
  have e (a d : ℕ) : ∑ b : Fin q, f (z+(↑(q*a+b.val:ℕ)+(d:G s))) = q*F (q*a+d) := by
    rw [← h]
    refine sum_congr rfl fun b _ => ?_
    rw [← Nat.cast_add,show q*a+b.val+d=q*a+d+b.val by omega]
  simp_rw [sum_comm (s:= (univ:Finset (Fin q))) (t:=range (q*n)),e,← mul_sum]
  push_cast
  by_cases a : n=0
  · simp [a]
  · field_simp

lemma shiftConst (m : ℕ) (hm : 0<m) (c : ℂ) (z : G s) :
    shift m (fun _ => c) z = c := by
  simp [shift,triangleAvg]
  field_simp
  exact mul_div_cancel_left₀ c (show (m:ℂ) ≠ 0 by exact_mod_cast hm.ne')

lemma shiftGate (n : ℕ) (hn : 0<n) (z : G (s+1)) :
    shift (3*n) (gate (fun _ => 1)) z = 1 := by
  have h (a : ℕ) : ∑ b : Fin 3, gate (s:=s) (fun _ => 1) (z+↑(a+b.val:ℕ)) = (3:ℂ)*1 := by
    have e (i : ℕ) : (z+(i:G (s+1))).val%3 = (z.val+i)%3 := by
      rw [val_add,val_natCast,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
      rw [Nat.add_mod,Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega)),← Nat.add_mod]
    simp only [Fin.sum_univ_three,gate,e]
    norm_num
    split_ifs <;> first | omega | norm_num
  rw [blocked 3 n (by decide) (fun _ => 1) _ _ (by simpa only [Nat.cast_ofNat] using h)]
  simp
  omega

lemma mass (p : Param) (I J n k m : ℕ) (hi : 0<I) (hj : 0<J) (hm : 0<m) :
    obs (law p I (3*J) n k m) (fun _ => 1) = 1 := by
  induction n generalizing k m with
  | zero =>
    rw [law,startObs]
    simp_rw [shiftConst m hm]
    exact shiftConst I hi 1 (0:G (k+1))
  | succ n ih =>
    rw [law,nextObs,show shift m (fun _ : G (k+1) => (1:ℂ)) = fun _ => 1 from funext (shiftConst m hm 1)]
    have t := ih (k+1) (3*J) (by positivity)
    cases n with
    | zero =>
      rw [law,startObs] at t ⊢
      simpa only [shiftGate J hj,shiftConst _ (by positivity : 0<3*J)] using t
    | succ n =>
      rw [law,nextObs] at t ⊢
      rw [show shift (3*J) (gate (fun _ : G (k+1) => 1)) = fun _ => 1 from funext (shiftGate J hj)]
      simpa only [show shift (3*J) (fun _ : G (k+2) => (1:ℂ)) = fun _ => 1 from funext (shiftConst _ (by positivity) 1)] using t
