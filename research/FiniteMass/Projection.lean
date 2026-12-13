import Words94
import CollatzPosDens.Mixing.MxPushforward
open CollatzPosDens Finset R93
noncomputable section
namespace R95
abbrev G := ResidueGroup
variable {d m n : ℕ}

def embed (x : G d) : G (d+2) := ↑(1+9*x.val : ℕ)
lemma eval (x : G d) : (embed x).val = 1+9*x.val := by
  rw [embed,ZMod.val_natCast,Nat.mod_eq_of_lt]
  have h := x.val_lt
  rw [pow_add]
  omega

def allowed {n : ℕ} (x : G n) := x.val % 9 = 1
instance {x : G n} : Decidable (allowed x) := by unfold allowed; infer_instance

lemma push (f : G (d+2) → ℝ) :
    avg (fun x : G d => f (embed x)) =
    9*avg (fun x => if allowed x then f x else 0) := by
  have eq : ∑ x : G d, f (embed x) = ∑ y : G (d+2) with allowed y, f y := by
    apply sum_bij' (fun x _ => embed x) (fun y _ => ↑(y.val/9:ℕ))
    · intro x _
      apply mem_filter.mpr; exact ⟨mem_univ _, by unfold allowed; rw [eval]; omega⟩
    · intro y _
      exact mem_univ _
    · intro x _
      rw [eval, show (1+9*x.val)/9 = x.val by omega, ZMod.natCast_zmod_val]
    · intro y hy
      have a : y.val%9=1 := (mem_filter.mp hy).2
      have b := y.val_lt
      have e := pow_add (3:ℕ) d 2
      apply ZMod.val_injective
      rw [eval,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
      omega
    · intros; rfl
  unfold avg
  rw [eq,sum_filter,ZMod.card,ZMod.card]
  push_cast
  rw [pow_add (3:ℝ)]
  field_simp
  norm_num

lemma pushLow (hm : 2 ≤ m) (h : m ≤ n) (x : G n) :
    allowed (residueReduction h x) ↔ allowed x := by
  unfold allowed
  rw [val_residueReduction, Nat.mod_mod_of_dvd _ (show 9 ∣ 3^m from pow_dvd_pow 3 hm)]

lemma uniform (h : m ≤ n) (f : G m → ℝ) :
    avg (fun x => f (residueReduction h x)) = avg f := by
  unfold avg
  rw [← sum_fiberwise univ (residueReduction h)]
  have e (y : G m) : ∑ x : G n with residueReduction h x = y, f (residueReduction h x) =
      (3:ℝ)^(n-m)*f y := by
    rw [sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2, sum_const,
        card_filter_residueReduction_eq, nsmul_eq_mul]
    push_cast
    rfl
  simp_rw [e]
  rw [← mul_sum,ZMod.card,ZMod.card]
  push_cast
  rw [show (3:ℝ)^n = 3^(n-m)*3^m by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

def lift (h : m ≤ d+2) (f : G m → ℝ) (x : G d) := f (residueReduction h (embed x))

lemma restrict (h : m ≤ d+2) (hm : 2 ≤ m) (f : G m → ℝ) :
    avg (lift h f) = 9*avg (fun y => if allowed y then f y else 0) := by
  unfold lift
  rw [push (fun y => f (residueReduction h y)), ← uniform h (fun y => if allowed y then f y else 0)]
  simp_rw [pushLow hm h]

lemma upper (h : m ≤ d+2) (hm : 2 ≤ m) (f : G m → ℝ) (hf : ∀ y, 0 ≤ f y) :
    avg (lift h f) ≤ 9*avg f := by
  rw [restrict h hm]
  exact mul_le_mul_of_nonneg_left (mono fun y => by split <;> simp [hf]) (by norm_num)
#print axioms upper

lemma transport (h : m ≤ n) (f : G n → ℝ) (g : G m → ℝ) :
    avg (fun x => g (residueReduction h x) * fiberAvg h f x) =
    avg (fun x => g (residueReduction h x) * f x) := by
  let p := fun x => g (residueReduction h x) * f x
  have e (x : G n) : g (residueReduction h x) * fiberAvg h f x = fiberAvg h p x := by
    unfold fiberAvg p
    rw [mul_left_comm, mul_sum]
    congr 1
    exact sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])
  simp_rw [e]
  have a := residueAvg_fiberAvg h p
  unfold residueAvg at a
  unfold avg
  rw [ZMod.card]
  exact congrArg (fun z : ℝ => z / ↑(3^n:ℕ)) (mul_left_cancel₀ (by positivity) a)

lemma projection (h : m ≤ n) (j : n ≤ d+2) (hm : 2 ≤ m) (f : G n → ℝ) (g : G m → ℝ) :
    avg (fun x => lift (h.trans j) g x * lift j (fiberAvg h f) x) =
    avg (fun x => lift (h.trans j) g x * lift j f x) := by
  have step (p : G n → ℝ) :
      avg (fun x => lift (h.trans j) g x * lift j p x) =
      9*avg (fun y => (if allowed (residueReduction h y) then g (residueReduction h y) else 0)*p y) := by
    rw [← show lift j (fun y => g (residueReduction h y)*p y) =
      fun x => lift (h.trans j) g x * lift j p x by
        funext x; simp only [lift,residueReduction_residueReduction]]
    rw [restrict j (hm.trans h)]
    simp_rw [pushLow hm h, ite_mul, zero_mul]
  rw [step,step]
  exact congrArg (fun z : ℝ => 9*z) (transport h f (fun y => if allowed y then g y else 0))

lemma orth (h : m ≤ n) (j : n ≤ d+2) (hm : 2 ≤ m) (f : G n → ℝ) (g : G m → ℝ) :
    avg (fun x => lift (h.trans j) g x * lift j (R94.band h f) x) = 0 := by
  have a := projection h j hm f g
  unfold avg lift at *
  simp only [R94.band,mul_sub,sum_sub_distrib,sub_div]
  exact sub_eq_zero.mpr a.symm

theorem cost (j : n ≤ d+2) (hn : 2^55 ≤ n) :
    avg (fun x => lift j (R94.Z hn) x ^ 2)^10 * (157*(n:ℝ))^34 ≤
      324^10*(n:ℝ)^5*(535450934240100000:ℝ)^34 := by
  apply le_trans _ (R94.bandEstimate hn)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0 ≤ avg (fun x => lift j (R94.Z hn) x ^ 2) by unfold avg; positivity)
    (upper j (by omega) (fun y => R94.Z hn y ^ 2) (fun _ => sq_nonneg _)) 10) (by positivity)
#print axioms orth
#print axioms cost
