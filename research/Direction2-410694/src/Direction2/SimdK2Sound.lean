import Direction2.SimdK2Core
import Direction2.MultiLift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Soundness of the `K = 2, T = 3` 64-bit SIMD certificate checker

Proves that checking `Direction2.Simd.checkK2 uPkt H = true` for all `H < 19683` and the tip
inequality at `u[1]` yields `Direction2.TableK2 (value 6561 6561 uPkt)`, and hence
`Direction2.PrincipalTable` via `Direction2.TableK2.principal`.
-/

namespace SimdSound

open Finset Direction2.Simd

theorem base_pos : 0 < base := by decide
theorem base_two : base = 2 ^ 64 := by decide +kernel
theorem high_two : high = 2 ^ 63 := by decide +kernel
theorem twice : base = 2 * high := by decide

def vec (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, base ^ i * f i

def digit (X i : ℕ) : ℕ := X / base ^ i % base

def Fits (n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < n, f i < base

theorem bound_pow (n : ℕ) : bound n = base ^ n := by
  rw [bound, Nat.shiftLeft_eq, one_mul, pow_mul, base_two]

theorem vec_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : vec n f = vec n g :=
  sum_congr rfl fun i hi => congrArg (base ^ i * ·) (h i (mem_range.mp hi))

theorem vec_step (n : ℕ) (f : ℕ → ℕ) :
    vec (n + 1) f = f 0 + base * vec n (fun i => f (i + 1)) := by
  rw [vec, vec, sum_range_succ', mul_sum, pow_zero, one_mul, add_comm]
  refine congrArg (f 0 + ·) (sum_congr rfl fun i _ => ?_)
  rw [pow_succ', mul_assoc]

theorem vec_last (n : ℕ) (f : ℕ → ℕ) :
    vec (n + 1) f = vec n f + base ^ n * f n := sum_range_succ _ _

theorem fits_shift {n : ℕ} {f : ℕ → ℕ} (h : Fits (n + 1) f) : Fits n (fun i => f (i + 1)) :=
  fun i hi => h (i + 1) (Nat.succ_lt_succ hi)

theorem vec_lt {n : ℕ} {f : ℕ → ℕ} (h : Fits n f) : vec n f < base ^ n := by
  induction n generalizing f with
  | zero => simp [vec]
  | succ n ih =>
    have ht := Nat.mul_le_mul_left base (ih (fits_shift h))
    have hh := h 0 (Nat.zero_lt_succ n)
    rw [vec_step, pow_succ']
    change base * (_ + 1) ≤ _ at ht
    rw [Nat.mul_add, mul_one] at ht
    omega

theorem vec_digit {n X : ℕ} (h : X < base ^ n) : vec n (digit X) = X := by
  induction n generalizing X with
  | zero =>
    rw [pow_zero] at h
    simp [vec, show X = 0 by omega]
  | succ n ih =>
    have hv : X / base < base ^ n := by
      rw [Nat.div_lt_iff_lt_mul base_pos, ← pow_succ]
      exact h
    have he : (fun i => digit X (i + 1)) = digit (X / base) := by
      funext i
      rw [digit, digit, Nat.div_div_eq_div_mul, pow_succ']
    rw [vec_step, he, ih hv, digit, pow_zero, Nat.div_one, Nat.mod_add_div]

theorem digit_vec {n i : ℕ} {f : ℕ → ℕ} (h : Fits n f) (hi : i < n) : digit (vec n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ n)
    rw [vec_step]
    cases i with
    | zero =>
      rw [digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ base_pos,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (fits_shift h) (Nat.lt_of_succ_lt_succ hi)

theorem digit_lt (X n : ℕ) : Fits n (digit X) :=
  fun _ _ => Nat.mod_lt _ base_pos

theorem digits_eq {n X : ℕ} {f : ℕ → ℕ} (h : X < base ^ n) (he : ∀ i < n, digit X i = f i) :
    X = vec n f := (vec_digit h).symm.trans (vec_congr he)

theorem vec_mul (n c : ℕ) (f : ℕ → ℕ) : c * vec n f = vec n (fun i => c * f i) := by
  rw [vec, vec, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem vec_sum (n : ℕ) (f g : ℕ → ℕ) : vec n f + vec n g = vec n (fun i => f i + g i) := by
  simp only [vec, mul_add, sum_add_distrib]

theorem vec_diff {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) :
    vec n f - vec n g = vec n (fun i => f i - g i) := by
  have hh : vec n (fun i => f i - g i) + vec n g = vec n f := by
    rw [vec_sum]
    exact vec_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem vec_inj {n : ℕ} {f g : ℕ → ℕ} (hf : Fits n f) (hg : Fits n g) (he : vec n f = vec n g) :
    ∀ i < n, f i = g i := by
  intro i hi
  rw [← digit_vec hf hi, ← digit_vec hg hi, he]

theorem series (n : ℕ) : (base - 1) * vec n (fun _ => 1) + 1 = base ^ n := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    rw [vec_last, mul_one, mul_add, pow_succ']
    have hh : base - 1 + 1 = base := Nat.sub_add_cancel base_pos
    have hmul := congrArg (· * base ^ n) hh
    rw [add_mul, one_mul] at hmul
    omega

theorem ones (n : ℕ) : repeatOnes n = vec n (fun _ => 1) := by
  rw [repeatOnes, bound_pow, ← series n, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

theorem copies (c n : ℕ) : c * repeatOnes n = vec n (fun _ => c) := by
  rw [ones, vec_mul]
  simp only [mul_one]

theorem digit_mask (X Y i : ℕ) : digit (X &&& Y) i = digit X i &&& digit Y i := by
  rw [digit, digit, digit, base_two, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem vec_mask {n : ℕ} {f g : ℕ → ℕ} (hf : Fits n f) (hg : Fits n g) :
    vec n f &&& vec n g = vec n (fun i => f i &&& g i) := by
  refine digits_eq ((Nat.and_le_left ..).trans_lt (vec_lt hf)) ?_
  intro i hi
  rw [digit_mask, digit_vec hf hi, digit_vec hg hi]

theorem const_fits {n c : ℕ} (h : c < base) : Fits n (fun _ => c) := fun _ _ => h

theorem top_bit {x : ℕ} (h : x < base) :
    x &&& high = if high ≤ x then high else 0 := by
  have ha : (x &&& high) / high = x / high &&& high / high := by
    rw [high_two, Nat.and_div_two_pow]
  have hb : (x &&& high) % high = x % high &&& high % high := by
    rw [high_two, Nat.and_mod_two_pow]
  have ht := Nat.mod_add_div (x &&& high) high
  rw [ha, hb, Nat.div_self (by decide : 0 < high), Nat.mod_self,
    Nat.and_zero, Nat.and_one_is_mod, zero_add] at ht
  rw [← ht]
  unfold high base at *
  split <;> omega

theorem join_eq (n x y : ℕ) : join n x y = x + base ^ n * y := by
  rw [join, Nat.shiftLeft_eq, pow_mul, ← base_two, mul_comm y]

theorem digit_join_left {n i : ℕ} (x y : ℕ) (hi : i < n) : digit (join n x y) i = digit x i := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ n from hi)
  rw [join_eq, hu, pow_add, pow_succ, mul_assoc, mul_assoc, digit, digit,
    Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos), Nat.add_mul_mod_self_left]

theorem digit_join_right {n : ℕ} {x : ℕ} (hx : x < base ^ n) (y i : ℕ) :
    digit (join n x y) (n + i) = digit y i := by
  rw [join_eq, digit, digit, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos), Nat.div_eq_of_lt hx, zero_add]

theorem join_lt {n x y : ℕ} (hx : x < base ^ n) (hy : y < base ^ n) :
    join n x y < base ^ (n + n) := by
  have h := Nat.mul_le_mul_left (base ^ n) (show y + 1 ≤ base ^ n from hy)
  rw [Nat.mul_add, mul_one] at h
  rw [join_eq, pow_add]
  omega

private theorem bands_lt {a : ℕ} (ha : 2 ≤ a) (b l : ℕ) :
    bands a b l < base ^ (a * b * 2 ^ l) := by
  induction l with
  | zero =>
    rw [bands, bound_pow, pow_zero, mul_one]
    have hl : 0 < base ^ b := Nat.pow_pos base_pos
    exact (show base ^ b - 1 < base ^ b by omega).trans_le
      (Nat.pow_le_pow_right base_pos (Nat.le_mul_of_pos_left b (by omega)))
  | succ l ih =>
    rw [bands, pow_succ, ← mul_assoc, mul_two]
    exact join_lt ih ih

private theorem digit_first (j b : ℕ) :
    digit (bound b - 1) j = if j < b then base - 1 else 0 := by
  rw [bound_pow]
  split
  next h =>
    have hh : base ^ b - 1 = vec b (fun _ => base - 1) := by
      rw [← copies, ones, ← series, Nat.add_sub_cancel]
    rw [hh]
    exact digit_vec (const_fits (by decide)) h
  next h =>
    have hh : base ^ b ≤ base ^ j := Nat.pow_le_pow_right base_pos (by omega)
    have hp : 0 < base ^ b := Nat.pow_pos base_pos
    rw [digit, Nat.div_eq_of_lt (by omega : base ^ b - 1 < base ^ j), Nat.zero_mod]

theorem digit_bands {a b l i j : ℕ} (ha : 2 ≤ a) (hi : i < 2 ^ l) (hj : j < a * b) :
    digit (bands a b l) (a * b * i + j) = if j < b then base - 1 else 0 := by
  induction l generalizing i with
  | zero =>
    rw [pow_zero] at hi
    rw [show i = 0 by omega, mul_zero, zero_add, bands, digit_first]
  | succ l ih =>
    rw [bands]
    rcases lt_or_ge i (2 ^ l) with h | h
    · have hl := Nat.mul_le_mul_left (a * b) (show i + 1 ≤ 2 ^ l from h)
      rw [Nat.mul_succ] at hl
      rw [digit_join_left _ _ (by omega)]
      exact ih h
    · rw [pow_succ, mul_two] at hi
      have he : a * b * i + j = a * b * 2 ^ l + (a * b * (i - 2 ^ l) + j) := by
        rw [← add_assoc, ← mul_add, Nat.add_sub_of_le h]
      rw [he, digit_join_right (bands_lt ha b l)]
      exact ih (by omega)

theorem digit_drop (x n i : ℕ) :
    digit (x >>> (64 * n)) i = digit x (n + i) := by
  rw [digit, digit, Nat.shiftRight_eq_div_pow, pow_mul, ← base_two,
    Nat.div_div_eq_div_mul, ← pow_add]

private theorem digit_or (x y i : ℕ) :
    digit (x ||| y) i = digit x i ||| digit y i := by
  rw [digit, digit, digit, base_two, ← pow_mul, Nat.or_div_two_pow, Nat.or_mod_two_pow]

theorem digit_keep (x i : ℕ) : digit x i &&& (base - 1) = digit x i := by
  have h := digit_lt x (i + 1) i (by omega)
  rw [base_two] at h ⊢
  exact Nat.and_two_pow_sub_one_of_lt_two_pow h

private theorem gap {a k l i j x : ℕ} (ha : 2 ≤ a) (hi : i < 2 ^ l) (hl : 2 ^ k ≤ j)
    (hj : j < a * 2 ^ k) : digit (gather a x k l) (a * 2 ^ k * i + j) = 0 := by
  cases k with
  | zero =>
    simp only [pow_zero] at hl hj ⊢
    rw [gather, digit_mask, digit_bands ha hi hj, ite_eq_right (by omega), Nat.and_zero]
  | succ k =>
    rw [gather, digit_mask, digit_bands ha hi hj, ite_eq_right (by omega), Nat.and_zero]

private theorem read_aux {a k l i j x : ℕ} (ha : 2 ≤ a) (hi : i < 2 ^ l) (hj : j < 2 ^ k) :
    digit (gather a x k l) (a * 2 ^ k * i + j) = digit x (a * (2 ^ k * i + j)) := by
  induction k generalizing i j l with
  | zero =>
    rw [pow_zero] at hj
    rw [show j = 0 by omega, gather, pow_zero, digit_mask,
      digit_bands ha hi (by omega : 0 < a * 1), ite_eq_left (by decide), digit_keep]
    simp
  | succ k ih =>
    have hab : 2 ^ (k + 1) ≤ a * 2 ^ k := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ ha
    have hsub : (a - 1) * 2 ^ k + 2 ^ k = a * 2 ^ k := by
      rw [← Nat.succ_mul, show (a - 1).succ = a by omega]
    have he : a * 2 ^ (k + 1) * i = a * 2 ^ k * (2 * i) := by
      rw [pow_succ, ← mul_assoc, mul_assoc _ 2 i]
    have hi' : 2 * i + 1 < 2 ^ (l + 1) := by rw [pow_succ']; omega
    have hl : j < a * 2 ^ (k + 1) :=
      hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    rw [gather, digit_mask, digit_bands ha hi hl, ite_eq_left hj, digit_keep,
      digit_or, digit_drop, he]
    rw [pow_succ'] at hj hab
    rcases lt_or_ge j (2 ^ k) with h | h
    · rw [show (a - 1) * 2 ^ k + (a * 2 ^ k * (2 * i) + j) =
          a * 2 ^ k * (2 * i) + ((a - 1) * 2 ^ k + j) by omega,
        gap (j := (a - 1) * 2 ^ k + j) ha (by omega : 2 * i < 2 ^ (l + 1))
          (by omega) (by omega), Nat.or_zero,
        ih (by omega : 2 * i < 2 ^ (l + 1)) h]
      rw [pow_succ, mul_assoc (2 ^ k) 2 i]
    · have he' : (a - 1) * 2 ^ k + (a * 2 ^ k * (2 * i) + j) =
          a * 2 ^ k * (2 * i + 1) + (j - 2 ^ k) := by rw [Nat.mul_add, mul_one]; omega
      rw [gap ha (by omega : 2 * i < 2 ^ (l + 1)) h (by omega), Nat.zero_or, he',
        ih hi' (by omega : j - 2 ^ k < 2 ^ k)]
      rw [Nat.mul_add (2 ^ k) (2 * i) 1, mul_one, add_assoc, Nat.add_sub_of_le h]
      rw [pow_succ, mul_assoc (2 ^ k) 2 i]

theorem read {a k j : ℕ} (ha : 2 ≤ a) (hj : j < 2 ^ k) (x : ℕ) :
    digit (gather a x k 0) j = digit x (a * j) := by
  simpa only [mul_zero, zero_add] using read_aux (x := x) ha (by decide : 0 < 2 ^ 0) hj

theorem clean_lt (n x : ℕ) : clean n x < base ^ n := by
  refine (Nat.and_le_right ..).trans_lt ?_
  rw [copies]
  exact vec_lt (const_fits (by decide : top27 < base))

theorem clean_digit {n i : ℕ} (hi : i < n) (x : ℕ) :
    digit (clean n x) i = digit x i &&& top27 := by
  rw [clean, digit_mask, copies, digit_vec (const_fits (by decide : top27 < base)) hi]

theorem clean_le {n i : ℕ} (hi : i < n) (x : ℕ) : digit (clean n x) i ≤ top27 := by
  rw [clean_digit hi]
  exact Nat.and_le_right

private theorem clean_eq {n i : ℕ} (hi : i < n) {x : ℕ} (hx : digit x i ≤ top27) :
    digit (clean n x) i = digit x i := by
  rw [clean_digit hi, show (top27 : ℕ) = 2 ^ 27 - 1 by decide]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by unfold top27 at hx; omega)

private theorem copies_lt {n x : ℕ} (hx : x < base ^ n) (k : ℕ) :
    copiesOf n x k < base ^ (n * 2 ^ k) := by
  induction k with
  | zero => simpa [copiesOf] using hx
  | succ k ih =>
    rw [copiesOf, pow_succ, ← mul_assoc, mul_two]
    exact join_lt ih ih

private theorem copies_digit {n x k i j : ℕ} (hx : x < base ^ n) (hi : i < 2 ^ k) (hj : j < n) :
    digit (copiesOf n x k) (n * i + j) = digit x j := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at hi
    rw [show i = 0 by omega, mul_zero, zero_add, copiesOf]
  | succ k ih =>
    rw [copiesOf]
    rcases lt_or_ge i (2 ^ k) with h | h
    · have hl := Nat.mul_le_mul_left n (show i + 1 ≤ 2 ^ k from h)
      rw [Nat.mul_succ] at hl
      rw [digit_join_left _ _ (by omega)]
      exact ih h
    · rw [pow_succ, mul_two] at hi
      have he : n * i + j = n * 2 ^ k + (n * (i - 2 ^ k) + j) := by
        rw [← add_assoc, ← mul_add, Nat.add_sub_of_le h]
      rw [he, digit_join_right (copies_lt hx k)]
      exact ih (by omega)

theorem select_digit {n k a o j : ℕ} (hn : 6 ≤ n) (hk : n ≤ 2 ^ k)
    (ha : 2 ≤ a) (ha' : a ≤ 12) (ho : o < 23) (hj : j < n) (x : ℕ) :
    digit (select n k x a o) j = digit (clean n x) ((o + a * j) % n) := by
  have hp : 0 < n := by omega
  have hu := Nat.mul_le_mul ha' hj.le
  have hlim : (o + a * j) / n < 2 ^ 4 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  let t := copiesOf n (clean n x) 4
  have he : digit (gather a (t >>> (64 * o)) k 0) j =
      digit (clean n x) ((o + a * j) % n) := by
    rw [read ha (hj.trans_le hk), digit_drop]
    have hh := copies_digit (clean_lt n x) hlim (Nat.mod_lt (o + a * j) hp)
    rw [Nat.div_add_mod] at hh
    exact hh
  exact (clean_eq hj (he.trans_le (clean_le (Nat.mod_lt _ hp) x))).trans he

def value (n r : ℕ) (p : ℕ → ℕ) (z : ℕ) : ℕ :=
  digit (clean n (p (z % r))) (z / r % n)

theorem value_le {n : ℕ} (hn : 0 < n) (r : ℕ) (p : ℕ → ℕ) (z : ℕ) :
    value n r p z ≤ top27 := clean_le (Nat.mod_lt _ hn) _

theorem value_mod (n r : ℕ) (p : ℕ → ℕ) (z : ℕ) :
    value n r p (z % (r * n)) = value n r p z := by
  rw [value, value, Nat.mod_mod_of_dvd z (dvd_mul_right r n),
    Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem read_pick {n r k h a b : ℕ} (hn : 6 ≤ n) (hk : n ≤ 2 ^ k) (hh : h < r)
    (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) (p : ℕ → ℕ) :
    pick n r k p h a b = vec n (fun j => value n r p (a * (h + r * j) + b)) := by
  have hl : 0 < r := by omega
  have hn' : (a * h + b) / r < 23 := by
    have hm := Nat.mul_le_mul ha' hh.le
    exact (Nat.div_lt_iff_lt_mul hl).mpr (by omega)
  refine digits_eq (clean_lt _ _) ?_
  intro j hj
  have he : a * (h + r * j) + b = a * h + b + r * (a * j) := by
    rw [mul_add, mul_left_comm a r, add_right_comm]
  dsimp only [pick]
  rw [select_digit hn hk ha ha' hn' hj, value, he,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hl]

theorem read_pick9 {r H s : ℕ} (hr : 1 < r) (hH : H < 3 * r) (hs : s ≤ 2) (p : ℕ → ℕ) :
    pick9 6561 r 13 p H s = vec 6561 (fun j => value 6561 r p (3 * (H + 3 * r * j) + s)) := by
  have hn' : (3 * H + s) / r < 23 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r)]
    omega
  refine digits_eq (clean_lt _ _) ?_
  intro j hj
  have he : 3 * (H + 3 * r * j) + s = 3 * H + s + r * (9 * j) := by ring
  dsimp only [pick9]
  rw [select_digit (by decide) (by decide) (by decide) (by decide) hn' hj, value, he,
    Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < r)]

theorem compare_ok {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high)
    (h : compareAll n (vec n f) (vec n g) = true) : ∀ i < n, f i ≤ g i := by
  have hlo (i : ℕ) (hi : i < n) : f i ≤ g i + high := by
    have := hf i hi
    omega
  have hhi : Fits n (fun i => g i + high - f i) := by
    intro i hi
    have := hg i hi
    change g i + high - f i < base
    rw [twice]
    omega
  have hm : mask n = vec n (fun _ => high) := copies high n
  rw [compareAll, beq_iff_eq, hm, vec_sum, vec_diff hlo,
    vec_mask hhi (const_fits (by decide))] at h
  have hs := vec_inj (fun _ _ => (Nat.and_le_right ..).trans_lt (by decide : high < base))
    (const_fits (by decide : high < base)) h
  intro i hi
  have hv := hs i hi
  rw [top_bit (hhi i hi)] at hv
  change (if high ≤ g i + high - f i then high else 0) = high at hv
  have hp : 0 < high := by decide
  split at hv <;> omega

private theorem comparison_bits {n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high) :
    ((vec n g + mask n - vec n f) &&& mask n) >>> 63 =
      vec n (fun i => if f i ≤ g i then 1 else 0) := by
  have hlo (i : ℕ) (hi : i < n) : f i ≤ g i + high := by
    have := hf i hi
    omega
  have hhi : Fits n (fun i => g i + high - f i) := by
    intro i hi
    have := hg i hi
    change g i + high - f i < base
    rw [twice]
    omega
  have hm : mask n = vec n (fun _ => high) := copies high n
  have he : (vec n g + mask n - vec n f) &&& mask n =
      high * vec n (fun i => if f i ≤ g i then 1 else 0) := by
    rw [hm, vec_sum, vec_diff hlo, vec_mask hhi (const_fits (by decide)), vec_mul]
    refine vec_congr fun i hi => ?_
    rw [top_bit (hhi i hi)]
    change (if high ≤ g i + high - f i then high else 0) =
      high * (if f i ≤ g i then 1 else 0)
    unfold high
    split <;> split <;> omega
  rw [he, Nat.shiftRight_eq_div_pow, ← high_two, Nat.mul_div_cancel_left _ (by decide)]

private theorem mask_ones {a : ℕ} (ha : a < base) : a &&& (base - 1) = a := by
  rw [base_two] at ha ⊢
  exact Nat.and_two_pow_sub_one_of_lt_two_pow ha

theorem minLanes_eq {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high) :
    minLanes n (vec n f) (vec n g) = vec n (fun i => min (f i) (g i)) := by
  let m := fun i => (base - 1) * (if f i ≤ g i then 1 else 0)
  have hm : Fits n m := by
    intro i _
    unfold m base
    split <;> decide
  have h₀ : Fits n f := fun i hi => (hf i hi).trans (by decide)
  have h₁ : Fits n g := fun i hi => (hg i hi).trans (by decide)
  have hsub (i : ℕ) (_hi : i < n) : g i &&& m i ≤ g i := Nat.and_le_left
  simp only [minLanes]
  rw [comparison_bits hf hg, vec_mul, vec_mask h₀ hm, vec_mask h₁ hm, vec_diff hsub, vec_sum]
  refine vec_congr fun i hi => ?_
  unfold m
  split
  next h => rw [mul_one, mask_ones (h₀ i hi), mask_ones (h₁ i hi), min_eq_left h]; omega
  next h => rw [mul_zero, Nat.and_zero, Nat.and_zero, min_eq_right (by omega)]; omega

theorem maxLanes_eq {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < high) (hg : ∀ i < n, g i < high) :
    maxLanes n (vec n f) (vec n g) = vec n (fun i => max (f i) (g i)) := by
  let m := fun i => (base - 1) * (if f i ≤ g i then 1 else 0)
  have hm : Fits n m := by
    intro i _
    unfold m base
    split <;> decide
  have h₀ : Fits n f := fun i hi => (hf i hi).trans (by decide)
  have h₁ : Fits n g := fun i hi => (hg i hi).trans (by decide)
  have hsub (i : ℕ) (_hi : i < n) : f i &&& m i ≤ f i := Nat.and_le_left
  simp only [maxLanes]
  rw [comparison_bits hf hg, vec_mul, vec_mask h₁ hm, vec_mask h₀ hm, vec_diff hsub, vec_sum]
  refine vec_congr fun i hi => ?_
  unfold m
  split
  next h => rw [mul_one, mask_ones (h₁ i hi), mask_ones (h₀ i hi), max_eq_right h]; omega
  next h => rw [mul_zero, Nat.and_zero, Nat.and_zero, max_eq_left (by omega)]; omega

theorem down_eq {n : ℕ} {f : ℕ → ℕ} (hf : Fits n f) :
    down n (vec n f) = vec n (fun i => f i / q28) := by
  have he : vec n f - (vec n f &&& (268435455 * repeatOnes n)) =
      268435456 * vec n (fun i => f i / 268435456) := by
    have hm (i : ℕ) (_hi : i < n) : f i &&& 268435455 ≤ f i := Nat.and_le_left
    rw [copies, vec_mask hf (const_fits (by decide)), vec_diff hm, vec_mul]
    refine vec_congr fun i _ => ?_
    rw [show (268435455 : ℕ) = 2 ^ 28 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      show (2 : ℕ) ^ 28 = 268435456 by decide]
    omega
  rw [down, he, Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 28 = 268435456 by decide,
    Nat.mul_div_cancel_left _ (by decide)]
  rfl

theorem packed_shrink {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i ≤ top27) :
    down n (mainC * vec n f) = vec n (fun i => Direction2.shrink (f i)) := by
  rw [vec_mul, down_eq]
  · rfl
  intro i hi
  change mainC * f i < base
  have := hf i hi
  unfold mainC top27 base at *
  omega

theorem turn_eq {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i ≤ top27)
    (hg : ∀ i < n, g i ≤ shortC * top27) :
    turn n (vec n f) (vec n g) = vec n (fun i => Direction2.advance (f i) (g i)) := by
  have hleft (i : ℕ) (hi : i < n) : mainC * f i + g i < high := by
    have := hf i hi
    have := hg i hi
    unfold mainC shortC top27 high at *
    omega
  have hright (i : ℕ) (hi : i < n) : 220 * (mainC * f i) < high := by
    have := hf i hi
    unfold mainC top27 high at *
    omega
  have hmin (i : ℕ) (hi : i < n) : min (mainC * f i + g i) (220 * (mainC * f i)) < high :=
    (min_le_left _ _).trans_lt (hleft i hi)
  have htop (i : ℕ) (_hi : i < n) : top27 * q28 < high := by decide
  simp only [turn]
  rw [copies, vec_mul, vec_sum, vec_mul, minLanes_eq hleft hright, minLanes_eq htop hmin, down_eq]
  · rfl
  intro i hi
  exact (min_le_left _ _).trans_lt (by decide : top27 * q28 < base)

def Repeats (m : ℕ) (f : ℕ → ℕ) : Prop := ∀ i, f (i % m) = f i

theorem Repeats.affine {m : ℕ} {f : ℕ → ℕ} (hf : Repeats m f) (a b z : ℕ) :
    f (a * (z % m) + b) = f (a * z + b) := by
  rw [← hf (a * (z % m) + b), ← hf (a * z + b)]
  exact congrArg f (((Nat.mod_modEq z m).mul_left a).add_right b)

theorem Repeats.layered {m : ℕ} {f : ℕ → ℕ} (hf : Repeats m f) (t : ℕ) (s : Bool) :
    Repeats m (Direction2.layer f t s) := by
  induction t generalizing s with
  | zero =>
    intro i
    simp only [Direction2.layer, hf.affine]
  | succ t ih =>
    intro i
    cases s
    · simp only [Direction2.layer, Direction2.step, Bool.false_eq_true, ite_false]
      have a := (ih true).affine 4 0 i
      have b := hf.affine 4 0 i
      simp only [Nat.add_zero] at a b
      rw [a, b]
    · simp only [Direction2.layer, Direction2.step, ite_true, (ih false).affine, hf.affine]

private theorem from_rows {n r : ℕ} {p : ℕ → ℕ} {f : ℕ → ℕ} (hn : 6 ≤ n) (hr : 2 ≤ r)
    (hf : ∀ i, f i ≤ top27) (hp : Repeats (r * n) f)
    (he : ∀ h < r, p h = vec n (fun j => f (h + r * j))) :
    ∀ i, value n r p i = f i := by
  have h₀ : 0 < r := by omega
  have h₁ : 0 < n := by omega
  suffices small : ∀ i < r * n, value n r p i = f i by
    intro z
    rw [← value_mod n r p z, ← hp z]
    exact small _ (Nat.mod_lt _ (Nat.mul_pos h₀ h₁))
  intro z hz
  have hj : z / r < n := (Nat.div_lt_iff_lt_mul h₀).mpr (by rwa [mul_comm])
  have ht : Fits n (fun j => f (z % r + r * j)) :=
    fun j _ => (hf _).trans_lt (by decide : top27 < base)
  rw [value, he _ (Nat.mod_lt _ h₀), Nat.mod_eq_of_lt hj, clean_digit hj,
    digit_vec ht hj, Nat.mod_add_div]
  rw [show (top27 : ℕ) = 2 ^ 27 - 1 by decide]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by unfold top27 at *; have := hf z; omega)

private theorem read_again {n r k a b : ℕ} (hn : 6 ≤ n) (hr : 2 ≤ r) (hk : n ≤ 2 ^ k)
    (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) (p : ℕ → ℕ) :
    ∀ i, value n r (fun h => pick n r k p h a b) i = value n r p (a * i + b) := by
  let f := value n r p
  have hp : Repeats (r * n) f := value_mod n r p
  exact from_rows (f := fun i => f (a * i + b)) hn hr
    (fun _ => value_le (by omega) _ _ _) (hp.affine a b)
    (fun _ hh => read_pick hn hk hh ha ha' hb p)

theorem run_ok {n r k : ℕ} (hn : 6 ≤ n) (hr : 2 ≤ r) (hk : n ≤ 2 ^ k)
    (p : ℕ → ℕ) (t : ℕ) (side : Bool) :
    (∀ h < r, run n r k p t side h =
      vec n (fun j => Direction2.layer (value n r p) t side (h + r * j))) ∧
    ∀ i, value n r (run n r k p t side) i = Direction2.layer (value n r p) t side i := by
  have hu : ∀ z, value n r p z ≤ top27 := value_le (by omega) r p
  have hp : Repeats (r * n) (value n r p) := value_mod n r p
  induction t generalizing side with
  | zero =>
    have rows (h : ℕ) (hh : h < r) : run n r k p 0 side h =
        vec n (fun j => Direction2.layer (value n r p) 0 side (h + r * j)) := by
      cases side <;> simp only [run, Direction2.layer, Bool.false_eq_true, ite_true, ite_false]
      · exact read_pick hn hk hh (by decide) (by decide) (by decide) p
      · exact read_pick hn hk hh (by decide) (by decide) (by decide) p
    exact ⟨rows, from_rows hn hr (Direction2.layer_bound hu _ _) (hp.layered _ _) rows⟩
  | succ t ih =>
    have rows (h : ℕ) (hh : h < r) : run n r k p (t + 1) side h =
        vec n (fun j => Direction2.layer (value n r p) (t + 1) side (h + r * j)) := by
      have sel (a b : ℕ) (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) (g : ℕ → ℕ) :=
        read_pick hn hk hh ha ha' hb g
      have lo (i : ℕ) := Direction2.layer_bound hu t false i
      have hi (i : ℕ) := Direction2.layer_bound hu t true i
      cases side
      · simp only [run, Direction2.layer, Direction2.step, Bool.false_eq_true, ite_false,
          sel 4 0 (by decide) (by decide) (by decide), (ih true).2, Nat.add_zero, vec_mul]
        apply turn_eq
        · exact fun _ _ => hi _
        · intro i _
          have := hu (4 * (h + r * i))
          unfold extraC shortC top27 at *
          omega
      · have twice4 (i : ℕ) : 4 * (4 * i + 3) + 2 = 16 * i + 14 := by omega
        simp only [run, Direction2.layer, Direction2.step, ite_true,
          sel 4 3 (by decide) (by decide) (by decide),
          sel 2 1 (by decide) (by decide) (by decide),
          read_again hn hr hk (a := 4) (b := 2) (by decide) (by decide) (by decide),
          (ih false).2, twice4]
        rw [packed_shrink (fun _ _ => lo _), vec_mul]
        apply turn_eq
        · exact fun _ _ => Direction2.shrink_bound (lo _)
        · intro i _
          exact Nat.mul_le_mul_left shortC (hu _)
    exact ⟨rows, from_rows hn hr (Direction2.layer_bound hu _ _) (hp.layered _ _) rows⟩

private theorem w1_repeats {u : ℕ → ℕ} (hrep : Repeats (6561 * 6561) u) :
    Repeats (19683 * 6561) (Direction2.w1 u) := by
  intro i
  have hmod : i % (19683 * 6561) % (6561 * 6561) = i % (6561 * 6561) :=
    Nat.mod_mod_of_dvd i ⟨3, by decide⟩
  have hm3 : i % (19683 * 6561) % 3 = i % 3 :=
    Nat.mod_mod_of_dvd i ⟨6561 * 6561, by decide⟩
  have hdiv : (i % (19683 * 6561) / 3) % (6561 * 6561) = (i / 3) % (6561 * 6561) := by
    rw [show (19683 * 6561 : ℕ) = 3 * (6561 * 6561) by decide,
      Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hf0 := hrep.layered 3 false
  have hf2 := hrep.layered 3 true
  have huEq : u (i % (19683 * 6561)) = u i := by
    rw [← hrep (i % (19683 * 6561)), hmod, hrep i]
  have hsEq : Direction2.stage1 u (i % (19683 * 6561)) = Direction2.stage1 u i := by
    dsimp only [Direction2.stage1]
    rw [hm3]
    by_cases h0 : i % 3 = 0
    · simp only [h0, ite_true]
      rw [← hf0 (i % (19683 * 6561) / 3), hdiv, hf0 (i / 3)]
    · by_cases h1 : i % 3 = 1
      · simp only [h1, Nat.one_ne_zero, ite_false, ite_true]
        have hd4 : (4 * (i % (19683 * 6561) / 3) + 2) % (6561 * 6561) =
            (4 * (i / 3) + 2) % (6561 * 6561) := by
          calc (4 * (i % (19683 * 6561) / 3) + 2) % (6561 * 6561)
              = (4 * ((i % (19683 * 6561) / 3) % (6561 * 6561)) + 2) % (6561 * 6561) := by
                  simp [Nat.add_mod, Nat.mul_mod]
            _ = (4 * ((i / 3) % (6561 * 6561)) + 2) % (6561 * 6561) := by rw [hdiv]
            _ = (4 * (i / 3) + 2) % (6561 * 6561) := by simp [Nat.add_mod, Nat.mul_mod]
        rw [← hf0 (4 * (i % (19683 * 6561) / 3) + 2), hd4, hf0 (4 * (i / 3) + 2)]
      · simp only [h0, h1, ite_false]
        rw [← hf2 (i % (19683 * 6561) / 3), hdiv, hf2 (i / 3)]
  simp only [Direction2.w1, huEq, hsEq]

theorem w1Pkt_ok (uPkt : Nat → Nat) :
    ∀ i, value 6561 19683 (w1Pkt uPkt) i = Direction2.w1 (value 6561 6561 uPkt) i := by
  let u := value 6561 6561 uPkt
  have hu : ∀ z, u z ≤ top27 := value_le (by decide) 6561 uPkt
  have hrep : Repeats (6561 * 6561) u := value_mod 6561 6561 uPkt
  have hwrep : Repeats (19683 * 6561) (Direction2.w1 u) := w1_repeats hrep
  refine from_rows (by decide) (by decide) (Direction2.w1_bound hu) hwrep fun J hJ => ?_
  have h1 : ∀ l < 6561, u (J + 19683 * l) < high :=
    fun l _ => (hu _).trans_lt (by decide : top27 < high)
  have h2 : ∀ l < 6561, Direction2.stage1 u (J + 19683 * l) < high :=
    fun l _ => (Direction2.stage1_bound hu _).trans_lt (by decide : top27 < high)
  have huAt : select 6561 13 (uPkt (J % 6561)) 3 (J / 6561) =
      vec 6561 (fun l => u (J + 19683 * l)) := by
    have ho : J / 6561 < 23 := by omega
    refine digits_eq (clean_lt _ _) fun l hl => ?_
    rw [select_digit (by decide) (by decide) (by decide) (by decide) ho hl]
    dsimp only [u, value]
    have hm2 : (J + 19683 * l) % 6561 = J % 6561 := by
      rw [show 19683 * l = 6561 * (3 * l) by ring, Nat.add_mul_mod_self_left]
    have hd2 : (J + 19683 * l) / 6561 % 6561 = (J / 6561 + 3 * l) % 6561 := by
      rw [show 19683 * l = 6561 * (3 * l) by ring, Nat.add_mul_div_left _ _ (by decide)]
    rw [hm2, hd2]
  have hsAt : (if J % 3 = 0 then run 6561 6561 13 uPkt 3 false (J / 3)
      else if J % 3 = 1 then
        down 6561 (mainC * pick 6561 6561 13 (run 6561 6561 13 uPkt 3 false) (J / 3) 4 2)
      else run 6561 6561 13 uPkt 3 true (J / 3)) =
      vec 6561 (fun l => Direction2.stage1 u (J + 19683 * l)) := by
    have hrunF := run_ok (n := 6561) (r := 6561) (k := 13) (by decide) (by decide) (by decide)
      uPkt 3 false
    have hrunT := run_ok (n := 6561) (r := 6561) (k := 13) (by decide) (by decide) (by decide)
      uPkt 3 true
    have hJmod (l : ℕ) : (J + 19683 * l) % 3 = J % 3 := by
      rw [show 19683 * l = 3 * (6561 * l) by ring, Nat.add_mul_mod_self_left]
    have hJdiv (l : ℕ) : (J + 19683 * l) / 3 = J / 3 + 6561 * l := by
      rw [show 19683 * l = 3 * (6561 * l) by ring, Nat.add_mul_div_left _ _ (by decide)]
    rcases (show J % 3 = 0 ∨ J % 3 = 1 ∨ J % 3 = 2 by omega) with h0 | h1m | h2m
    · rw [ite_eq_left h0, hrunF.1 (J / 3) (by omega)]
      refine vec_congr fun l _ => ?_
      unfold Direction2.stage1
      rw [ite_eq_left (by rw [hJmod, h0]), hJdiv]
    · rw [ite_eq_right (by omega), ite_eq_left h1m]
      rw [read_pick (by decide) (by decide) (by omega : J / 3 < 6561)
        (by decide) (by decide) (by decide)]
      simp only [hrunF.2]
      rw [packed_shrink (fun l _ => Direction2.layer_bound hu 3 false _)]
      refine vec_congr fun l _ => ?_
      unfold Direction2.stage1
      rw [ite_eq_right (by rw [hJmod, h1m]; decide), ite_eq_left (by rw [hJmod, h1m]), hJdiv]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hrunT.1 (J / 3) (by omega)]
      refine vec_congr fun l _ => ?_
      unfold Direction2.stage1
      rw [ite_eq_right (by rw [hJmod, h2m]; decide),
        ite_eq_right (by rw [hJmod, h2m]; decide), hJdiv]
  dsimp only [w1Pkt]
  rw [huAt, hsAt, maxLanes_eq h1 h2]
  rfl

theorem checkK2_row_ok {uPkt : Nat → Nat} {H j : ℕ} (hH : H < 19683) (hj : j < 6561)
    (hchk : checkK2 uPkt H = true) :
    Direction2.goodK2 (value 6561 6561 uPkt) (H + 19683 * j) := by
  let u := value 6561 6561 uPkt
  have hu : ∀ z, u z ≤ top27 := value_le (by decide) 6561 uPkt
  have hw_eq : value 6561 19683 (w1Pkt uPkt) = Direction2.w1 u := funext (w1Pkt_ok uPkt)
  have hrunF := run_ok (n := 6561) (r := 19683) (k := 13)
    (by decide) (by decide) (by decide) (w1Pkt uPkt) 3 false
  have hrunT := run_ok (n := 6561) (r := 19683) (k := 13)
    (by decide) (by decide) (by decide) (w1Pkt uPkt) 3 true
  have hpick0 := read_pick9 (r := 6561) (by decide) hH (by decide : 0 ≤ 2) uPkt
  have hpick2 := read_pick9 (r := 6561) (by decide) hH (by decide : 2 ≤ 2) uPkt
  have hhlt : H % 6561 < 6561 := Nat.mod_lt H (by decide)
  have hpick1 := read_pick (n := 6561) (r := 6561) (k := 13) (a := 3) (b := 1)
    (by decide) (by decide) hhlt (by decide) (by decide) (by decide) uPkt
  have hpick12 := read_pick (n := 6561) (r := 6561) (k := 13) (a := 12) (b := 6)
    (by decide) (by decide) hhlt (by decide) (by decide) (by decide) uPkt
  simp only [checkK2, Bool.and_eq_true, and_assoc,
    hpick0, hpick2, hpick1, hpick12,
    hrunF.1 H hH, hrunT.1 H hH, hw_eq, vec_mul] at hchk
  obtain ⟨c0, c2, c1⟩ := hchk
  have h0' := compare_ok (f := fun l => u (3 * (H + 19683 * l) + 0))
    (g := fun l => Direction2.layer (Direction2.w1 u) 3 false (H + 19683 * l))
    (fun i _ => (hu _).trans_lt (by decide : top27 < high))
    (fun i _ => (Direction2.layer_bound (Direction2.w1_bound hu) 3 false _).trans_lt
      (by decide : top27 < high)) c0 j hj
  have h2' := compare_ok (f := fun l => u (3 * (H + 19683 * l) + 2))
    (g := fun l => Direction2.layer (Direction2.w1 u) 3 true (H + 19683 * l))
    (fun i _ => (hu _).trans_lt (by decide : top27 < high))
    (fun i _ => (Direction2.layer_bound (Direction2.w1_bound hu) 3 true _).trans_lt
      (by decide : top27 < high)) c2 j hj
  let l := (H / 6561 + 3 * j) % 6561
  have hl : l < 6561 := Nat.mod_lt _ (by decide)
  have h1' := compare_ok (f := fun l => q28 * u (3 * (H % 6561 + 6561 * l) + 1))
    (g := fun l => mainC * u (12 * (H % 6561 + 6561 * l) + 6))
    (fun i _ => by
      have hi := hu (3 * (H % 6561 + 6561 * i) + 1)
      unfold q28 top27 high at *; omega)
    (fun i _ => by
      have hi := hu (12 * (H % 6561 + 6561 * i) + 6)
      unfold mainC top27 high at *; omega) c1 l hl
  have hrep : Repeats (6561 * 6561) u := value_mod 6561 6561 uPkt
  have hm_mod : (H % 6561 + 6561 * l) % (6561 * 6561) = (H + 19683 * j) % (6561 * 6561) := by
    dsimp only [l]
    have hq : H % 6561 + 6561 * (H / 6561 + 3 * j) = H + 19683 * j := by omega
    rw [← hq, Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_mod,
      ← Nat.mul_mod_mul_left, ← Nat.add_mod]
  have h1a : u (3 * (H % 6561 + 6561 * l) + 1) = u (3 * (H + 19683 * j) + 1) := by
    rw [← hrep (3 * (H % 6561 + 6561 * l) + 1), ← hrep (3 * (H + 19683 * j) + 1)]
    exact congrArg u ((Nat.ModEq.mul_left 3 hm_mod).add_right 1)
  have h1b : u (12 * (H % 6561 + 6561 * l) + 6) = u (12 * (H + 19683 * j) + 6) := by
    rw [← hrep (12 * (H % 6561 + 6561 * l) + 6), ← hrep (12 * (H + 19683 * j) + 6)]
    exact congrArg u ((Nat.ModEq.mul_left 12 hm_mod).add_right 6)
  rw [h1a, h1b] at h1'
  exact ⟨h0', h2', h1'⟩

theorem checkK2_sound (uPkt : Nat → Nat)
    (htip : top27 ≤ hRatio * (clean 6561 (uPkt 1) % base))
    (hall : ∀ H < 19683, checkK2 uPkt H = true) :
    Direction2.TableK2 (value 6561 6561 uPkt) := by
  have hu : ∀ z, value 6561 6561 uPkt z ≤ top27 := value_le (by decide) 6561 uPkt
  have hrep : Repeats (6561 * 6561) (value 6561 6561 uPkt) := value_mod 6561 6561 uPkt
  have hwrep_layer : ∀ t s,
      Repeats (19683 * 6561) (Direction2.layer (Direction2.w1 (value 6561 6561 uPkt)) t s) :=
    fun t s => (w1_repeats hrep).layered t s
  refine ⟨hu, ?_, fun h => ?_⟩
  · have h1eq : value 6561 6561 uPkt 1 = clean 6561 (uPkt 1) % base := by
      simp only [value, digit, show (1 : ℕ) % 6561 = 1 by decide,
        show (1 : ℕ) / 6561 % 6561 = 0 by decide, pow_zero, Nat.div_one]
    rwa [h1eq]
  · have hm : h % (19683 * 6561) < 19683 * 6561 := Nat.mod_lt h (by decide)
    have hH := Nat.mod_lt (h % (19683 * 6561)) (by decide : 0 < 19683)
    have hj : h % (19683 * 6561) / 19683 < 6561 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 19683)).mpr (by rw [mul_comm]; exact hm)
    have hrow := checkK2_row_ok hH hj (hall _ hH)
    rw [Nat.mod_add_div] at hrow
    have hrep_big : Repeats (19683 * 6561) (value 6561 6561 uPkt) := fun i => by
      rw [← hrep (i % (19683 * 6561)), Nat.mod_mod_of_dvd i ⟨3, by decide⟩, hrep i]
    obtain ⟨g0, g2, g1⟩ := hrow
    rw [hrep_big.affine 3 0 h, hwrep_layer 3 false h] at g0
    rw [hrep_big.affine 3 2 h, hwrep_layer 3 true h] at g2
    rw [hrep_big.affine 3 1 h, hrep_big.affine 12 6 h] at g1
    exact ⟨g0, g2, g1⟩

theorem block_all {f : Nat → Bool} {s m : Nat} (h : block f s m = true) :
    ∀ i, s ≤ i → i < s + m → f i = true := by
  induction m with
  | zero => intro i hi hlt; omega
  | succ m ih =>
    rw [block, Bool.and_eq_true] at h
    intro i hi hlt
    rcases Nat.eq_or_lt_of_le (show i ≤ s + m by omega) with rfl | hlt'
    · exact h.1
    · exact ih h.2 i hi hlt'

theorem Cover.all {f : Nat → Bool} {s m : Nat} (h : Cover f s m) :
    ∀ i, s ≤ i → i < s + m → f i = true := by
  induction h with
  | kernel h => exact block_all h
  | @append s m n _ _ ihl ihr =>
    intro i hi hlt
    rcases lt_or_ge i (s + m) with h1 | h2
    · exact ihl i hi h1
    · exact ihr i h2 (by omega)

theorem checkK2_principal (uPkt : Nat → Nat)
    (htip : top27 ≤ hRatio * (clean 6561 (uPkt 1) % base))
    (hall : ∀ H < 19683, checkK2 uPkt H = true) : Direction2.PrincipalTable :=
  (checkK2_sound uPkt htip hall).principal

end SimdSound
