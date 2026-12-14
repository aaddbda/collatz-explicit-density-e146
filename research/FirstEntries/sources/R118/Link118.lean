module
public import Relative118
/- Adapted from Rahil Banthia, collatz-density-local 11411b5, Apache-2.0.
   BlockTrace, Block, LiftDefs. Added a height invariant and strict passage guard. -/
@[expose] public section
namespace R118.Safe
open FourRoute CollatzPosDens.Level.FixedTime Finset Real Route
set_option maxHeartbeats 1400000
variable {u v w r E s F B : ℕ}
def Guard (B v r : ℕ) := ∀ i < r, B < collatzAccel^[i] (oddPart v)

theorem join (p : Trace v w s F) (h : Guard B v r) (k : Guard B w s) :
    Guard B w (r+s) := by
  intro i hi
  by_cases e : i < s
  · exact k i e
  rw [← Nat.sub_add_cancel (le_of_not_gt e),Function.iterate_add_apply,p.oddPart_accel]
  exact h _ (by omega)

theorem small_guard (p : Trace u v r E) (h : 2^r*B < u) : Guard B v r ∧ 2^r*v ≥ u := by
  induction p with
  | refl => exact ⟨fun _ hi => by omega,by simp⟩
  | @doubles v r E p d ih =>
    obtain ⟨g,k⟩ := ih h
    have x : Trace v (2^d*v) 0 d := by simpa using (Trace.refl p.pos).doubles d
    exact ⟨join x g (fun _ hi => by omega), k.trans (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)))⟩
  | @letter v r E d t p hd ht he ih =>
    rw [pow_succ,mul_assoc] at h
    obtain ⟨g,k⟩ := ih ((Nat.mul_le_mul_left _ (by omega : B ≤ 2*B)).trans_lt h)
    have e := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<2) hd)
    have hp := ht.pos
    have m : v ≤ 2*t := by norm_num at e; omega
    have a : Trace v t 1 d := by simpa using (Trace.refl p.pos).letter hd ht he
    have lt := Nat.lt_of_mul_lt_mul_left (h.trans_le k)
    refine ⟨join a g ?_,?_⟩
    · intro i hi
      rw [show i=0 by omega,Function.iterate_zero_apply,oddPart_of_odd ht]
      omega
    rw [pow_succ,mul_assoc]
    exact k.trans (Nat.mul_le_mul_left _ m)

theorem sharp_guard (p : Trace u v r E) (h : 3^r*(B+1) < 2^r*(u+1)) :
    Guard B v r ∧ 2^r*(u+1) ≤ 3^r*(v+1) := by
  induction p with
  | refl => exact ⟨fun _ hi => by omega,by simp⟩
  | @doubles v r E p d ih =>
    obtain ⟨g,k⟩ := ih h
    have x : Trace v (2^d*v) 0 d := by simpa using (Trace.refl p.pos).doubles d
    exact ⟨join x g (fun _ hi => by omega), k.trans (Nat.mul_le_mul_left _
      (Nat.succ_le_succ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d))))⟩
  | @letter v r E d t p hd ht he ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at h
    obtain ⟨g,k⟩ := ih (by omega)
    have e := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<2) hd)
    norm_num at e
    have a : Trace v t 1 d := by simpa using (Trace.refl p.pos).letter hd ht he
    have l : 2^(r+1)*(u+1) ≤ 3^(r+1)*(t+1) := by
      rw [pow_succ',pow_succ,mul_assoc,mul_assoc]
      exact (Nat.mul_le_mul_left 2 k).trans (by
        rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega))
    refine ⟨join a g ?_,l⟩
    intro i hi
    rw [show i=0 by omega,Function.iterate_zero_apply,oddPart_of_odd ht]
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at l
    exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left (h.trans_le l)))

abbrev Goal := ℕ × (ℕ → Prop)
def reserve (n : ℕ) := 201454 - n
def Reaches (n r E : ℕ) (G : Goal) (x : ℤ) : Prop :=
  ∀ u : ℕ, 0 < u → (u : ℤ) ≡ x [ZMOD (3 : ℤ) ^ n] → 2^reserve n * (6*(G.1+1)) < u →
    ∃ v : ℕ, Trace u v r E ∧ Guard G.1 v r ∧ G.2 v
variable {n : ℕ} {G : Goal} {x y : ℤ}
theorem Reaches.congr (h : Reaches n r E G x) (he : x ≡ y [ZMOD (3 : ℤ) ^ n]) :
    Reaches n r E G y := fun u hu hx => h u hu (hx.trans he.symm)

theorem reaches_link (hn : 1 ≤ n) (D r E : ℕ) (G : Goal) (hd : 18 ≤ D) :
    Link n D (Reaches n r E G) (Reaches (n + 4) (4 + r) (D + E) G) := by
  intro z y _ _ x t ht p u hu hin hh
  obtain ⟨v, hv, hout⟩ := block_trace hn hu x t ht hin
  have low := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (reserve (n+4)))).trans_lt hh
  have g := (sharp_guard (B:=G.1) hv (by norm_num; omega)).1
  have high : 2^reserve n * (6*(G.1+1)) < v := by
    apply lt_of_le_of_lt _ (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hh
      (Nat.two_pow_pos (D-2*4))) (hv.lower (by omega)))
    rw [←mul_assoc (2^(D-2*4)),←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold reserve; omega))
  obtain ⟨w, hw, gw, hG⟩ := p v hv.pos hout high
  exact ⟨w, hv.trans hw, join hw g gw, hG⟩

theorem Reaches.doubles {d : ℕ} (h : Reaches n r E G (2 ^ d * x)) :
    Reaches n r (d + E) G x := by
  intro u hu hx hh
  have p : Trace u (2 ^ d * u) 0 d := by
    simpa only [zero_add] using (Trace.refl hu).doubles d
  have he : ((2 ^ d * u : ℕ) : ℤ) ≡ 2 ^ d * x [ZMOD (3 : ℤ) ^ n] := by
    push_cast
    exact hx.mul_left _
  obtain ⟨v, hv, gv, hG⟩ := h _ p.pos he (hh.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)))
  exact ⟨v, by simpa only [zero_add] using p.trans hv, gv, hG⟩

/-- The high coordinate of a doubled representative changes by an affine map.
The offset c allows an arbitrary choice of representative for the new digit. -/
theorem Reaches.doubles_coord (hn : 1 ≤ n) {d : ℕ} {z c : ℤ}
    (hc : (2 : ℤ) ^ d * y = z + 3 * c) (a : ZMod (P n))
    (h : Reaches n r E G (z + 3 * (((2 : ZMod (P n)) ^ d * a + c).val : ℤ))) :
    Reaches n r (d + E) G (y + 3 * (a.val : ℤ)) := by
  have hp : (3 : ℤ) ^ n = 3 * (P n : ℤ) := by
    unfold P
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have he : ((2 ^ d * (a.val : ℤ) + c : ℤ) : ZMod (P n)) =
      ((((2 : ZMod (P n)) ^ d * a + c).val : ℤ) : ZMod (P n)) := by simp
  have hm := (ZMod.intCast_eq_intCast_iff _ _ (P n)).mp he
  apply Reaches.doubles
  apply h.congr
  rw [hp, mul_add, hc, show z + 3 * c + 2 ^ d * (3 * a.val) =
    z + 3 * (2 ^ d * (a.val : ℤ) + c) by ring]
  exact (hm.symm.mul_left' (c := 3)).add_left z

def Can (q : ℕ) (G : Goal) (n e : ℕ) : ℤ → Prop :=
  Reaches n (n - q) (e + 1) G

def BadReal (q : ℕ) (G : Goal) (n e : ℕ) (d : ℝ) : Prop :=
  q < n ∧ ∀ y : ℤ, ¬ (3 : ℤ) ∣ y →
    (fiber n (fun x => ¬ Can q G n e x) y).Nonempty →
    d ≤ loss n (fiber n (fun x => ¬ Can q G n e x) y).card

theorem can_link {q n : ℕ} (hq : q < n) (G : Goal) (e D : ℕ) (hD : 18 ≤ D) :
    Link n D (Can q G n e) (Can q G (n + 4) (e + D)) := by
  unfold Can
  rw [show n + 4 - q = 4 + (n - q) by omega, show e + D + 1 = D + (e + 1) by omega]
  exact reaches_link (by omega) D (n - q) (e + 1) G hD

theorem BadReal.mono {q n e : ℕ} {G : Goal} {d d' : ℝ}
    (h : BadReal q G n e d) (hd : d' ≤ d) : BadReal q G n e d' :=
  ⟨h.1, fun y hy hne => hd.trans (h.2 y hy hne)⟩

/-- No nonempty failure fiber can have deficit above the singleton deficit. -/
theorem BadReal.can {q n e : ℕ} {G : Goal} {d : ℝ}
    (h : BadReal q G n e d) (hd : log (P n : ℝ) < d)
    {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) : Can q G n e y := by
  classical
  by_contra he
  have hne : (fiber n (fun x => ¬ Can q G n e x) y).Nonempty := by
    refine ⟨0, ?_⟩
    simp [fiber, he]
  have hc : (1 : ℝ) ≤ (fiber n (fun x => ¬ Can q G n e x) y).card := by
    exact_mod_cast (show 1 ≤ _ from hne.card_pos)
  have hp : (0 : ℝ) < P n := by unfold P; positivity
  exact hd.not_ge ((h.2 y hy hne).trans
    (log_le_log (div_pos hp (zero_lt_one.trans_le hc)) (div_le_self hp.le hc)))

end R118.Safe
end
