import Rotate99
open R91 R93 R97 R98 Finset ZMod
noncomputable section
namespace R99

def middle (m : ℕ) {s : ℕ} (f : G s → ℂ) := shift (3*(m+1)) (gate f)
def roll (m s : ℕ) (f : G s → ℂ) : (n : ℕ) → G (s+n) → ℂ
  | 0 => f
  | n+1 => middle m (roll m s f n)

lemma midRot (h k m : ℕ) (f : G (k+1) → ℂ) (g : X h → ℝ)
    (t : ∀ o : ℕ, (g o:ℂ)=f (code (k+1) (1+4*o))) (x : X (h+1)) (e a : ℕ) :
    ((rotateK one h e a m).run g x : ℂ) =
      middle m f (code (k+2) (a+2^e*x.val)) := by
  apply rotate
  simp_rw [t]
  exact mid k f

lemma codeMod (k h a d o : ℕ) (le : k ≤ h) :
    code k (a+d*(o:G h).val) = code k (a+d*o) := by
  rw [codeEq,val_natCast]
  exact (((Nat.mod_modEq o (3^h)).of_dvd (pow_dvd_pow 3 le)).mul_left d).add_left a

lemma midAny (s : ℕ) (hs : 0<s) (f : G s → ℂ) : Matches 3 (gate f) (fun o => f (code s (1+4*o))) := by
  cases s with
  | zero => omega
  | succ s => exact mid s f

lemma iterate (h k m n : ℕ) (le : k+1 ≤ h) (f : G (k+1) → ℂ) (g : X h → ℝ)
    (t : ∀ o : ℕ, (g o:ℂ)=f (code (k+1) (1+4*o))) (o : ℕ) :
    ((repeatK h m n).run g o : ℂ) =
      roll m (k+1) f n (code (k+1+n) (1+4*o)) := by
  induction n generalizing o with
  | zero =>
    rw [repeatK,roll]
    change (↑(avg (fun _ : Unit => g o)):ℂ) = _
    rw [constAvg,t]
  | succ n ih =>
    rw [repeatK,roll]
    change (↑((rotateK one (h+n) 2 1 m).run ((repeatK h m n).run g) o):ℂ) = _
    have b := rotate one (h+n) 2 1 m ((repeatK h m n).run g)
      (gate (roll m (k+1) f n)) (by
        simp_rw [ih]
        exact midAny _ (by omega) _) o
    refine b.trans ?_
    rw [codeMod _ _ _ _ _ (by change k+1+n+1 ≤ h+n+1; omega)]
    rfl

lemma lastRot (h k m i : ℕ) (le : k ≤ h) (hi : i<3^k) (o : ℕ) :
    ((rotateK two h 2 1 m).run
      (fun v => if v.val%3^k = i then 1 else 0) o : ℂ) =
      shift (9*(m+1)) (fun x => 9*point x (endCode k i)) (code (k+2) (1+4*o)) := by
  rw [rotate two h 2 1 m _ (fun x => 9*point x (endCode k i)) (by
    simp only [val_natCast,Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 le),apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero]
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hi] using terminal k i)]
  rw [codeMod _ _ _ _ _ (by change k+2 ≤ h+2; omega)]
  rfl


def eval (p : Param) (I m s : ℕ) (f : G s → ℂ) :=
  triangleAvg I (fun v => middle m f (p.F (s+1) v))

lemma rollMove (m s : ℕ) (f : G s → ℂ) (n : ℕ) :
    HEq (roll m (s+1) (middle m f) n) (roll m s f (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : ∀ (a b : ℕ) (u : G a → ℂ) (v : G b → ℂ), a=b → HEq u v →
        HEq (middle m u) (middle m v) := by
      rintro a _ u v rfl e
      rw [eq_of_heq e]
    exact t (s+1+n) (s+(n+1)) _ _ (by omega) ih

lemma peel (p : Param) (I m n k : ℕ) (f : G (k+1) → ℂ) :
    obs (law p I (3*(m+1)) n (k+1) (3*(m+1))) (gate f) =
    eval p I m _ (roll m (k+1) f n) := by
  induction n generalizing k with
  | zero => rw [law,startObs]; rfl
  | succ n ih =>
    rw [law,nextObs]
    refine (ih (k+1) (middle m f)).trans ?_
    have t : ∀ (a b : ℕ) (u : G a → ℂ) (v : G b → ℂ), a=b → HEq u v →
        eval p I m a u = eval p I m b v := by
      rintro a _ u v rfl e
      rw [eq_of_heq e]
    exact t _ _ _ _ (by omega) (rollMove m _ f n)

lemma beginRot (h k m : ℕ) (le : k+1 ≤ h) (b : Branch) (r : Fin 9) (z i : ℕ)
    (f : G (k+1) → ℂ) (g : X h → ℝ) (t : ∀ o : ℕ, (g o:ℂ)=f (code (k+1) (1+4*o))) :
    ((rotateK one h (fstE b) (fstT b) m).run g (seed r z i) : ℂ) =
    middle m f ((entry b r z).F (k+2) i) := by
  refine (midRot h k m f g t (seed r z i) (fstE b) (fstT b)).trans ?_
  rw [codeMod _ _ _ _ _ (by omega)]
  congr 1
  apply expInj
  rw [codeSpec,Param.logNat,firstValue]

lemma launch (h k m I : ℕ) (le : k+1 ≤ h) (b : Branch) (x : X (h+1+2))
    (f : G (k+1) → ℂ) (g : X h → ℝ) (t : ∀ o : ℕ, (g o:ℂ)=f (code (k+1) (1+4*o))) :
    ((anchorK (h+1) I).run ((rotateK one h (fstE b) (fstT b) m).run g) x : ℂ) =
    eval (entry b (splitD (h+1) 2 x).1 (splitD (h+1) 2 x).2.val) (I+1) m (k+1) f := by
  let r := (splitD (h+1) 2 x).1
  let z := (splitD (h+1) 2 x).2
  let L := (rotateK one h (fstE b) (fstT b) m).run g
  change (↑(avg (fun w : Fin (I+1) × Fin (I+1) =>
    L (affine (h+1) (anchorExp r (w.1.val+w.2.val)) (anchorLow r (w.1.val+w.2.val)) z))):ℂ) = _
  simp_rw [affineVal,add_comm (2^_*z.val) (anchorLow _ _)]
  refine (avgPair (I+1) (I+1) (fun a d => L (seed r z.val (a+d)))).trans ?_
  unfold L eval triangleAvg
  simp_rw [beginRot h k m le b r z.val _ f g t,Nat.cast_add,pow_two]
  rfl

def dist (p : Param) (k : ℕ) := law p (5*3^212) (17*3^213) 18 k (3^215)

def Linked (D h k : ℕ) (b : Branch) (K : Kernel (X D) (X h)) :=
  ∀ x, ∃ (r : Fin 9) (z : ℕ), ∀ i : Fin (3^k),
    (K.run (fun v => if v.val%3^k=i.val then 1 else 0) x : ℂ) =
    9*dist (entry b r z) (k+1) (endCode k i.val)

lemma join (H L h k : ℕ) (le : L+1 ≤ H) (b : Branch)
    (K : Kernel (X H) (X h)) (f : Fin (3^k) → G (L+1) → ℂ)
    (a : ∀ (i : Fin (3^k)) (o : ℕ),
      (K.run (fun v => if v.val%3^k=i.val then 1 else 0) o : ℂ) = f i (code (L+1) (1+4*o)))
    (d : ∀ (p : Param) (i : Fin (3^k)),
      eval p (I0+1) J0 (L+1) (f i) = 9*dist p (k+1) (endCode k i.val)) :
    Linked (H+1+2) h k b (combine (anchorK (H+1) I0)
      (combine (rotateK one H (fstE b) (fstT b) J0) K)) := by
  intro x
  refine ⟨(splitD (H+1) 2 x).1,(splitD (H+1) 2 x).2.val,fun i => ?_⟩
  exact (launch H L J0 I0 le b x (f i) _ (a i)).trans (d _ i)

def tailFn (k : ℕ) (i : Fin (3^k)) :=
  shift (9*(M0+1)) (fun x => 9*point x (endCode k i.val))

lemma endObs (k : ℕ) (p : Param) (i : Fin (3^k)) :
    eval p (I0+1) J0 (k+19) (roll J0 (k+2) (tailFn k i) 17) =
      9 * dist p (k+1) (endCode k i.val) := by
  refine (peel p (I0+1) J0 17 (k+1) (tailFn k i)).symm.trans ?_
  have a : I0+1=5*3^212 := by decide
  have j : 3*(J0+1)=17*3^213 := by decide
  have m : 9*(M0+1)=3^215 := by decide
  have z : obs (law p (I0+1) (3*(J0+1)) 18 (k+1) (9*(M0+1)))
      (fun x => 9*point x (endCode k i.val)) = 9*dist p (k+1) (endCode k i.val) := by
    rw [a,j,m]
    simp [obs,point,dist,mul_comm]
  rw [law,nextObs] at z
  exact z

lemma tailProof (h k n : ℕ) (le : k ≤ h) (i : Fin (3^k)) (o : ℕ) :
    ((combine (repeatK (h+2) J0 n) (rotateK two h 2 1 M0)).run
      (fun v => if v.val%3^k=i.val then 1 else 0) o : ℂ) =
    roll J0 (k+2) (tailFn k i) n (code (k+2+n) (1+4*o)) :=
  iterate (h+2) (k+1) J0 n (by omega) (tailFn k i)
    ((rotateK two h 2 1 M0).run (fun v => if v.val%3^k=i.val then 1 else 0))
    (lastRot h k M0 i.val le i.isLt) o

attribute [local irreducible] ZMod
set_option maxRecDepth 4000 in
theorem routePoint (h k : ℕ) (le : k ≤ h) (b : Branch) :
    Linked (h+22) h k b (route h b) := by
  refine join (h+2+17) (k+2+16) h k (by omega) b
    (combine (repeatK (h+2) J0 17) (rotateK two h 2 1 M0))
    (fun i => roll J0 (k+2) (tailFn k i) 17) ?_ (endObs k)
  exact tailProof h k 17 le
#print axioms routePoint
