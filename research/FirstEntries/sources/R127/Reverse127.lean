module
public import Sweep127
@[expose] public section
namespace R127.Reverse
open CollatzLocal.Narrow
set_option maxHeartbeats 3000000

-- Arithmetic envelope of the stated integer comparisons only.
-- Natural subtraction extends it by zero below a feasible increment.
abbrev Rule := ℕ × ℕ × ℕ × ℕ
def rule (D s t : ℕ) (last : Bool) : Rule :=
  let a := phaseNum D t
  let d := phaseDen D s t
  if last then (50*a, 0, 50*a*(155*65536)+d*65536, 50*(d-a))
  else (143*50*a, 50*1790*a, 143*d*65536, 50*(143*(d-a)+1790*a))
def run (x : ℕ) : List Rule → ℕ
  | [] => 0
  | (a,b,c,d)::rs => (a*x+b*run x rs-c)/d
def step (rs : List Rule) (x : ℕ) : ℕ := x + run x rs

theorem increasing (rs : List Rule) : Monotone (fun x => run x rs) := by
  induction rs with
  | nil => exact fun _ _ _ => le_rfl
  | cons r rs ih =>
    rcases r with ⟨a,b,c,d⟩
    intro x y h
    simp only [run]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add (Nat.mul_le_mul_left a h) (Nat.mul_le_mul_left b (ih h))) _)

theorem cut (rs : List Rule) (z y : ℕ)
    (h : 0 < z ∧ step rs (z-1) < y ∧ y ≤ step rs z) (x : ℕ) :
    y ≤ step rs x ↔ z ≤ x := by
  have hm : Monotone (step rs) := fun _ _ hxy => Nat.add_le_add hxy (increasing rs hxy)
  constructor
  · intro hx
    by_contra! hz
    exact (not_lt_of_ge (hx.trans (hm (show x ≤ z-1 by omega)))) h.2.1
  · intro hx
    exact h.2.2.trans (hm hx)

def r1 : List Rule := [rule 237 53 19 false, rule 244 191 65 false, rule 251 105 34 false, rule 258 123 38 false, rule 266 167 49 false, rule 275 18 5 false, rule 284 91 24 false, rule 293 4 1 false, rule 293 4 1 true]
theorem cut1 (x : ℕ) : 29571324 ≤ step r1 x ↔ 25048701 ≤ x :=
  cut r1 25048701 29571324 (by decide +kernel) x

def r2 : List Rule := [rule 223 269 108 false, rule 229 55 21 false, rule 234 139 51 false, rule 240 97 34 false, rule 246 161 54 false, rule 252 199 64 false, rule 259 88 27 false, rule 266 167 49 false, rule 266 167 49 true]
theorem cut2 (x : ℕ) : 35229183 ≤ step r2 x ↔ 29571324 ≤ x :=
  cut r2 29571324 35229183 (by decide +kernel) x

def r3 : List Rule := [rule 225 38 15 false, rule 229 55 21 false, rule 234 139 51 false, rule 240 97 34 false, rule 245 74 25 false, rule 251 105 34 false, rule 257 164 51 false, rule 257 164 51 true]
theorem cut3 (x : ℕ) : 41944024 ≤ step r3 x ↔ 35229183 ≤ x :=
  cut r3 35229183 41944024 (by decide +kernel) x

def r4 : List Rule := [rule 219 255 106 false, rule 223 269 108 false, rule 227 273 106 false, rule 232 279 104 false, rule 236 191 69 false, rule 241 23 8 false, rule 246 161 54 false, rule 246 161 54 true]
theorem cut4 (x : ℕ) : 50167523 ≤ step r4 x ↔ 41944024 ≤ x :=
  cut r4 41944024 50167523 (by decide +kernel) x

def r5 : List Rule := [rule 217 26 11 false, rule 221 71 29 false, rule 224 314 125 false, rule 228 335 129 false, rule 232 279 104 false, rule 236 191 69 false, rule 236 191 69 true]
theorem cut5 (x : ℕ) : 60079651 ≤ step r5 x ↔ 50167523 ≤ x :=
  cut r5 50167523 60079651 (by decide +kernel) x

def r6 : List Rule := [rule 211 181 81 false, rule 214 285 124 false, rule 217 26 11 false, rule 221 71 29 false, rule 224 314 125 false, rule 227 273 106 false, rule 227 273 106 true]
theorem cut6 (x : ℕ) : 72299468 ≤ step r6 x ↔ 60079651 ≤ x :=
  cut r6 60079651 72299468 (by decide +kernel) x

def r7 : List Rule := [rule 212 300 133 false, rule 214 285 124 false, rule 217 26 11 false, rule 220 216 89 false, rule 223 269 108 false, rule 223 269 108 true]
theorem cut7 (x : ℕ) : 86979574 ≤ step r7 x ↔ 72299468 ≤ x :=
  cut r7 72299468 86979574 (by decide +kernel) x

def r8 : List Rule := [rule 204 73 35 false, rule 207 316 147 false, rule 209 57 26 false, rule 211 181 81 false, rule 211 181 81 true]
theorem cut8 (x : ℕ) : 105118034 ≤ step r8 x ↔ 86979574 ≤ x :=
  cut r8 86979574 105118034 (by decide +kernel) x

def r9 : List Rule := [rule 196 90 47 false, rule 198 182 93 false, rule 199 275 139 false, rule 201 93 46 false, rule 201 93 46 true]
theorem cut9 (x : ℕ) : 127889408 ≤ step r9 x ↔ 105118034 ≤ x :=
  cut r9 105118034 127889408 (by decide +kernel) x

theorem threshold (x : ℕ) : 127889408 ≤ (step r9 (step r8 (step r7 (step r6 (step r5 (step r4 (step r3 (step r2 (step r1 x))))))))) ↔ 25048701 ≤ x := by
  rw [cut9,cut8,cut7,cut6,cut5,cut4,cut3,cut2,cut1]
#print axioms threshold
end R127.Reverse
end
