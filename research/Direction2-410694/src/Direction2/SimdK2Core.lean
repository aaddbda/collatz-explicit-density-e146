/-!
# Zero-Mathlib 64-bit SIMD evaluator for `K = 2, T = 3, g = 113 / 125`

Pure `Nat` bitwise primitives matching upstream `GateBatchBasic`, `TreeBits`, and `TreeNewBits`.
-/

namespace Direction2.Simd

def base : Nat := 18446744073709551616
def high : Nat := 9223372036854775808
def q28 : Nat := 268435456
def top27 : Nat := 134217727
def mainC : Nat := 76661558
def extraC : Nat := 206964215
def shortC : Nat := 387281165
def hRatio : Nat := 58

def bound (n : Nat) : Nat := 1 <<< (64 * n)

def repeatOnes (n : Nat) : Nat := (bound n - 1) / (base - 1)

def mask (n : Nat) : Nat := high * repeatOnes n

def join (n x y : Nat) : Nat := x + (y <<< (64 * n))

def bands (a b : Nat) : Nat → Nat
  | 0 => bound b - 1
  | l + 1 =>
    let m := bands a b l
    join (a * b * 2 ^ l) m m

def gather (a x : Nat) : Nat → Nat → Nat
  | 0, l => x &&& bands a 1 l
  | k + 1, l =>
    let t := gather a x k (l + 1)
    (t ||| (t >>> (64 * ((a - 1) * 2 ^ k)))) &&& bands a (2 ^ (k + 1)) l

def copiesOf (n x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 =>
    let w := copiesOf n x k
    join (n * 2 ^ k) w w

def clean (n x : Nat) : Nat := x &&& (top27 * repeatOnes n)

def select (n k x a o : Nat) : Nat :=
  clean n (gather a ((copiesOf n (clean n x) 4) >>> (64 * o)) k 0)

def pick (n r k : Nat) (p : Nat → Nat) (h a b : Nat) : Nat :=
  let j := a * h + b
  select n k (p (j % r)) a (j / r)

def pick9 (n r k : Nat) (p : Nat → Nat) (h s : Nat) : Nat :=
  let j := 3 * h + s
  select n k (p (j % r)) 9 (j / r)

def compareAll (n x y : Nat) : Bool :=
  (y + mask n - x) &&& mask n == mask n

def unpack (w z : Nat) (part : Nat) : Nat :=
  ((z >>> (16 * part)) &&& (65535 * repeatOnes w)) <<< (64 * w * part)

def boost (r e x b : Nat) : Nat :=
  let bits := (e >>> (13 + b)) &&& r
  x + (((base - 1) * bits) &&& x) * ((1 <<< (1 <<< b)) - 1)

def decode (n z : Nat) : Nat :=
  let w := (n + 3) / 4
  let e := unpack w z 0 + unpack w z 1 + unpack w z 2 + unpack w z 3
  let r := repeatOnes n
  let x := (e &&& (8191 * r)) + 8192 * r
  let y := boost r e x 0
  let t := boost r e y 1
  (boost r e t 2) <<< 6

def source (n r k : Nat) (get : Nat → Nat) (j : Nat) : Nat :=
  if j % 3 = 1 then
    let i := 4 * j + 2
    clean n ((mainC * select n k (get (i % r)) 4 (i / r)) >>> 28)
  else get j

def minLanes (n x y : Nat) : Nat :=
  let hits := ((y + mask n - x) &&& mask n) >>> 63
  let m := (base - 1) * hits
  (x &&& m) + (y - (y &&& m))

def maxLanes (n x y : Nat) : Nat :=
  let hits := ((y + mask n - x) &&& mask n) >>> 63
  let m := (base - 1) * hits
  (y &&& m) + (x - (x &&& m))

def down (n x : Nat) : Nat :=
  (x - (x &&& (268435455 * repeatOnes n))) >>> 28

def turn (n x y : Nat) : Nat :=
  let t := mainC * x
  down n (minLanes n (top27 * q28 * repeatOnes n)
    (minLanes n (t + y) (220 * t)))

def run (n r k : Nat) (p : Nat → Nat) : Nat → Bool → Nat → Nat
  | 0, side, h => pick n r k p h 3 (if side then 2 else 0)
  | t + 1, side, h =>
    if side then
      let hop := fun j => pick n r k (run n r k p t false) j 4 2
      let v := pick n r k hop h 4 3
      turn n (down n (mainC * v)) (shortC * pick n r k p h 2 1)
    else
      let v := pick n r k (run n r k p t true) h 4 0
      turn n v (extraC * pick n r k p h 4 0)

def w1Pkt (uPkt : Nat → Nat) (j : Nat) : Nat :=
  let uAt := select 6561 13 (uPkt (j % 6561)) 3 (j / 6561)
  let sAt :=
    if j % 3 = 0 then run 6561 6561 13 uPkt 3 false (j / 3)
    else if j % 3 = 1 then
      down 6561 (mainC * pick 6561 6561 13 (run 6561 6561 13 uPkt 3 false) (j / 3) 4 2)
    else run 6561 6561 13 uPkt 3 true (j / 3)
  maxLanes 6561 uAt sAt

def checkK2 (uPkt : Nat → Nat) (h : Nat) : Bool :=
  let w := w1Pkt uPkt
  compareAll 6561 (pick9 6561 6561 13 uPkt h 0) (run 6561 19683 13 w 3 false h) &&
  compareAll 6561 (pick9 6561 6561 13 uPkt h 2) (run 6561 19683 13 w 3 true h) &&
  compareAll 6561 (q28 * pick 6561 6561 13 uPkt (h % 6561) 3 1)
    (mainC * pick 6561 6561 13 uPkt (h % 6561) 12 6)

def block (f : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => f (s + i) && block f s i

inductive Cover (f : Nat → Bool) : Nat → Nat → Prop
  | kernel {s m : Nat} (h : block f s m = true) : Cover f s m
  | append {s m n : Nat} (l : Cover f s m) (r : Cover f (s + m) n) : Cover f s (m + n)

end Direction2.Simd
