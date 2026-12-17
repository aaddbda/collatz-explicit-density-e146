import Direction2.SimdK2Core
import Direction2.SimdDataA
import Direction2.SimdDataB
import Direction2.SimdDataC
import Direction2.SimdDataD
import Direction2.SimdDataE
import Direction2.SimdDataF
import Direction2.SimdDataG
import Direction2.SimdDataH
import Direction2.SimdDataI

namespace Direction2.Full
open Direction2.Simd
def fieldAt (i : Nat) : Nat :=
  if i < 729 then SimdDataA.bitsA i else
  if i < 1458 then SimdDataB.bitsB i else
  if i < 2187 then SimdDataC.bitsC i else
  if i < 2916 then SimdDataD.bitsD i else
  if i < 3645 then SimdDataE.bitsE i else
  if i < 4374 then SimdDataF.bitsF i else
  if i < 5103 then SimdDataG.bitsG i else
  if i < 5832 then SimdDataH.bitsH i else
  SimdDataI.bitsI i
def packets : Nat → Nat := source 6561 6561 13 (fun i => decode 6561 (fieldAt i))
theorem tip : top27 ≤ hRatio * (clean 6561 (packets 1) % base) := by decide +kernel
end Direction2.Full
