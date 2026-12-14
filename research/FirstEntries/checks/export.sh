#!/bin/bash
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
targets=(Release130.oddEntry Release130.ordinaryEntry Release130.prescribedVisit)
prims=(propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
more=()
if [[ ${2:-} != smoke ]]; then
  more=(R121.reset R121.cut R121.synchronize R127.Reverse.threshold R128.weighted_layers R130.Ceiling.fixed_iff_average R130.Ceiling.repeats_of_small_means R130.Descent.meet_above R130.Descent.first_landing R130.Ceiling.count_minima R130.Ceiling.cost_of_escape R130.Ceiling.bottom R130.Ceiling.marked_minimum)
fi
for m in Challenge130 Solution130; do
  args=("${targets[@]}" "${prims[@]}")
  if [[ $m == Solution130 ]]; then args+=("${more[@]}"); fi
  echo leanexport "$m" -- "${args[@]}"
  prlimit --as=18253611008 -- leanexport "$m" -- "${args[@]}" >"$m.partial"
  test -s "$m.partial"
  mv "$m.partial" "$m.ndjson"
done
sha256sum Challenge130.ndjson Solution130.ndjson >proof.sha256
