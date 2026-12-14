#!/bin/bash
set -euo pipefail
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Challenge130 Solution130; do
  prlimit --as=17179869184 -- lean -j2 -M4700 -s16384 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { head -c 1000 "$m.log"; exit 1; }
done
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' Solution130.log)" = 3
leanchecker -v Solution130 >Solution130.check 2>&1
