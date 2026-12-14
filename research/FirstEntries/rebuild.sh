#!/usr/bin/env bash
# Supply absolute paths to the pinned upstream checkout and a new output directory.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
up=$(realpath "${1:?upstream checkout}")
out=$(realpath -m "${2:?new output directory}")
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS=2 MALLOC_ARENA_MAX=2
ulimit -c 0
bash check.sh "$up"
cmp lean-toolchain "$up/lean-toolchain"
mkdir "$out"
cp checks/{Challenge130.lean,Solution130.lean,comparator.json} "$out/"
python3 checks/order.py >"$out/order"
guard(){ python3 "$root/checks/guard.py" "$@"; }
(
  cd "$up"
  python3 scripts/check_upstream.py
  lake exe cache get
  guard lake build Level.Count.AllSizes Level.Five.Sweep Level.Count.Comparison.Mid \
    Level.Count.Tree.Range Level.Count.Tree.TreeNewCertificate Level.Count.Lift.LiftOptimizedJoint \
    Level.Descent.Landings.Eventual Level.Descent.Base.PassageEscape CollatzPosDens.Maps.CollatzOfInverse
)
export LEAN_PATH="$out:$(cd "$up" && lake env printenv LEAN_PATH)"
while read -r file; do
  m=$(basename "$file" .lean)
  echo "$m"
  (cd "$(dirname "$file")"; guard lean -j2 -M4700 -s16384 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -o "$out/$m.olean" "$m.lean") >"$out/$m.log" 2>&1
done <"$out/order"
guard bash checks/wrappers.sh "$out"
guard bash checks/export.sh "$out"
cd "$out"
sha256sum -c proof.sha256
guard python3 "$root/checks/audit.py"
guard lake comparator --config=comparator.json --challenge-from-export Challenge130.ndjson \
  --solution-from-export Solution130.ndjson
python3 - <<'PY'
import json,os
n=int(os.getenv('NANODA_THREADS','12'))
if not 1<=n<=24:raise SystemExit("invalid worker count")
with open('nanoda.json','w') as f:
    json.dump(dict(use_stdin=False,export_file_path=os.path.abspath('Solution130.ndjson'),
      permitted_axioms=['propext','Classical.choice','Quot.sound'],unpermitted_axiom_hard_error=True,
      num_threads=n,nat_extension=True,string_extension=True),f)
PY
guard prlimit --as=20401094656 -- nanoda_bin nanoda.json
sha256sum -c proof.sha256
echo 'Both kernels accepted the exported solution.'
