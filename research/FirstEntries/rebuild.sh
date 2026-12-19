#!/usr/bin/env bash
# Supply absolute paths to the pinned upstream checkout and a new output directory.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
fail() { printf '%s\n' "$*" >&2; exit 2; }
require() { command -v "$1" >/dev/null || fail "missing required tool: $1"; }
if [[ ${1:-} == --preflight ]]; then
  [[ $# == 1 ]] || fail "use --preflight alone"
else
  [[ $# == 2 ]] || fail "usage: bash rebuild.sh UPSTREAM NEW_OUTPUT | --preflight"
fi
for cmd in tee date cmp cat lean python3 git realpath sha256sum diff nice prlimit basename mkdir cp grep /usr/bin/time; do
  require "$cmd"
done
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
prefix=$(lean --print-prefix) || fail "cannot resolve $ELAN_TOOLCHAIN"
export PATH="$prefix/bin:$PATH"
for cmd in lean lake leanexport leanchecker nanoda_bin "${COMPARATOR_BWRAP:-bwrap}"; do
  require "$cmd"
done
export LEAN_NUM_THREADS=2 MALLOC_ARENA_MAX=2
export NANODA_AS_GIB=${NANODA_AS_GIB:-96}
export NANODA_THREADS=${NANODA_THREADS:-12}
ulimit -c 0
export ALLOW_EXPORT_DIFF=${ALLOW_EXPORT_DIFF-0}
python3 -B checks/resources.py
lake comparator --help >/dev/null || fail "lake comparator is unavailable"
"${COMPARATOR_BWRAP:-bwrap}" --unshare-all --ro-bind / / -- /bin/true ||
  fail "bubblewrap cannot create the namespaces required by comparator"
echo "Preflight passed for $ELAN_TOOLCHAIN. No proofs checked."
if [[ ${1:-} == --preflight ]]; then exit 0; fi
up=$(realpath "$1")
out=$(realpath -m "$2")
[[ ! -e "$out" ]] || fail "output directory already exists: $out"
bash check.sh "$up"
test "$(git -C "$up" rev-parse HEAD^{tree})" = 1abfd410e8e794e02c829166249d39a7a6fca525
cmp lean-toolchain "$up/lean-toolchain"
mkdir "$out"
exec > >(tee "$out/rebuild.log") 2>&1
date -Is
git -C "$up" rev-parse HEAD HEAD^{tree}
lean --version
sha256sum "$(command -v nanoda_bin)" "$(command -v leanchecker)" "$(command -v leanexport)"
trap 'rc=$?; echo "$rc" >"$out/rebuild.exit"' EXIT
cp checks/{Challenge130.lean,Solution130.lean,comparator.json} "$out/"
python3 checks/order.py >"$out/order"
guard(){
  local code=0
  python3 -B "$root/checks/guard.py" "$@" || code=$?
  printf '%s\t%d\t' "$(date -Is)" "$code" >>"$out/stages.tsv"
  printf '%q ' "$@" >>"$out/stages.tsv"
  printf '\n' >>"$out/stages.tsv"
  return "$code"
}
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
python3 -B "$root/checks/compare_exports.py" "$root/evidence/nanoda/proof.sha256"
guard python3 "$root/checks/audit.py"
rc=0
guard lake comparator --config=comparator.json --challenge-from-export Challenge130.ndjson \
  --solution-from-export Solution130.ndjson > comparator.log 2>&1 || rc=$?
echo "$rc" > comparator.exit
cat comparator.log
if ((rc)); then exit "$rc"; fi
python3 - <<'PY'
import json,os
n=int(os.getenv('NANODA_THREADS','12'))
if not 1<=n<=38:raise SystemExit("invalid worker count")
with open('nanoda.json','w') as f:
    json.dump(dict(use_stdin=False,export_file_path=os.path.abspath('Solution130.ndjson'),
      permitted_axioms=['propext','Classical.choice','Quot.sound'],unpermitted_axiom_hard_error=True,
      num_threads=n,nat_extension=True,string_extension=True),f)
PY
python3 -B "$root/checks/resources.py"
rc=0
guard prlimit --as=$((NANODA_AS_GIB * 1073741824)) -- nanoda_bin nanoda.json > nanoda.log 2>&1 || rc=$?
echo "$rc" > nanoda.exit
cat nanoda.log
if ((rc)); then exit "$rc"; fi
sha256sum -c proof.sha256
echo "Both kernels accepted this solution. RC4 export match: $(cat export-match.txt)"
