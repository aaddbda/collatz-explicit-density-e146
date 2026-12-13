#!/usr/bin/env bash
# Build eight local modules from source with only external dependencies cached.
set -euo pipefail
cd "$(dirname "$0")"
modules=(Iteration Lags Orbit Spectrum Weights Bridge Join Fourier97)
case "${1:-}" in
  --dry-run) printf '%s\n' "${modules[@]}" R91.joined R97.firstBound; exit 0 ;;
  --dual|'') ;;
  *) exit 2 ;;
esac
ulimit -c 0
exec 8<foundation.sh
flock -n 8 || exit 75
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
export LEAN_NUM_THREADS=2 MALLOC_ARENA_MAX=2
run() {
  awk '/^MemAvailable:/ {ok=$2>=16777216} END {exit !ok}' /proc/meminfo || exit 75
  /usr/bin/time -f "$1 wall_s=%e max_RSS_KiB=%M exit=%x" timeout -k 5s 420s nice -n 10 prlimit --as=10737418240:10737418240 -- "${@:2}"
}
echo "revision $(git rev-parse HEAD)"
git status --porcelain -- .
lean --version
sha256sum lean-toolchain lake-manifest.json
for m in "${modules[@]}"; do
  sha256sum "$m.lean"
  cp "$m.lean" "$stage/"
done
# With --dual the new entry point exports only these two foundation results.
printf '%s\n' 'import Join' 'import Fourier97' '#print axioms R91.joined' '#print axioms R97.firstBound' > "$stage/Foundation.lean"
driver="$PWD/checks/dual.py"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_PATH="$stage:${LEAN_PATH:?run inside lake env}"
cd "$stage"
for m in "${modules[@]}" Foundation; do
  run "$m" lean -j2 -M5000 -o "$m.olean" "$m.lean"
done
if [[ ${1:-} == --dual ]]; then
  sha256sum "$(which leanchecker)" "$(which leanexport)" "$(which nanoda_bin)"
  export TMPDIR="$stage"
  run dual python3 -B "$driver" --foundation
fi
