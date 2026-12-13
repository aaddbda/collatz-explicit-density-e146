#!/usr/bin/env bash
# Run from the checkout being tested. Save output outside the checkout.
set -euo pipefail
: "${NANODA_WORKERS:?set NANODA_WORKERS to the requested count or default}"
test "$#" -gt 0
printf 'commit %s\ncwd %s\n' "$(git rev-parse HEAD)" "$PWD"
git status --porcelain | sed 's/^/worktree /'
printf 'command'; printf ' %q' "$@"; printf '\n'
printf 'nanoda requested_workers=%s lean_threads=%s\n' "$NANODA_WORKERS" "${LEAN_NUM_THREADS:-default}"
lean --version
for tool in leanchecker nanoda_bin leanexport; do
  if path=$(lake env which "$tool" 2>/dev/null); then sha256sum "$path"; else echo "$tool unavailable"; fi
done
uname -srmo
grep -m1 'model name' /proc/cpuinfo || true
printf 'available_cpus %s\n' "$(nproc)"
grep MemTotal /proc/meminfo
exec /usr/bin/time -f 'wall_seconds=%e max_rss_KiB=%M exit=%x' -- "$@"
