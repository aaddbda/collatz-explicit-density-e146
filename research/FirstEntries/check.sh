#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
sha256sum --quiet -c SOURCE-SHA256
python3 -B checks/manuscript.py
python3 -B checks/low_budget.py | diff -u evidence/low_budget.log -
python3 -B checks/numeric.py | diff -u sources/R130/numeric.log -
if [[ $# -gt 0 ]]; then
  test "$(git -C "$1" rev-parse HEAD)" = 11411b546e6fe269463730e0ff381ae435297b89
  git -C "$1" diff --quiet HEAD --
  python3 -B checks/compare.py "$1" | diff -u sources/R130/compare.log -
fi
echo 'R130 source hashes and arithmetic agree. No Lean kernel was run.'
