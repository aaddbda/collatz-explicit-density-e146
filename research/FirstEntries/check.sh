#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
sha256sum --quiet -c SOURCE-SHA256
(cd evidence/nanoda
 sha256sum --quiet -c SHA256SUMS
 grep -qx 0 R130.exit
 grep -qx VERIFIED R130.log
 grep -Fxq "$(cat R130.sha)" proof.sha256
 grep -Fq "$(cut -d' ' -f1 R130.sha)" export-summary.txt
)
(cd evidence/split
 sha256sum --quiet -c SHA256SUMS
 cmp proof.sha256 ../nanoda/proof.sha256
 grep -Fxf proof.sha256 windows.sha256 | cmp - proof.sha256
 grep '  comparator.json$' windows.sha256 | sha256sum --quiet -c -
 for file in run.exit kernel.exit; do test "$(tr -d '\r' < "$file")" = 0; done
 grep -Fq 'Lean default kernel accepts the solution' kernel.log
 grep -Fq 'PASS kernel only' run.log
 while read -r digest path; do
   test "$(grep -Fxc "OK $path" run.log)" = 2
 done < windows.sha256
 grep -Fq 'Running Lean default kernel on solution' comparator.log
)
python3 -B checks/manuscript.py
python3 -B checks/low_budget.py | diff -u evidence/low_budget.log -
python3 -B checks/numeric.py | diff -u sources/R130/numeric.log -
if [[ $# -gt 0 ]]; then
  test "$(git -C "$1" rev-parse HEAD)" = 11411b546e6fe269463730e0ff381ae435297b89
  git -C "$1" diff --quiet HEAD --
  python3 -B checks/compare.py "$1" | diff -u sources/R130/compare.log -
fi
echo 'R130 source hashes and arithmetic agree. This quick check runs no kernels. See evidence/ and VERIFY.md.'
