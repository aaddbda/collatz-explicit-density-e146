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
(cd evidence/leanchecker
 sha256sum --quiet -c SHA256SUMS
 python3 -B -c 'import pathlib; assert pathlib.Path("kernel.exit").read_text(encoding="utf-8-sig").strip() == "0"'
 grep -Fq 'Lean default kernel accepts the solution' kernel.log
 grep -Fq 'VERDICT:     PASS' SUMMARY.txt
 grep -Fq 'VERDICT: PASS' statement_audit.log
 grep -Fq 'Release130.oddEntry' statement_audit.log
 grep -Fq 'Release130.ordinaryEntry' statement_audit.log
 grep -Fq 'Release130.prescribedVisit' statement_audit.log
 grep -Fq '23f238a59550fa75bfb8cb9c1b1d2337425f7ac2f2322815268a914b5114d4ea' post_sha256.log
 grep -Fq '76f4363b762ddbbddf308ef49d9ed7cde630968f4fdf0094fa013e4cc72260cd' post_sha256.log
 grep -Fq '344dbe9cc1c826e2a5a58e1337bb51079cdc6317931cffcc8579e8560815de85' post_sha256.log
 grep -Fq '344dbe9cc1c826e2a5a58e1337bb51079cdc6317931cffcc8579e8560815de85' ../split/windows.sha256
)
(cd evidence/nanoda-windows
 sha256sum --quiet -c SHA256SUMS
 test "$(tr -d '\r' < nanoda.exit)" = 0
 python3 -B -c 'import json, pathlib; cfg=json.loads(pathlib.Path("nanoda_r130.json").read_text(encoding="utf-8")); assert cfg["num_threads"]==16 and cfg["unpermitted_axiom_hard_error"] is True and set(cfg["permitted_axioms"])=={"propext","Classical.choice","Quot.sound"}; s=pathlib.Path("SUMMARY.txt").read_text(encoding="utf-16"); assert "EXIT=0" in s and "WALL_SEC=18230.561" in s'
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
