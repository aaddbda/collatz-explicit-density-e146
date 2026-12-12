#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c verification/source.sha256 --quiet
lake build Challenge.Comparison Solution.Comparison
lake env lean scripts/Audit.lean
python3 scripts/sections.py | diff -u verification/examples.txt -
for k in 3 4 108 110; do
  python3 scripts/sections.py --k "$k" | diff -u "verification/sample$k.txt" -
done
python3 scripts/paths.py | diff -u verification/paths.txt -
python3 scripts/bounds.py | diff -u verification/bounds.txt -
python3 scripts/extension.py | diff -u verification/extension.txt -
