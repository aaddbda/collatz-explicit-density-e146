#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
bash prepare.sh
python3 -B checks/check.py
python3 -B checks/audit99.py | cmp - verification/audit.log
echo 'Reduced checks match the reference output. No Lean or Nanoda process was started.'
