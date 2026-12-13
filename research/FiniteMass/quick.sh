#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for tool in sha256sum cmp diff python3; do
  command -v "$tool" >/dev/null || { echo "Missing $tool. Install GNU coreutils for sha256sum (brew install coreutils on macOS), diffutils for cmp/diff and Python 3.11+." >&2; exit 1; }
done
python3 -c 'import sys; sys.version_info >= (3,11) or sys.exit("Python 3.11+ required")'
sha256sum --quiet -c SHA256SUMS
bash prepare.sh
python3 -B checks/check.py
python3 -B checks/margins.py
python3 -B checks/audit99.py | cmp - verification/audit.log
echo 'Reduced checks match the reference output. No Lean or Nanoda process was started.'
