#!/usr/bin/env bash
# Produce new evidence. The historical concurrent run has different timings and ordering.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# == 1 && $1 == --dry-run ]]; then
  python3 -B checks/check.py
  echo 'Historical SHA256 only. A fresh export can differ.'
  cat verification/export.sha256 verification/export_names.json
  echo 'Fresh plan: Lean then Nanoda (2 workers). No export or kernel started.'
  exit 0
fi
if [[ $# != 0 ]]; then echo 'Usage: bash kernels_fresh.sh [--dry-run]' >&2; exit 2; fi
bash prepare.sh
python3 -B checks/check.py
test -f .lake/build/lib/lean/Statements.olean || { echo 'Build Statements first.' >&2; exit 1; }
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
NANODA_WORKERS=2 bash ../record.sh lake env bash -ec 'cd checks; python3 -B dual.py'
