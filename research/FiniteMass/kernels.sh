#!/usr/bin/env bash
# Explicit high-memory operation on a suitably provisioned host.
set -euo pipefail
cd "$(dirname "$0")"
test -f .lake/build/lib/lean/Statements.olean || { echo 'Build Statements first.' >&2; exit 1; }
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
lake env bash -ec 'cd checks; python3 -B dual.py'
