#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ $# != 1 ]]; then
    echo "Usage: bash check.sh /path/to/pinned/Separation.lean" >&2
    exit 2
fi
cp "$1" "$tmp/Separation.lean"
cp "$src/FiniteSeparation.lean" "$tmp/"
cd "$tmp"
echo '43bf3b32ae8efa7f73ecdb5b84cf18b9b008f6454fed89167b25b3993bcfd096  Separation.lean' | sha256sum -c -
export LEAN_PATH=$tmp
lean +leanprover/lean4:v4.35.0-rc2 -o Separation.olean Separation.lean
lean +leanprover/lean4:v4.35.0-rc2 FiniteSeparation.lean
python3 -I "$src/bounds.py"
