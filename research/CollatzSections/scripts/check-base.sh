#!/bin/bash
# Compare the analytic sources to a git checkout containing the published commit.
set -euo pipefail
repo=$(realpath "$1")
cd "$(dirname "$0")/.."
base=c2e1f71e5ac8f54292d633cda70d23853c4e2c42
tmp=$(mktemp -d)
trap 'find "$tmp" -depth -delete' EXIT
git -C "$repo" archive "$base" CollatzPosDens CollatzPosDens.lean lean-toolchain lake-manifest.json LICENSE | tar -xf - -C "$tmp"
for f in CollatzPosDens CollatzPosDens.lean lean-toolchain lake-manifest.json LICENSE; do
  diff -qr "$tmp/$f" "$f"
done
