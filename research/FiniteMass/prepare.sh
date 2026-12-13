#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Copy only into an empty slot. Refuse to use stale files.
for name in CollatzPosDens CollatzPosDens.lean; do
  if [[ ! -e "$name" ]]; then cp -R "../CollatzSections/$name" "$name"; fi
  diff -qr "../CollatzSections/$name" "$name"
done
sha256sum --quiet -c upstream.sha256
