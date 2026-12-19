#!/usr/bin/env bash
set -euo pipefail
fork=$(git -C "${1:?supply the Lean fork checkout}" rev-parse --absolute-git-dir)
cd "$(dirname "$0")/.."
test "$(git -C "$fork" rev-parse 'e135-v1^{commit}')" = b85933d191c99774e059a963785a32c6e2c8f3c8
git -C "$fork" cat-file -e '6c161770363aaa00e6829a12d4350d9b5b71ffd8:Challenge/E146.lean'
unset PYTHONOPTIMIZE
python3 -B research/E135/check_constants.py
python3 -B research/manifest.py "$fork" | diff -u research/manifest.tsv -
(cd research/CollatzSections && sha256sum --quiet -c verification/source.sha256)
sha256sum --quiet -c research/records.sha256
echo 'Paper and historical transcripts match the recorded digests.'
bash research/FirstEntries/check.sh
(cd research/Direction2-410694/evidence/nanoda
 sha256sum --quiet -c SHA256SUMS
 cmp tool.sha ../../../FirstEntries/evidence/nanoda/tool.sha
 grep -Fxq "$(cat D2.sha)" proof.sha256
 grep -Fxf proof.sha256 ../../README.md | cmp - proof.sha256
 grep -qx 0 D2.exit
 grep -qx VERIFIED D2.log
 grep -Fqx "$(cat D2.sha)" ../../README.md
)
