#!/usr/bin/env bash
set -euo pipefail
usage() {
  echo "$1" >&2
  echo 'Use the Lean history fork. From the paper repository run' >&2
  echo 'git clone --no-checkout https://github.com/aaddbda/CollatzPositiveDensity.git ../CollatzPositiveDensity' >&2
  echo 'bash research/review.sh ../CollatzPositiveDensity' >&2
  exit 2
}
[[ $# == 1 && -d $1 ]] || usage 'Expected one existing Lean fork directory.'
fork=$(git -C "$1" rev-parse --absolute-git-dir 2>/dev/null) || usage 'Cannot locate the Git repository.'
[[ $(git -C "$fork" rev-parse --verify 'refs/tags/e135-v1^{commit}' 2>/dev/null) == b85933d191c99774e059a963785a32c6e2c8f3c8 ]] ||
  usage 'Missing or mismatched e135-v1 tag. Check the repository and fetch its tags.'
git -C "$fork" cat-file -e '6c161770363aaa00e6829a12d4350d9b5b71ffd8:Challenge/E146.lean' 2>/dev/null ||
  usage 'Missing E146 history. Fetch the full fork history without a shallow depth.'
cd "$(dirname "$0")/.."
unset PYTHONOPTIMIZE
python3 -B research/FirstEntries/checks/test_reproduction.py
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
