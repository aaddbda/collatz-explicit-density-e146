#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
umask 077
k=$1
exec 9>"$k.lock"
flock -n 9 || exit 2
test ! -e "$k.exit" || exit 3
exec >"$k.log" 2>&1
trap 'echo $? > "$k.exit"; date -Is' EXIT
date -Is
sha256sum -c tool.sha
sha256sum -c "$k.sha"
export MALLOC_ARENA_MAX=2
ulimit -c 0
/usr/bin/time -v taskset -c "$2" ./nanoda_bin "$k.json"
sha256sum -c "$k.sha"
sha256sum -c tool.sha
echo VERIFIED
