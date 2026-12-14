#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -v 1048576
export PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d)
cp ./*.py "$d/"
for m in experiment summary verify stress strip parity; do
  log=$m
  if [[ $m == experiment ]]; then log=scan; fi
  (cd "$d" && python3 "$m.py") | cmp - "$log.log"
done
for file in data.csv parity.csv stress.csv; do cmp "$d/$file" "$file"; done
echo 'All R115 tables and logs reproduced'
python3 -c 'import shutil,sys; shutil.rmtree(sys.argv[1])' "$d"
