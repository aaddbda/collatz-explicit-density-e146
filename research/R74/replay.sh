#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS --quiet
tmp=$(mktemp -d)
cp verify.py N*.csv band*.csv "$tmp"
(cd "$tmp"; python3 verify.py > log)
diff -u verification.txt "$tmp/log"
diff -u track.csv "$tmp/track.csv"
if [[ ${1:-} == --lean ]]; then bash lean.sh | diff -u lean.log -; fi
if [[ ${1:-} == --full ]]; then
 export OMP_NUM_THREADS=24
 for p in cost band; do
  g++ -std=c++20 -O3 -march=native -fopenmp "$p.cpp" -o "$tmp/$p"
  prefix=N
  if [[ $p == band ]]; then prefix=band; fi
  for n in {1..5}; do
   "$tmp/$p" "$n" "$((17-n))" | diff -u "$prefix$n.csv" -
  done
 done
fi
