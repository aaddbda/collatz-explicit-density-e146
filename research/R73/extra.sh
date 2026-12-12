#!/bin/bash
set -eu
export OMP_NUM_THREADS=24
head -1 results.csv
for k in 8 9 10 11 12 13 14; do
  "$1" "$k" 2 "$((2*k))" "$((2*k+6))" 16777216
done
"$1" 15 3 30 34 16
"$1" 14 3 29 34 16777216
