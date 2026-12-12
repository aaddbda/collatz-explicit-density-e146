#!/bin/bash
set -eu
export OMP_NUM_THREADS=24
head -1 results.csv
for k in 8 9 10 11 12 13 14; do
  lo=$(python3 -c "print((3**($k+3)-1).bit_length())")
  hi=$(python3 -c "import math;print(2*$k+math.ceil(math.sqrt(2*$k)))")
  "$1" "$k" 2 "$lo" "$hi" 16777216
done
