#!/bin/bash
set -eu
export OMP_NUM_THREADS=24
echo k,N,lo,hi,period,zeros,longest,index,required_hi
for n in 1 2 3 4 5; do
 k=$((18-n))
 if ((k>16)); then k=16; fi
 "$1" "$n" "$k"
done
