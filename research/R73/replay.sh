#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS --quiet
python3 finalcheck.py | diff -u verification.txt -
python3 layers.py | diff -u layers.csv -
if [[ ${1:-} != --full ]]; then exit 0; fi
out=$(mktemp -d)
echo "Replay in $out"
mkdir "$out/R73" "$out/R72_review"
cp *.cpp *.py *.sh "$out/R73/"
cp ../R72_review/cross.txt "$out/R72_review/"
here=$PWD
cd "$out/R73"
export OMP_NUM_THREADS=24
for p in scan support massdp; do g++ -std=c++20 -O3 -march=native -fopenmp "$p.cpp" -o "$p"; done
python3 run.py ./scan
bash extra.sh ./scan >extra.csv
bash wide.sh ./scan >wide.csv
bash support.sh ./support >support.csv
./massdp >massdp.csv
for k in 8 9 10; do ./scan "$k" 2 "$(python3 -c "print((3**($k+3)-1).bit_length())")" "$((3*k))" 16777216; done >reference.csv
python3 summary.py >checks.txt
python3 layers.py >layers.csv
python3 finalcheck.py >verification.txt
for f in *.csv *.txt; do cmp "$f" "$here/$f"; done
echo "Full replay passed"
