#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
"${CXX:-g++}" -std=c++17 -O3 "$src/generate.cpp" -o generate
./generate
sha256sum -c "$src/vectors.sha256"
python3 -I "$src/verify.py"
