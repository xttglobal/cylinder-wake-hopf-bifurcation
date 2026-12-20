#!/usr/bin/env bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 ORDER=5 EXP_PART=0 PYTHONDONTWRITEBYTECODE=1
option=-DWAKE
if (( $1 >= 115 )); then option=-DEXP_PART; export EXP_PART=1; fi
g++ -std=c++17 -O3 -DWAKE "$option" -ffp-contract=off -mavx2 -mno-fma -fPIC -shared -o "proof/rot-$1.so" rotated.cpp
python3 checked_charts.py "$1" "proof/sup-$1.npz" "./proof/rot-$1.so" >"proof/chart-$1.txt"
