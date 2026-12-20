#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -O3 -std=c++17 -ffp-contract=off tools/nearmeasure/product.cpp -o runs/meanproduct.$$.o
python3 tools/nearmeasure/product.py "$@" | runs/meanproduct.$$.o
