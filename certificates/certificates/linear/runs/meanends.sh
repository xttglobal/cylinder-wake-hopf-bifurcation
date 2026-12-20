#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -std=c++17 -O3 -ffp-contract=off tools/meanends.cpp -o runs/meanends.$$.o
python3 -u tools/mean.py --exe runs/meanends.$$.o --ends "$@"
