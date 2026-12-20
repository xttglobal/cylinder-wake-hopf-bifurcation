#!/bin/bash
# Build only once for both endpoint passes.
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -std=c++17 -O3 -ffp-contract=off tools/meanext.cpp -o runs/meanext.$$.o
g++ -std=c++17 -O3 -ffp-contract=off tools/meanends.cpp -o runs/meanends.$$.o
runs/meanext.$$.o 3e-8
python3 -u tools/mean.py --exe runs/meanends.$$.o --ends
python3 -u tools/mean.py --exe runs/meanends.$$.o --ends --adj
