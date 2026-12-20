#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -std=c++17 -O3 -ffp-contract=off -fPIC -shared ../oscillation/tools/polyprod.cpp -o runs/polyprod.$$.so
mv runs/polyprod.$$.so runs/polyprod.so
python3 -u tools/transport.py "$@"
