#!/bin/bash
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
[ -e runs/shim.so ] || gcc -O2 -shared -fPIC tools/shim.c -o runs/shim.so -ldl
if [ ! -e runs/polyprod.so ] || [ tools/polyprod.cpp -nt runs/polyprod.so ]; then
  g++ -std=c++17 -O3 -ffp-contract=off -fPIC -shared tools/polyprod.cpp -o runs/polyprod.$$.so
  mv runs/polyprod.$$.so runs/polyprod.so
fi
LD_PRELOAD=runs/shim.so python3 -u tools/doublecheck.py "$@"
