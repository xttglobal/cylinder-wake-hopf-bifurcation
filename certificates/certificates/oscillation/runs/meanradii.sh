#!/bin/bash
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
[ -e runs/shim.so ] || gcc -O2 -shared -fPIC tools/shim.c -o runs/shim.so -ldl
LD_PRELOAD=runs/shim.so python3 -u tools/meanradii.py "$@"
