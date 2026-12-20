#!/bin/bash
set -eu
if [ "$#" -eq 0 ]; then
  set -- --steady --mode runs/modeC.npz certificates/mode.txt runs/base_spline.npz runs/jetC_data.npz \
    certificates/base.txt certificates/jet.txt certificates/separation.txt \
    certificates/annulus.txt certificates/derivative.txt certificates/response.txt
fi
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
[ -e runs/shim.so ] || gcc -O2 -shared -fPIC tools/shim.c -o runs/shim.so -ldl
if [ ! -e runs/polyprod.so ] || [ tools/polyprod.cpp -nt runs/polyprod.so ]; then
  g++ -std=c++17 -O3 -ffp-contract=off -fPIC -shared tools/polyprod.cpp -o runs/polyprod.$$.so
  mv runs/polyprod.$$.so runs/polyprod.so
fi
if [ ! -e runs/joint.so ] || [ tools/joint.cpp -nt runs/joint.so ]; then
  g++ -std=c++17 -O3 -ffp-contract=off -shared -fPIC tools/joint.cpp -o runs/joint.$$.so
  mv runs/joint.$$.so runs/joint.so
fi
LD_PRELOAD=runs/shim.so python3 -u tools/assemble.py "$@"
