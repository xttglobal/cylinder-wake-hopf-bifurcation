#!/bin/sh
# From certificates/exterior/flux. Arguments: private directory, build a/b, executable and density paths.
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p "$1"
sha256sum base.py flow.npz ball.c ball.py extract.c nets.py sources.py density.py jet.npz incidents.cpp sweep.inc ../tpc/d4c.cpp ../runs/local_rows.txt prices.txt offwake.cpp displacement.h taper.h exterior.inc
cp base.py flow.npz ball.c ball.py extract.c nets.py sources.py density.py jet.npz "$1"
if test "$2" = b; then
    g++ -std=c++17 -O2 -fno-tree-vectorize -mno-fma -ffp-contract=off -o "$3" offwake.cpp
else
    g++ -std=c++17 -O3 -mno-fma -ffp-contract=off -o "$3" offwake.cpp
fi
(cd "$1"; python3 -B density.py density.bin)
"$3" "$4" cover 0 27
