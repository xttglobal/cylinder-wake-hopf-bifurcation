#!/bin/sh
# Run from certificates/exterior/flux, supplying a private output directory, build and shell range,
# then explicit paths to the executable and sources.bin in that directory.
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p "$1"
sha256sum base.py flow.npz ball.c ball.py extract.c nets.py sources.py source10.txt grad1600.txt source1800.txt jet.npz incidents.cpp sweep.inc ../tpc/d4c.cpp ../runs/local_rows.txt
cp base.py flow.npz ball.c ball.py extract.c nets.py sources.py source10.txt grad1600.txt source1800.txt jet.npz "$1"
if test "$2" = b; then
    g++ -std=c++17 -O2 -fno-tree-vectorize -mno-fma -ffp-contract=off -o "$5" incidents.cpp
else
    g++ -std=c++17 -O3 -mno-fma -ffp-contract=off -o "$5" incidents.cpp
fi
(cd "$1"; python3 -B sources.py sources.bin)
"$5" "$6" cover "$3" "$4" "${7:-0}"
