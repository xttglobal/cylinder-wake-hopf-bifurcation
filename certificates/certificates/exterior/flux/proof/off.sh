#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
g++ -std=c++17 -O3 -ffp-contract=off -mno-fma -o proof/off offwake.cpp
{
    sha256sum base.py flow.npz ball.c ball.py extract.c nets.py sources.py density.py jet.npz incidents.cpp sweep.inc observed.h serial-core.inc ../serial/d4c.cpp ../far3/enclosed.h ../runs/local_rows.txt prices.txt offwake.cpp displacement.h taper.h exterior.inc
    python3 -B density.py proof/density.bin
    sha256sum proof/density.bin
    proof/off proof/density.bin cover 0 "${1:-27}"
} >"proof/off-${1:-27}.txt"
