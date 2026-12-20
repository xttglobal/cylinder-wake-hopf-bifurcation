#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
g++ -std=c++17 -O3 -ffp-contract=off -mno-fma -o proof/incidents incidents.cpp
{
    sha256sum base.py flow.npz ball.c ball.py extract.c nets.py sources.py source10.txt grad1600.txt source1800.txt jet.npz incidents.cpp sweep.inc observed.h serial-core.inc ../serial/d4c.cpp ../far3/enclosed.h ../runs/local_rows.txt
    python3 -B sources.py proof/sources.bin
    sha256sum proof/sources.bin
    proof/incidents proof/sources.bin cover 0 "${1:-18}" 0
} >"proof/incident-${1:-18}.txt"
