#!/bin/sh
# From certificates/exterior/flux. Regenerate the spline bounds, both parities and all quadratures.
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p "$1"
cp prices.txt ball.c ball.py base.py flow.npz jet.npz fields.py family_probe.py rotate.py scan.py verify.py powers.py trial.py spline.cpp flowcert.py ktable.py chart_flow.py bundle.py cover_angle.py certify.py quadrature.py elementary.h witness.cpp harmonic.cpp harmonics.py harmonic_check.py harmonic_run.py "$1"
cd "$1"
sha256sum *.py *.h *.c *.cpp flow.npz jet.npz
if test "$2" = b; then
    g++ -std=c++17 -O2 -ffp-contract=off -mno-fma -fno-tree-vectorize -shared -fPIC -o libharmonic.so harmonic.cpp
else
    g++ -std=c++17 -O3 -ffp-contract=off -mno-fma -shared -fPIC -o libharmonic.so harmonic.cpp
fi
python3 -B chart_flow.py sup sup.npz
python3 -B harmonic_run.py sup.npz ./libharmonic.so 11 "${3:-120}"
