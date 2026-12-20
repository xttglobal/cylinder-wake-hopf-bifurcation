#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
src=$1
shift
exe=runs/verified/$src.$$.bin
trap 'rm -f "$exe"' EXIT
g++ -std=c++17 -O3 -ffp-contract=off -frounding-math -fno-math-errno tools/"$src".cpp -o "$exe"
python3 -u tools/mean.py --exe "$exe" "$@"
