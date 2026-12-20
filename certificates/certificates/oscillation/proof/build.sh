#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=tools
if [[ ! -e runs/polyprod.so ]]; then
    g++ -std=c++17 -ffp-contract=off -O3 -fPIC -shared tools/polyprod.cpp -o runs/polyprod.$$.so
    mv runs/polyprod.$$.so runs/polyprod.so
fi
flags=(-mavx2 -mfma)
if grep -qw avx512f /proc/cpuinfo; then flags+=(-mavx512f -mavx512dq -mavx512vl -mprefer-vector-width=512); fi
for src in "$@"; do
    g++ -std=c++20 -fPIC -shared -O3 "${flags[@]}" -ffp-contract=off -frounding-math -fno-fast-math -fno-math-errno -fopenmp-simd -Wall proof/"$src".cpp -o runs/"$src".$$.so
    mv runs/"$src".$$.so runs/"$src".so
done
