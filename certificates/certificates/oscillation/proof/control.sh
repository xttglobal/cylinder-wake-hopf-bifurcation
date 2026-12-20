#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=tools
g++ -std=c++17 -ffp-contract=off -O3 -fPIC -shared tools/polyprod.cpp -o runs/polyprod.so
python3 proof/quad.py
python3 proof/traversal.py
