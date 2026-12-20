#!/bin/bash
set -euo pipefail
cd verified/base
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -fno-math-errno blend.cpp -lflint -lmpfr -lgmp -o blend.bin
WAKE=1 python3 input.py 167 174 | ./blend.bin "$@"
