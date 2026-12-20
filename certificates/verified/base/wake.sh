#!/bin/bash
set -euo pipefail
cd verified/base
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -fno-math-errno wake.cpp -lflint -lmpfr -lgmp -o wake.bin
WAKE=1 ONLY_PACKET=1 python3 input.py 167 174 | ./wake.bin "$@"
