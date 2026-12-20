#!/bin/bash
set -euo pipefail
cd verified/base
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -fno-math-errno base.cpp -lflint -lmpfr -lgmp -o base.bin
python3 input.py "$@" | ./base.bin
