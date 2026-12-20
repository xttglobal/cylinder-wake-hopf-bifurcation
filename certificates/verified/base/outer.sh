#!/bin/bash
set -euo pipefail
cd verified/base
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -fno-math-errno outer.cpp -lflint -lmpfr -lgmp -o outer.bin
python3 input.py "$@" | ./outer.bin
