#!/bin/bash
set -euo pipefail
cd verified/base
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -fno-math-errno envelope.cpp -lflint -lmpfr -lgmp -o envelope.bin
python3 input.py "$@" | ./envelope.bin
