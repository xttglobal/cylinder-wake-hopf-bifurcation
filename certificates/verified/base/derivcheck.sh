#!/bin/bash
set -euo pipefail
cd verified/base
g++ -std=c++17 -O3 -frounding-math -ffp-contract=off -fno-math-errno derivcheck.cpp -lflint -lmpfr -lgmp -o derivcheck.bin
python3 -I -B derivcheck.py
