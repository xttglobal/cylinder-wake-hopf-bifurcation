#!/bin/sh
# From tools/ check the two compiler covers, the inner strip and controls.
set -eu
export OPENBLAS_NUM_THREADS=1
python3 strip.py
python3 strip.py --control
cd far3
sh whole.sh
