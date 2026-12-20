#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export COLLAR_BIN=proof/collar FLUX_DENSITY=proof/density.bin
python3 -B ray_mass.py proof/density.bin >proof/ray.txt
sh collar.sh a >proof/collar_a.log
sh side.sh a proof/density.bin proof/side >proof/side_direct_a.log
