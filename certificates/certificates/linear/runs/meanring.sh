#!/bin/bash
# Replay the signed collar and annulus estimates.
set -eu -o pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
g++ -std=c++17 -O3 -ffp-contract=off tools/meanring.cpp -o runs/mring.$$.o
g++ -std=c++17 -O3 -ffp-contract=off tools/meansigned.cpp -o runs/msign.$$.o
python3 -Bc 'import sys; sys.path.insert(0,"tools"); import mean; sys.stdout.buffer.write(mean.np.load(mean.pinned("mean"))["coef"][-6:].tobytes())' | runs/msign.$$.o .00528
python3 -u tools/mean.py --adj --ends --collar --exe runs/mring.$$.o
