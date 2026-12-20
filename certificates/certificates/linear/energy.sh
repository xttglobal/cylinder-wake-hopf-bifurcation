#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 tools/branch.py data/base_spline.npz 262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4
python3 tools/replay_near.py s
python3 tools/replay_near.py a
