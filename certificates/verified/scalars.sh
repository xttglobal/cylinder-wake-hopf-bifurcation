#!/bin/bash
# From the folder that holds verified/, run bash verified/scalars.sh | tee verified/scalars.log
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
cd certificates/exterior
python3 -I close_interval.py split_I.txt
cd ../linear
python3 -B tools/target.py
python3 -B runs/verified/mean-gate.py
export PYTHONPATH=tools
python3 -B -c 'import continuation; continuation.prices()'
