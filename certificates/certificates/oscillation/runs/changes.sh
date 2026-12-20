#!/bin/bash
# Run from certificates/oscillation. Install only reports from successful producers.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for k in U Z; do
  bash runs/meanchange.sh "$k" >"runs/mean-change-$k.log.tmp"
  mv "runs/mean-change-$k.log.tmp" "runs/mean-change-$k.log"
  bash runs/meanchange.sh "$k" --sample >"runs/sample-$k.log.tmp"
  mv "runs/sample-$k.log.tmp" "runs/sample-$k.log"
done
python3 tools/change_controls.py >runs/change-controls.log.tmp
mv runs/change-controls.log.tmp runs/change-controls.log
bash runs/tight.sh >runs/final-tight.log.tmp
mv runs/final-tight.log.tmp runs/final-tight.log
