#!/bin/bash
set -euo pipefail
k=$1
par=$2
p=${3:-4}
bash proof/jointbuild.sh cells element
bash proof/sep.sh "$k" "$par" "$p" >"proof/sep-$k$par.txt"
tail -n 6 "proof/sep-$k$par.txt"
