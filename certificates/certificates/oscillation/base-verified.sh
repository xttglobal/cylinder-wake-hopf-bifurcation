#!/bin/bash
set -euo pipefail
bash proof/build.sh base
bash proof/base.sh "$1" > "proof/base-$1.txt"
tail -n 6 "proof/base-$1.txt"
