#!/bin/bash
set -euo pipefail
source "$(dirname "$0")"/env.sh
LD_PRELOAD=$PWD/runs/shim.so python3 -u proof/separation.py "$@"
