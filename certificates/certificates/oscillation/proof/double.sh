#!/bin/bash
set -euo pipefail
source "$(dirname "$0")"/env.sh
python3 -u proof/double.py "$@"
