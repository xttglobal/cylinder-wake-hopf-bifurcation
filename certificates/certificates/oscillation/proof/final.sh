#!/bin/bash
set -euo pipefail
source "$(dirname "$0")"/env.sh
sha256sum -c proof/inputs.sha256
python3 -u proof/gate.py
bash proof/chain.sh
