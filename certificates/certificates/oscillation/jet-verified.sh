#!/bin/bash
set -euo pipefail
bash proof/build.sh jet
bash proof/jet.sh "$1" > "proof/test-$1.txt"
