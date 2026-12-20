#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
if [[ -e /usr/lib/libopenblas64_.so ]]; then
    gcc -O2 -shared -fPIC tools/shim.c -o "runs/shim.$$.so" -ldl
else
    gcc -shared -fPIC -x c /dev/null -o "runs/shim.$$.so" -Wl,--no-as-needed -l:liblapack.so.3 -l:libblas.so.3
fi
mv "runs/shim.$$.so" runs/shim.so
bash proof/build.sh joint "$@"
