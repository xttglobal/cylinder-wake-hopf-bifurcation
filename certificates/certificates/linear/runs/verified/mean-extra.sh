#!/bin/bash
set -eu -o pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exe=runs/verified/extra.$$.bin
trap 'rm -f "$exe"' EXIT
compile(){
    g++ -std=c++17 -O3 -ffp-contract=off -frounding-math -fno-math-errno "$@" -o "$exe"
}
case "$1" in
transport) compile tools/meanext.cpp; "$exe" 3e-8 ;;
imaginary) compile -DIMAGINARY tools/meanext.cpp; "$exe" 1.26e-7 ;;
ends) compile tools/meanends.cpp
    python3 -u tools/mean.py --exe "$exe" --ends
    python3 -u tools/mean.py --exe "$exe" --ends --adj ;;
ring) compile tools/meansigned.cpp
    python3 -Bc 'import sys; sys.path.insert(0,"tools"); import mean; sys.stdout.buffer.write(mean.np.load(mean.pinned("mean"))["coef"][-6:].tobytes())' | "$exe" .00528
    compile tools/meanring.cpp
    python3 -u tools/mean.py --adj --ends --collar --exe "$exe" ;;
*) exit 2 ;;
esac
