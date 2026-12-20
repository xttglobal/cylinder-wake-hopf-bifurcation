#!/bin/sh
# One private working directory. Chart center and half width in units of 1/137.
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 ORDER=5
mkdir -p "$1"
cp ball.c ball.py base.py flow.npz jet.npz fields.py family_probe.py rotate.py scan.py verify.py powers.py trial.py spline.cpp flowcert.py ktable.py chart_flow.py bundle.py cover_angle.py check_angle.py quadrature.py elementary.h angular.h witness.cpp rotated.cpp wake.h convex.h wake_check.py "$1"
cd "$1"
sha256sum *.py *.h *.c *.cpp flow.npz jet.npz
export EXP_PART=0
option=-DWAKE
case "$2" in
    ea|eb) option=-DEXP_PART; export EXP_PART=1 ;;
    a|b) ;;
    *) exit 2 ;;
esac
echo EXP_PART "$EXP_PART"
if test "$2" = b || test "$2" = eb; then
    g++ -std=c++17 -DWAKE "$option" -O2 -ffp-contract=off -mno-fma -fno-tree-vectorize -shared -fPIC -o librot.so rotated.cpp
else
    g++ -std=c++17 -DWAKE "$option" -O3 -ffp-contract=off -mno-fma -shared -fPIC -o librot.so rotated.cpp
fi
python3 -B chart_flow.py sup sup.npz
python3 -B chart_flow.py sup.npz chart.npz "$3" "$4" "$5"
python3 -B ktable.py 9 table.npz
shift 5
for token in "$@"; do
    d=${token%:*}
    rows=${token#*:}
    case "$rows" in
        all) python3 -B bundle.py chart.npz bundle.npz "$d" 5 0 1 2 3 4 ;;
        pair) python3 -B bundle.py chart.npz bundle.npz "$d" 5 2 3 ;;
        rest) python3 -B bundle.py chart.npz bundle.npz "$d" 5 0 1 4 ;;
        cross) python3 -B bundle.py chart.npz bundle.npz "$d" 5 4 ;;
        values) python3 -B bundle.py chart.npz bundle.npz "$d" 5 0 1 ;;
        *) exit 2 ;;
    esac
    python3 -B wake_check.py chart.npz bundle.npz table.npz ./librot.so
done
echo END OK
