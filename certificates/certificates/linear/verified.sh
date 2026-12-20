#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
case "$1" in
    constants) python3 tools/source_constants.py ;;
    branch) python3 tools/branch.py data/base_spline.npz 262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4 ;;
    variation)
        shift
        python3 -u tools/variation.py data/base_spline.npz 262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4 "$@" ;;
    transport)
        shift
        python3 -u tools/transport.py data/base_spline.npz "$@" ;;
    collar)
        shift
        python3 -u tools/dual.py collar extended cut=1800 "$@" ;;
    returnrows)
        shift
        python3 -B -u tools/verified_rows.py "$@" ;;
    stencil|boxes|boxescontrol) python3 -B -u tools/replay_boxes.py "$@" ;;
    source10|source1800|grad1600) python3 -u tools/replay_source.py --table "$1" ;;
    dual1600|dual1800|bulk1600|bulk1800|gradient|lift_grad)
        name=$1
        shift
        case $name in
            dual*) python3 -u tools/dual.py trace extended cut=${name:4} "$@" ;;
            bulk1600) python3 -u tools/source.py runs/source10.txt extended cut=1600 "$@" ;;
            bulk1800) python3 -u tools/source.py runs/source1800.txt extended cut=1800 "$@" ;;
            gradient) python3 -u tools/gradient.py runs/grad1600.txt "$@" ;;
            lift_grad) python3 -u tools/lift_grad.py runs/grad1600.txt "$@" ;;
        esac ;;
    a|s) python3 -u tools/replay_near.py "$1" ;;
    *) exit 2 ;;
esac
