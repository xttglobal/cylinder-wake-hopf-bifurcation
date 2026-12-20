#!/bin/sh
set -eu
case $1 in
    a) bin=../runs/exterior_a/collar; den=../runs/exterior_a/density.bin; opt=-O3 ;;
    b) bin=../runs/exterior_b/collar; den=../runs/exterior_b/density.bin; opt="-O2 -fno-tree-vectorize" ;;
    *) exit 2 ;;
esac
bin=${COLLAR_BIN:-$bin}; den=${FLUX_DENSITY:-$den}
g++ -std=c++17 $opt -ffp-contract=off -mno-fma collar.cpp -o "$bin"
"$bin" "$den" \
    2 0 .0009765625 0 6.5 2 .0009765625 .0025 0 6.5 \
    3 0 .0009765625 0 6.5 3 .0009765625 .048 0 6.5 \
    2 .0025 .02 3 6.5 2 .02 .1 3.5 6.5 2 .1 .5 4.4 6.5 2 .5 1 5 6.5 2 1 25 5.8 6.5 \
    3 .048 .5 3 6.5 3 .5 3 3.5 6.5 3 3 25 4.2 6.5 3 25 60 4.2 5 \
    0 0 .0009765625 5 6.5 1 0 .0009765625 5 6.5 0 .0009765625 25 5 6.5 1 .0009765625 25 5 6.5
if "$bin" "$den" 2 1 25 5 6.5; then exit 3; else test "$?" = 1; fi
echo CONTROL REJECTED
