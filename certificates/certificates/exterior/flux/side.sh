#!/bin/sh
set -eu
case "$1" in
    a) opt=-O3 ;;
    b) opt="-O2 -fno-tree-vectorize" ;;
    *) exit 2 ;;
esac
sha256sum collar.cpp offwake.cpp displacement.h taper.h incidents.cpp sweep.inc observed.h serial-core.inc ../serial/d4c.cpp ../far3/enclosed.h ../runs/local_rows.txt prices.txt "$2"
g++ -std=c++17 $opt -DENERGY_TWO -ffp-contract=off -mno-fma collar.cpp -o "$3"
"$3" "$2" 2 .0025 .006 1.8 6.5 2 .006 .04 2.55 6.5 2 .04 .3 3.88 6.5 \
    2 .3 25 5.1 6.5 2 25 60 4.8 5
if "$3" "$2" 2 .3 25 5 6.5; then exit 3; else test "$?" = 1; fi
echo CONTROL REJECTED
