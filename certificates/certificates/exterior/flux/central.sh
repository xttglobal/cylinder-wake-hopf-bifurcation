#!/bin/sh
# Build, four witness logs, two output price tables, two private binary paths.
set -eu
case "$1" in
    a) opt=-O3 ;;
    b) opt="-O2 -fno-tree-vectorize" ;;
    *) exit 2 ;;
esac
sha256sum "$2" "$3" "$4" "$5" rings.py ring_tables.py central.sh wake.sh interpolate.cpp integrate.cpp offwake.cpp prices.h incidents.cpp sweep.inc observed.h serial-core.inc ../serial/d4c.cpp ../far3/enclosed.h ../runs/local_rows.txt
python3 -B ring_tables.py "$1" "$6" "$7" "$2" "$3" "$4" "$5"
g++ -std=c++17 $opt -ffp-contract=off -mno-fma interpolate.cpp -o "$8"
g++ -std=c++17 $opt -ffp-contract=off -mno-fma integrate.cpp -o "$9"
"$8" "$6" 2 .0024999 .006001 0 1.8 24.25 2 .0059999 .040001 0 2.55 24.25 \
    2 .039999 .300001 0 3.88 24.25 2 .299999 25.00001 0 5.1 24.25 \
    2 24.99999 60 0 4.8 24.25 3 .047999 60 0 4.2 24.25
"$9" "$6" "$7" 24.25 24.25 1 1.015
if "$8" "$6" 2 .25 .28 0 .2 2; then exit 3; else test "$?" = 1; fi
if "$9" "$6" "$7" 2 24.25 1 1.015; then exit 3; else test "$?" = 1; fi
echo BOTH CONTROLS REJECTED
