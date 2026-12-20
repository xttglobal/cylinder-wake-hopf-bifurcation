#!/bin/sh
# Supply build, density, raw exponential price log and a private work directory.
set -eu
case "$1" in
    a) opt=-O3 ;;
    b) opt="-O2 -fno-tree-vectorize" ;;
    *) exit 2 ;;
esac
mkdir -p "$4"
sha256sum transport.cpp barrier.cpp offwake.cpp displacement.h taper.h prices.h exterior.inc incidents.cpp sweep.inc observed.h serial-core.inc ../serial/d4c.cpp ../far3/enclosed.h ../runs/local_rows.txt prices.txt propagation.txt "$2" "$3"
g++ -std=c++17 $opt -ffp-contract=off -mno-fma transport.cpp -o "$5"
g++ -std=c++17 $opt -ffp-contract=off -mno-fma barrier.cpp -o "$6"
"$5" "$2" 1660 5.25 3200 3.675 2400 4.2 6400 2.625 > "$7"
"$6" "$3" "$7" propagation.txt "$2"
# Keep the first starting circle and halve every coefficient in its first row.
awk '$1=="BEGIN"{if(n++)exit;print;next}{printf "%s %s %s %.17g\n",$1,$2,$3,$4*.5}' propagation.txt > "$8"
if "$6" "$3" "$7" "$8" "$2"; then exit 3; else test "$?" = 1; fi
echo CONTROL REJECTED
