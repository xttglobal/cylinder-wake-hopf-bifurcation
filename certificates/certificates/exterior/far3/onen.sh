#!/bin/sh
# onen.sh CC GOAL GOAL2 r0 r1 th TAU0 B4 out p0 p1 ... pn : near3 'one' on the target cells r0 <= |x| <= r1, chart th,
# coordinate in [p(i-1), p(i)], i = 1..n; every cell certified line by line in OUT (C ... lines and one END per cell),
# compiler and hashes in OUT.cc.  Used to finish a strip a sweep left incomplete (cover.py names it); pool OUT with
# the sweep's file in cover.py (sweep.txt+out.txt).  CC as in sweepn.sh.  It always compiles its own binary from source.
# The breakpoints of the n1 and n2 tails split [b_last, PIU] into 32 and 8 equal parts (python repr).
unset PW HTAB K2TAB KC RRO DBG DBG2 DBG3 DBG4 GOAL2 DR DQ TAU0 TL DSC NORW FW B4 TIMED
cc=$1; goal=$2; [ "$3" = - ] || export GOAL2="$3"
r0=$4; r1=$5; th=$6; export TAU0="$7" B4="$8"; out="$9"; args="$*"; shift 9
mkdir -p "$(dirname "$out")"; bin="./bin_$(basename "$out" .txt)"
if [ "$cc" = a ]; then c="g++ -std=c++17 -O3 -mavx2 -mfma -Wno-psabi"
elif command -v clang++ >/dev/null 2>&1; then c="clang++ -std=c++17 -O3 -mavx2 -mfma -ffp-exception-behavior=maytrap -Wno-psabi"
else c="g++ -std=c++17 -O2 -mavx2 -mno-fma -ffp-contract=off -Wno-psabi"; fi
$c -o "$bin" near3.cpp || exit 2
{ echo "$c"; $(echo "$c" | cut -d' ' -f1) --version | head -1; echo "args $args"; sha256sum near3.cpp ./htab.bin ./k2tab.bin; } > "$out.cc"
: > "$out"; rc=0; a=$1; shift
for b in "$@"; do
  "$bin" one "$goal" "$r0" "$r1" "$th" "$a" "$b" >> "$out" || rc=1
  a=$b
done
rm -f "$bin"; exit $rc
