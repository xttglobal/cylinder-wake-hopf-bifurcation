#!/bin/sh
# onef.sh CC GOAL GOAL2|- CHKOUT OUT [PAO] : far3 'one' (drive2) on every FAILED cell of the chk output CHKOUT, each started at that cell's own tau;
# every piece certified line by line in OUT (C ... lines and one END per cell), compiler and hashes in OUT.cc.  The far3 counterpart of onen.sh,
# for the patch of a chk FAILED cell; pool OUT with the chk output in cover.py -p (chk.txt+out.txt).  CC as in sweep3.sh.  It compiles from source.
unset PW HTAB K2TAB KC RRO DBG DBG2 DBG3 DBG4 GOAL2 DR DQ TAU0 TL DSC NORW FW B4 TIMED PAO NZC
cc=$1; goal=$2; [ "$3" = - ] || export GOAL2="$3"; in=$4; out=$5; [ -n "$6" ] && [ "$6" != - ] && export PAO="$6"
mkdir -p "$(dirname "$out")"; bin="./bin_$(basename "$out" .txt)"
if [ "$cc" = a ]; then c="g++ -std=c++17 -O3 -mavx2 -mfma -Wno-psabi"
elif command -v clang++ >/dev/null 2>&1; then c="clang++ -std=c++17 -O3 -mavx2 -mfma -ffp-exception-behavior=maytrap -Wno-psabi"
else c="g++ -std=c++17 -O2 -mavx2 -mno-fma -ffp-contract=off -Wno-psabi"; fi
$c -o "$bin" far3.cpp || exit 2
{ echo "$c"; $(echo "$c" | cut -d' ' -f1) --version | head -1; echo "args $*"; sha256sum far3.cpp "$in" ./htab.bin ./k2tab.bin; } > "$out.cc"
: > "$out"; rc=0
grep '^FAILED' "$in" > "$out.cells"
while read -r f r0 r1 th a b e E t tau; do
  TAU0="$tau" "$bin" one "$goal" "$r0" "$r1" "$th" "$a" "$b" >> "$out" || rc=1
done < "$out.cells"
rm -f "$bin" "$out.cells"; exit $rc
