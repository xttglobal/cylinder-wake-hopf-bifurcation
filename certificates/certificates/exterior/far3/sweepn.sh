#!/bin/sh
# sweepn.sh CC GOAL GOAL2 r0 r1 ratio DR DQ TAU0 out B4 : far numbers on targets r0 <= |x| <= r1, every cell certified line by line in OUT, compiler and hashes in OUT.cc.
# CC = a (g++ -O3 with fma) or b (the independent rerun: clang++ where there is one, else g++ -O2 without fused multiply-add).  GOAL2 = - : first weight only (targets beyond R2).
# It always compiles its own binary from source.  Every variable that changes the computation is unset or set here.
unset PW HTAB K2TAB KC RRO DBG DBG2 DBG3 DBG4 GOAL2 DR DQ TAU0 TL DSC NORW FW B4 TIMED
cc=$1; goal=$2; [ "$3" = - ] || export GOAL2="$3"
export B4="${11}" DR="$7" DQ="$8" TAU0="$9"; out="${10}"
mkdir -p "$(dirname "$out")"; bin="./bin_$(basename "$out" .txt)"
if [ "$cc" = a ]; then c="g++ -std=c++17 -O3 -mavx2 -mfma -Wno-psabi"
elif command -v clang++ >/dev/null 2>&1; then c="clang++ -std=c++17 -O3 -mavx2 -mfma -ffp-exception-behavior=maytrap -Wno-psabi"
else c="g++ -std=c++17 -O2 -mavx2 -mno-fma -ffp-contract=off -Wno-psabi"; fi
$c -o "$bin" near3.cpp || exit 2
{ echo "$c"; $(echo "$c" | cut -d' ' -f1) --version | head -1; echo "args $*"; sha256sum near3.cpp ./htab.bin ./k2tab.bin; } > "$out.cc"
"$bin" sweep "$goal" "$4" "$5" "$6" > "$out"; rc=$?
exit $rc
