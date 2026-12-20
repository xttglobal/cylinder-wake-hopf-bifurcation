#!/bin/sh
# sweep3.sh CC GOAL GOAL2 r0 r1 ratio DR DQ TAU0 out [DEFS] : far numbers on targets r0 <= |x| <= r1, every cell certified line by line in OUT, compiler and hashes in OUT.cc.
# CC = a (g++ -O3 with fma) or b (the independent rerun: clang++ where there is one, else g++ -O2 without fused multiply-add).  GOAL2 = - : first weight only (targets beyond R2).
# DEFS (optional) = extra -D flags, e.g. -DRECUT (sources |y| >= R_e only: q_e, eps_e); recorded in OUT.cc with the compiler line.  Use - for none.
# PAO (optional, 12th) = the partition-of-unity scale PA for "out" targets (default .005); changes only the cost, printed on the END line.
# NZC (optional, 13th) = the give-up cap on source splits per target cell (default 2e5); steering and cost only, never the bound.
# It always compiles its own binary from source.  Every variable that changes the computation is unset or set here.
unset PW HTAB K2TAB KC RRO DBG DBG2 DBG3 DBG4 GOAL2 DR DQ TAU0 TL DSC NORW FW TIMED PAO NZC
cc=$1; goal=$2; [ "$3" = - ] || export GOAL2="$3"
export DR="$7" DQ="$8" TAU0="$9"; out="${10}"
mkdir -p "$(dirname "$out")"; bin="./bin_$(basename "$out" .txt)"
if [ "$cc" = a ]; then c="g++ -std=c++17 -O3 -mavx2 -mfma -Wno-psabi"
elif command -v clang++ >/dev/null 2>&1; then c="clang++ -std=c++17 -O3 -mavx2 -mfma -ffp-exception-behavior=maytrap -Wno-psabi"
else c="g++ -std=c++17 -O2 -mavx2 -mno-fma -ffp-contract=off -Wno-psabi"; fi
[ -n "${11}" ] && [ "${11}" != - ] && c="$c ${11}"
[ -n "${12}" ] && export PAO="${12}"
[ -n "${13}" ] && [ "${13}" != - ] && export NZC="${13}"
$c -o "$bin" far3.cpp || exit 2
{ echo "$c"; $(echo "$c" | cut -d' ' -f1) --version | head -1; echo "args $*"; sha256sum far3.cpp ./htab.bin ./k2tab.bin; } > "$out.cc"
"$bin" sweep "$goal" "$4" "$5" "$6" > "$out"; rc=$?
rm -f "$bin"; exit $rc
