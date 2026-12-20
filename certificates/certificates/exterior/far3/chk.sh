#!/bin/sh
# chk.sh CC ENGINE GOAL GOAL2 IN OUT [B4] [DEFS] [PAO] [NZC] : the independent rerun of a finished first pass.  Every cell line of IN
# ('C r0 r1 th a b E E2 n tau | ...') is evaluated again at its own tau by ENGINE (far3 or near3, mode chk), built here by CC;
# OUT gets the cell again when it meets GOAL (and GOAL2) and FAILED otherwise, then one END line; compiler and hashes in OUT.cc.
# The settings that enter the evaluation are those of the first pass (its IN.cc): B4 (near3), DEFS and PAO (far3); - for none.
# NZC (far3): the give-up cap on source splits, as in the first pass (cost only; a cell that hits it is FAILED, never passed).
# DR, DQ and TAU0 steer the first pass only and do not enter.  Coverage is then checked on OUT with cover.py.
# CC = a (g++ -O3 with fma) or b (clang++ where there is one, else g++ -O2 without fused multiply-add).  It always compiles from source.
unset PW HTAB K2TAB KC RRO DBG DBG2 DBG3 DBG4 GOAL2 DR DQ TAU0 TL DSC NORW FW B4 TIMED PAO NZC
cc=$1; eng=$2; goal=$3; [ "$4" = - ] || export GOAL2="$4"; in=$5; out=$6
[ -n "$7" ] && [ "$7" != - ] && export B4="$7"
mkdir -p "$(dirname "$out")"; bin="./bin_chk_$(basename "$out" .txt)"
if [ "$cc" = a ]; then c="g++ -std=c++17 -O3 -mavx2 -mfma -Wno-psabi"
elif command -v clang++ >/dev/null 2>&1; then c="clang++ -std=c++17 -O3 -mavx2 -mfma -ffp-exception-behavior=maytrap -Wno-psabi"
else c="g++ -std=c++17 -O2 -mavx2 -mno-fma -ffp-contract=off -Wno-psabi"; fi
[ -n "$8" ] && [ "$8" != - ] && c="$c $8"
[ -n "$9" ] && [ "$9" != - ] && export PAO="$9"
[ -n "${10}" ] && [ "${10}" != - ] && export NZC="${10}"
$c -o "$bin" "$eng.cpp" || exit 2
{ echo "$c"; $(echo "$c" | cut -d' ' -f1) --version | head -1; echo "args $*"; sha256sum "$eng.cpp" "$in" ./htab.bin ./k2tab.bin; } > "$out.cc"
"$bin" chk "$goal" < "$in" > "$out"; rc=$?
rm -f "$bin"; exit $rc
