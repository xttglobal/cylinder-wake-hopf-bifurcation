#!/bin/bash
# Regenerate the check records of Computation 3.2 and of the lift in
# Computation 4.3 from fresh member logs. Run from this directory:
#   bash checks.sh MEMBERS
# where MEMBERS is the folder (relative to far3) holding spatial-N.log
# and refineK-N.log for every member listed in far3/checks/replay.txt.
# Needs clang++ for the strip kernel. Writes the records in place.
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
m=${1:?member folder}
cd far3
python3 -B table_exact.py >checks/tables.log
python3 -B enclosed_constants.py >checks/constants.log
python3 -B enclosed_cells.py >checks/mesh.log
python3 -B balance.py enclosed_mesh.zip enclosed.h balance.inc enclosed.cpp far3.cpp htab.bin k2tab.bin >"$m/balance.log"
gzip -n -c "$m/balance.log" >checks/balance.log.gz
python3 -B balance_check.py >checks/balance-check.log
python3 -B enclosed_check.py pack checks/restricted.zip "$m"/spatial-8[0-9].log "$m"/spatial-9[0-3].log
python3 -B enclosed_check.py pack checks/spatial.zip "$m"/spatial-[0-9].log "$m"/spatial-[1-7][0-9].log "$m"/refine*-[0-9]*.log
python3 -B enclosed_check.py restricted checks/restricted.zip >checks/restricted-check.log
python3 -B enclosed_check.py checks/restricted.zip checks/spatial.zip >checks/spatial-check.log
MEMBER=0 python3 -B enclosed_replay.py refine4 checks/spatial.zip enclosed_mesh.zip htab.bin k2tab.bin enclosed.cpp enclosed.h far3.cpp near3.cpp enclosed_pair.inc enclosed_pair.py >checks/direct.log
cd ..
sh strip_direct.sh clang++ far3/checks/strip >far3/checks/strip.log
python3 -B strip_ratios.py >far3/checks/strip-ratios.log
cd tail
python3 -B tail_phi.py 800 >runs/tail_phi_800.txt
# The block header is read by tail_cut.py; the other headers name the program version.
{ echo '=== tail_constants.py 1.25e14 --U=1e15'; python3 -B tail_constants.py 1.25e14 --U=1e15; } >runs/tail_constants_1e15.txt
h=$(sha256sum tail_cut.py | cut -c1-16)
{ echo "=== python3 tail_cut.py   sha256 $h"; python3 -B tail_cut.py; } >runs/tail_cut_1.07e15.txt
{ echo "=== python3 tail_cut.py --control  sha256 $h"; python3 -B tail_cut.py --control; } >runs/tail_cut_1.07e15_control.txt
python3 -B tail_exact.py >runs/tail-exact.log
cd ../serial
python3 -B d4_enclosed.py B d4_enclosed.cpp d4c.cpp ../far3/enclosed.h d4c_head.inc d4c_body.inc >"../far3/$m/serial.log"
gzip -n -c "../far3/$m/serial.log" >checks/serial.log.gz
python3 -B verify.py checks/serial.log.gz >checks/serial-check.log
echo checks done
