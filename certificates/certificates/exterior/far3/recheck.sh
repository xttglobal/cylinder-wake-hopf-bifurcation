#!/bin/bash
# Re-evaluate the saved cell partitions, without an adaptive search.
set -eu
mkdir -p checked/runs
cp whole.sh cover.py checked/
check() {
  local file=$1; shift
  sh chk.sh "$1" "$2" "$3" "$4" "runs/$file" "checked/runs/$file" "${@:5}" || test "$?" -eq 1
}
check a_d1000.txt a far3 .77 .92 -
check a_d1000b.txt a far3 .77 .92 -
check a_d20.txt a far3 .77 .92 -
check a_d20b.txt a far3 .77 .92 -
check a_d2400.txt a far3 .77 .92 -
check a_d250.txt a far3 .77 .92 -
check a_d4800.txt a far3 .77 .92 -
check a_d80.txt a far3 .77 .92 -
check a_ee_ring.txt a far3 .01 - - -DRECUT
check a_n1.txt a near3 .77 .92 3
check a_n1t.txt a near3 .77 .92 3
check a_n2.txt a near3 .77 .92 3
check a_n2b.txt a near3 .77 .92 3
check a_n2t.txt a near3 .77 .92 3
check a_o1.txt a far3 .77 - -
check a_o2.txt a far3 .77 - -
check a_o3.txt a far3 .77 - -
check a_o4.txt a far3 .77 - -
check a_o5p.txt a far3 .77 - - - .001
check a_o7lo.txt a far3 .77 - - - .001 2e6
check a_qe1.txt a far3 .15 - - -DRECUT 1e-5 2e6
check a_qe2.txt a far3 .15 - - -DRECUT 1e-5 2e6
check a_qe3.txt a far3 .15 - - -DRECUT 1e-5 2e6
check a_ring.txt a near3 .28 .28 3
check b_chk_d1000.txt b far3 .77 .92 -
check b_chk_d1000b.txt b far3 .77 .92 -
check b_chk_d1000bx.txt b far3 .77 .92 - - .005
check b_chk_d20.txt b far3 .77 .92 -
check b_chk_d20b.txt b far3 .77 .92 -
check b_chk_d20bx.txt b far3 .77 .92 - - .005
check b_chk_d20x.txt b far3 .77 .92 - - .005
check b_chk_d2400.txt b far3 .77 .92 -
check b_chk_d250.txt b far3 .77 .92 -
check b_chk_d250x.txt b far3 .77 .92 - - .005
check b_chk_d4800.txt b far3 .77 .92 -
check b_chk_d4800x.txt b far3 .77 .92 - - .005
check b_chk_d80.txt b far3 .77 .92 -
check b_chk_d80x.txt b far3 .77 .92 - - .005
check b_chk_n1.txt b near3 .77 .92 3
check b_chk_n2.txt b near3 .77 .92 3
check b_chk_n2b.txt b near3 .77 .92 3
check b_chk_n2t.txt b near3 .77 .92 3
check b_chk_n2x.txt b near3 .77 .92 3
check b_chk_o1.txt b far3 .77 - -
check b_chk_o1x.txt b far3 .77 - - - .005
check b_chk_o2.txt b far3 .77 - -
check b_chk_o3.txt b far3 .77 - -
check b_chk_o4.txt b far3 .77 - -
check b_chk_o7lo.txt b far3 .77 - - - .001 2e6
check b_chk_ring.txt b near3 .28 .28 3
check b_ee_ring.txt b far3 .01 - - -DRECUT
check b_n1t.txt b near3 .77 .92 3
check b_o5p.txt b far3 .77 - - - .001
check b_qe1.txt b far3 .15 - - -DRECUT 1e-5 2e6
check b_qe2.txt b far3 .15 - - -DRECUT 1e-5 2e6
check b_qe3.txt b far3 .15 - - -DRECUT 1e-5 2e6
(cd checked && sh whole.sh)
