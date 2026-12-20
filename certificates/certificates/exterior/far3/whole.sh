#!/bin/sh
# Exact coverage in both passes. Run from tools/far3. A line marked FAILED
# contributes no cell. In pass b the successful patches fill those holes.
set -eu
python3 cover.py .28 .28 1600.005 1600.00501 runs/a_ring.txt
python3 cover.py .28 .28 1600.005 1600.00501 runs/b_chk_ring.txt
python3 cover.py .77 .92 1600.005 6400 \
  runs/a_n1.txt+runs/a_n1t.txt runs/a_n2.txt+runs/a_n2t.txt runs/a_n2b.txt \
  runs/a_d20.txt runs/a_d20b.txt runs/a_d80.txt runs/a_d250.txt \
  runs/a_d1000.txt runs/a_d1000b.txt runs/a_d2400.txt runs/a_d4800.txt
python3 cover.py -p .77 .92 1600.005 6400 \
  runs/b_chk_n1.txt+runs/b_n1t.txt runs/b_chk_n2.txt+runs/b_chk_n2x.txt+runs/b_chk_n2t.txt runs/b_chk_n2b.txt \
  runs/b_chk_d20.txt+runs/b_chk_d20x.txt runs/b_chk_d20b.txt+runs/b_chk_d20bx.txt \
  runs/b_chk_d80.txt+runs/b_chk_d80x.txt runs/b_chk_d250.txt+runs/b_chk_d250x.txt \
  runs/b_chk_d1000.txt runs/b_chk_d1000b.txt+runs/b_chk_d1000bx.txt \
  runs/b_chk_d2400.txt runs/b_chk_d4800.txt+runs/b_chk_d4800x.txt
python3 cover.py .77 - 6400 1e11 runs/a_o1.txt runs/a_o2.txt runs/a_o3.txt runs/a_o4.txt runs/a_o5p.txt runs/a_o7lo.txt
python3 cover.py -p .77 - 6400 1e11 runs/b_chk_o1.txt+runs/b_chk_o1x.txt \
  runs/b_chk_o2.txt runs/b_chk_o3.txt runs/b_chk_o4.txt runs/b_o5p.txt runs/b_chk_o7lo.txt
for cc in a b; do
  python3 cover.py .15 - 6400 1.07e15 "runs/${cc}_qe1.txt" "runs/${cc}_qe2.txt" "runs/${cc}_qe3.txt"
done
if python3 cover.py -p .77 .92 1620 1680 runs/b_chk_d80.txt; then
  echo 'Missing patch accepted' >&2
  exit 1
fi
echo 'ALL OK, including the missing-patch control'
