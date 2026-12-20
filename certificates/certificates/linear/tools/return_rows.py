"""Reduce the two far3 annular covers to upper bounds on the rows of q_a.

Run with python3 -B. Standard output is the C++ header for source.cpp.
Use --check to compare with data/return_rows.h and omit a patch as a control.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import io
from contextlib import redirect_stdout
from fractions import Fraction as F
from pathlib import Path
import math
import os
import sys

ROOT = Path(__file__).resolve().parents[2] / 'exterior/far3'
sys.path.insert(0, str(ROOT))
from row_bounds import args, intersect
from cover import covered, merge

RADII = [1800, 1850, 2000, 2200, 2400, 2600, 3000, 3500, 4000,
         4500, 5200, 5800, 6400]
ANGLES = [0, .25, .5, .75, 1, 1.25, 1.5, 1.75, 2, 2.5, 3, 4, 5, 6,
          8, 10, 15, 20, 30, 40, 60, 100, 200, 400, 1000]
LIMIT = F('.92')


def profile():
    assert __debug__
    os.chdir(ROOT)
    sq = [F(x)**2 for x in ANGLES]
    rows = [[[0]*5 for _ in ANGLES[:-1]] for _ in RADII[:-1]]
    for groups in args()[:2]:
        intervals = []
        count = 0
        for group in groups:
            if not any('_d'+str(d) in group for d in (250, 1000, 2400, 4800)):
                continue
            names = group.split('+')
            with redirect_stdout(sys.stderr):
                iv, bad, n = covered(names, F('.77'), LIMIT, True)
            assert bad == 0 and n > 0
            intervals.extend(iv)
            for name in names:
                with open(name) as stream:
                    for line in stream:
                        w = line.split()
                        if w[:1] != ['C']:
                            continue
                        count += 1
                        assert len(w) == 21 and w[10] == '|'
                        l, h, a, b = [F(float(w[j])) for j in (1, 2, 4, 5)]
                        assert 1680 <= l < h <= 6400 and 0 <= a < b
                        assert w[3] in ('0', '1')
                        low, high = a*a, b*b
                        if w[3] == '1':
                            low *= l*F('11.72')
                            high *= h*F('11.745')
                        assert high <= sq[-1]
                        full = F(w[7])+F(6, 10**6)
                        v = [F(x)+F(6, 10**5) for x in w[16:21]]
                        assert max(v) < full+F(12, 10**5)
                        up = [math.ceil(1000*min(x, full, LIMIT)) for x in v]
                        for i in intersect(RADII, l, h):
                            for j in intersect(sq, low, high):
                                rows[i][j] = list(map(max, rows[i][j], up))
        assert any(l <= 1800 and h >= 6400 for l, h in merge(intervals))
        print('// covered', count, 'cells')
    for i, band in enumerate(rows):
        for j, values in enumerate(band):
            if not min(values):
                assert sq[j] > F('3.142')**2*F('11.745')*RADII[i+1]
                band[j] = [920]*5
    return rows


def header():
    rows = profile()
    print('constexpr double radii[] =', str(RADII).replace('[', '{').replace(']', '};'))
    print('constexpr double angles[] =', str(ANGLES).replace('[', '{').replace(']', '};'))
    print('constexpr int prices[][%d][5] = {' % (len(ANGLES)-1))
    for r, band in zip(RADII, rows):
        print('  { //', r)
        for a, v in zip(ANGLES, band):
            print('    {'+', '.join(map(str, v))+'}, //', a)
        print('  },')
    print('};')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        header()
    else:
        assert sys.argv[1:] == ['--check'] and __debug__
        expected = Path('data/return_rows.h').read_text()
        data = io.StringIO()
        with redirect_stdout(data):
            header()
        assert data.getvalue() == expected
        intervals = []
        for group in args()[1]:
            names = [s for s in group.split('+') if not s.endswith('_d1000bx.txt')]
            with redirect_stdout(io.StringIO()):
                iv, bad, n = covered(names, F('.77'), LIMIT, True)
            assert not bad and n
            intervals.extend(iv)
        assert not any(l <= 1800 and h >= 6400 for l, h in merge(intervals))
        print('BOTH COVERS AND HEADER PASS, OMITTED PATCH REJECTED')
