#!/usr/bin/env python3
"""Exact coverage check of far3/near3 sweep outputs (farnum section 5).

usage: cover.py [-p] GOAL GOAL2|- R0 R1 file[+file ...] ...

-p: a FAILED line (a chk cell that did not meet the goal) is listed but not counted as bad. It asserts
nothing and contributes no cell, so the exact cover check below decides: the pool covers only if other
C lines (a patch run with `one`) cover that cell. Without -p any FAILED line makes the verdict NOT-OK.

Each argument is checked on its own and the covered |x| intervals are united across arguments;
files joined by + are pooled first (a completion run with the strip it completes).

A C line 'C r0 r1 th a b E E2 n tau | rows' is a certified target cell: E <= GOAL (and E2 <= GOAL2)
for every |x| in [r0, r1], kappa in [K0, K1] and, in chart 0 (th = 0), every angle theta >= 0 with
q = theta sqrt(kappa |x|) in [a, b]; in chart 1 (th = 1), every theta in [a, b] (far3.cpp, angles()).

A radial interval [x, y] is covered when chart-0 cells cover [x, y] x [0, Q] and chart-1 cells
cover [x, y] x [t, pi] in the plane of (r, coordinate), with t^2 K1 y <= Q^2: a point at radius
r <= y, angle theta, kappa <= K1 with theta sqrt(kappa r) > Q has theta > Q / sqrt(K1 y) >= t.
All comparisons are exact (fractions of the printed doubles; %.17g round-trips). K1 is taken as the
larger of the double the engine uses and the decimal 11.745. The upper half plane only, as in the engine.

The cover of a rectangle by cells is checked as a guillotine partition: the cells are cut along one
axis at every line no cell crosses; each group must abut the next with no gap (overlap is allowed and
only stops a cut), the first must start at or below the rectangle's start and the last end at or
above its end; a group of one cell must contain its rectangle. Cells that do not fit (an unfinished
strip, a wall-budget stop) make their radial piece fail; such pieces are reported and not counted.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys
from fractions import Fraction as F

K1 = max(F(11.745), F('11.745'))
PI_HI = F('3.14159265358979323846264338327950289')  # > pi


def groups(cells, ax):
    """split cells (tuples r0, r1, a, b) along axis ax (0: r, 1: coordinate) at every free line."""
    lo, hi = (0, 1) if ax == 0 else (2, 3)
    cs = sorted(cells, key=lambda c: c[lo])
    out, cur, m = [], [], None
    for c in cs:
        if cur and c[lo] >= m:
            out.append((cur, m)); cur, m = [], None
        cur.append(c); m = c[hi] if m is None else max(m, c[hi])
    out.append((cur, m))
    return [(g, min(c[lo] for c in g), m) for g, m in out]


def covers(cells, r0, r1, a, b, ax=1, tried=False):
    """True if the cells cover [r0, r1] x [a, b] (cells may stick out)."""
    if not cells:
        return False
    if len(cells) == 1:
        c = cells[0]
        return c[0] <= r0 and c[1] >= r1 and c[2] <= a and c[3] >= b
    gs = groups(cells, ax)
    if len(gs) == 1:
        if tried:
            return False  # not a guillotine partition: overlapping or stray cells
        return covers(cells, r0, r1, a, b, 1 - ax, True)
    s, e = (r0, r1) if ax == 0 else (a, b)
    if gs[0][1] > s or gs[-1][2] < e:
        return False
    for (g, glo, ghi), nxt in zip(gs, gs[1:] + [None]):
        if nxt is not None and nxt[1] > ghi:
            return False  # gap
        lo_, hi_ = max(glo, s), min(ghi, e)
        if lo_ >= hi_:
            continue
        ok = covers(g, lo_, hi_, a, b, 1, False) if ax == 0 else covers(g, r0, r1, lo_, hi_, 0, False)
        if not ok:
            return False
    return True


def pieces(cells, top):
    """radial pieces of one chart: (x, y, ok, lo, hi) with the chart's coordinate range [lo, hi]."""
    out = []
    if not cells:
        return out
    for g, x, y in groups(cells, 0):
        lo, hi = min(c[2] for c in g), max(c[3] for c in g)
        ok = covers(g, x, y, lo, hi, 1) and (top is None or hi >= top)
        out.append((x, y, ok, lo, hi, len(g)))
    return out


def covered(fns, goal, goal2, allow_failed=False):
    """covered |x| intervals of one pooled group of files; also the count of bad lines and of cells."""
    ch = {0: [], 1: []}
    bad = 0
    for fn in fns:
        for ln in open(fn):
            w = ln.split()
            if not w:
                continue
            if w[0] == 'FAILED':
                print('FAILED line in', fn, ':', ln.strip(), '(no claim; coverage decides)' if allow_failed else '')
                bad += 0 if allow_failed else 1
            if w[0] != 'C':
                continue
            r0, r1, a, b = (F(float(w[i])) for i in (1, 2, 4, 5))
            E, E2 = F(w[6]), F(w[7])
            if E > goal or (goal2 is not None and E2 > goal2):
                print('cell over goal:', ln.strip()); bad += 1
            ch[int(w[3])].append((r0, r1, a, b))
    p0 = pieces(ch[0], None)
    p1 = pieces(ch[1], PI_HI)
    ivs = []
    for x0, y0, ok0, lo0, Q, n0 in p0:
        if not ok0 or lo0 > 0:
            print(f'{"+".join(fns)}: chart 0 piece [{float(x0):.17g}, {float(y0):.17g}] incomplete ({n0} cells)'); continue
        for x1, y1, ok1, t, hi1, n1 in p1:
            x, y = max(x0, x1), min(y0, y1)
            if x >= y:
                continue
            if not ok1:
                print(f'{"+".join(fns)}: chart 1 piece [{float(x1):.17g}, {float(y1):.17g}] incomplete ({n1} cells)'); continue
            if t * t * K1 * y > Q * Q:
                print(f'{"+".join(fns)}: chart overlap fails on [{float(x):.17g}, {float(y):.17g}]'); continue
            ivs.append((x, y))
    return ivs, bad, len(ch[0]) + len(ch[1])


def merge(ivs):
    merged = []
    for x, y in sorted(ivs):
        if merged and x <= merged[-1][1]:
            merged[-1][1] = max(merged[-1][1], y)
        else:
            merged.append([x, y])
    return merged


def main(av):
    allow_failed = av[0] == '-p'
    if allow_failed:
        av = av[1:]
    goal, goal2 = F(av[0]), (None if av[1] == '-' else F(av[1]))
    R0, R1 = F(float(av[2])), F(float(av[3]))  # the engine reads its radii with atof
    ivs, bad, cells = [], 0, 0
    for arg in av[4:]:
        i, b, n = covered(arg.split('+'), goal, goal2, allow_failed)
        m = merge(i)
        print(f'{arg}: covers', ' '.join(f'[{float(x):.17g}, {float(y):.17g}]' for x, y in m))
        ivs += i; bad += b; cells += n
    merged = merge(ivs)
    print('covered |x| intervals:', ' '.join(f'[{float(x):.17g}, {float(y):.17g}]' for x, y in merged))
    full = any(x <= R0 and y >= R1 for x, y in merged)
    print(f'{"COVER OK" if full and not bad else "COVER NOT-OK"} [{av[2]}, {av[3]}] cells {cells} goal {av[0]} {av[1]}')
    return 0 if full and not bad else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
