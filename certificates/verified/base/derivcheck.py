"""Independent rational spline reconstruction against the producer's integer pairs."""
from bisect import bisect_right
from functools import lru_cache
from hashlib import sha256
from math import perm
from pathlib import Path
import subprocess
import sys
from tempfile import NamedTemporaryFile

from gmpy2 import mpq as Q
import numpy as np

if not __debug__:
    raise RuntimeError("enable assertions")

# (strip, span, field, dx, dt, k, i, j) -> centre, old radius, floor(10^9 error)
reports = {
    (72, 9, 0, 3, 0, 0, 3, 6): (5716273306000991, 1, 1093329675),
    (72, 1, 0, 3, 0, 1, 3, 1): (41429994774683463182, 1, 1105680846),
    (112, 0, 0, 3, 0, 0, 6, 7): (207791255884, 4, 4097932963),
    (112, 0, 0, 3, 0, 1, 3, 2): (2860922261761108903, 1, 1008254123),
    (167, 0, 0, 3, 0, 0, 4, 2): (17702074622602118764, 2, 2320044416),
    (167, 1, 0, 3, 0, 1, 4, 1): (214827417716627036, 2, 2024733108),
}
path = Path('../../certificates/oscillation/runs/base_spline.npz')
assert sha256(path.read_bytes()).hexdigest() == '262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'
z = np.load(path, allow_pickle=False)
C = z['C']
assert C.shape == (6, 47313) and np.finfo(C.dtype).nmant == 63
D = 1 << 104
twoH = Q(2500000001, 50000000000)


def dyadic(x):
    return Q(*map(int, x.as_integer_ratio()))


def atan_bounds(n):
    lo = sum(Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(40))
    return lo, lo + Q(1, 81*n**81)


a0, a1 = atan_bounds(5)
b0, b1 = atan_bounds(239)
pi = (16*a0-4*b1, 16*a1-4*b0)
assert 3 < pi[0] < pi[1] < 4 and pi[1]-pi[0] < Q(1, 1 << 180)
bx = tuple(map(dyadic, z['bx']))
radial = 12*(bx[0],) + bx + 12*(bx[-1],)
nodes = {level: tuple(map(dyadic, z['m%d' % level])) for level in set(z['lev'])}
angles = [nodes[level] for level in z['lev']]
extended = [tuple(-x for x in t[12:0:-1])+t+tuple(22-x for x in t[-2:-14:-1])
            for t in angles]
offset = {}
pos = 0
for row, t in enumerate(angles):
    for f in (0, 1):
        if row >= 2 or f:
            offset[row, f] = pos
            pos += len(t)-1
assert pos == 47308


@lru_cache(None)
def powers(u):
    # Each basis function is formed directly from its two lower-degree
    # parents. No quantised coefficients or tables enter this recursion.
    assert len(u) == 26 and u[12] <= -1 and u[13] >= 1
    prev = {12: [Q(1)]}
    for d in range(1, 13):
        curr = {}
        for p in range(12-d, 13):
            c = [Q(0)]*(d+1)
            if p in prev:
                for m, coeff in enumerate(prev[p]):
                    v = coeff/(u[p+d]-u[p])
                    c[m] -= u[p]*v
                    c[m+1] += v
            if p+1 in prev:
                for m, coeff in enumerate(prev[p+1]):
                    v = coeff/(u[p+d+1]-u[p+1])
                    c[m] += u[p+d+1]*v
                    c[m+1] -= v
            curr[p] = c
        prev = curr
    matrix = tuple(zip(*(prev[p] for p in range(13))))
    assert list(map(sum, matrix)) == [1]+[0]*12
    return matrix


def basis(knots, left, right):
    return powers(tuple((2*t-left-right)/(right-left) for t in knots))


@lru_cache(40000)
def source(k, col):
    return dyadic(C[k, col])


def coeff(row, f, k, col):
    if (row, f) not in offset:
        return Q(0)
    n = len(angles[row])-1
    sign = 1
    if col < 6:
        idx = col
    elif col < 12:
        idx = 11-col
        sign = 1 if f else -1
    elif col < n+6:
        idx = col-6
    else:
        idx = 2*n+5-col
        sign = 1 if f else -1
    assert 0 <= idx < n
    return sign*source(k, offset[row, f]+idx)


@lru_cache(1)
def span(e, l):
    left, right = mesh[e][l:l+2]
    rows = []
    for row in range(e, e+13):
        h = bisect_right(angles[row], left)-1
        assert angles[row][h] <= left < right <= angles[row][h+1]
        rows.append((h, basis(extended[row][h:h+26], left, right)))
    return basis(radial[e:e+26], bx[e], bx[e+1]), rows


@lru_cache(128)
def exact(e, l, f, k, i, j):
    B, rows = span(e, l)
    return twoH**k*sum(B[i][m]*sum(t*coeff(e+m, f, k, h+p)
                                    for p, t in enumerate(T[j]))
                       for m, (h, T) in enumerate(rows))


def up(a, b):
    return a*b//D + int(a*b != 0)


def recurrence(v, ix, it, a, b, i, j):
    x, r = v, 4
    old = None
    factors = [(i-d, ix) for d in range(a)] + [(j-d, it) for d in range(b)]
    for step, (n, A) in enumerate(factors, 1):
        S = (1 << 20) if step == 3 else 1
        carry = up(r, A+1) + up(abs(x), 1)
        x = n*(1 if x >= 0 else -1)*(abs(x)*A//(D*S))
        r = n*(1+(carry+S-1)//S)
        if step == 3:
            old = n*(1+(carry+1)//S)
    return x, r, old


def check(key, values):
    e, l, f, a, b, k, i, j = key
    x, r, v, ix, it, y, ry, t, rt = values
    w = exact(e, l, f, k, i, j)
    sx = 2/(bx[e+1]-bx[e])
    st = 22/(mesh[e][l+1]-mesh[e][l])
    assert abs(D*w-v) <= 4 and abs(D*sx-ix) <= 1
    assert all(abs(D*st/u-it) <= 1 for u in pi)
    size = (1 << 84) if a+b == 3 else D
    c = size*w*perm(i, a)*perm(j, b)*sx**a*st**b
    lo, hi = sorted(c/u**b for u in pi)
    assert x-r <= lo and hi <= x+r, ('coefficient outside charge', key, x, r)
    xx, rr, old = recurrence(v, ix, it, a, b, i, j)
    assert (x, r) == (xx, rr), key
    # Value at u=w/2 and H times the parameter derivative, on a single term.
    for m, centre, radius in [(1, y, ry), (k, t, rt)]:
        assert centre-radius <= lo*m/(1 << k) <= hi*m/(1 << k) <= centre+radius, key
    if key in reports:
        floor = int(((lo-x)*10**9)//1)
        assert lo == hi and lo > x+old and abs(x) > 1024
        assert (x, old, floor) == reports[key]
        print(f'strip {e} span {l} k {k} i {i} j {j} centre {x} '
              f'error floor {floor//10**9}.{floor%10**9:09d} old {old} new {r}')


mesh = [sorted(set().union(*angles[e:e+13])) for e in range(174)]
# First, interior and last spans of every strip, disjoint from all report cells.
selected = set()
exceptions = {key[:2] for key in reports}
queries = set(reports)
orders = [(f, a, b) for f in range(2) for a in range(4) for b in range(4-a)
          if not f or a+b <= 1]
for e in range(174):
    spans = [l for l in range(len(mesh[e])-1) if (e, l) not in exceptions]
    for l in (spans[0], spans[1+(193*e+17) % (len(spans)-2)], spans[-1]):
        selected.add((e, l))
        n = len(selected)
        i, j = (7*n+2) % 13, (5*(n//13)+n) % 13
        for f, a, b in orders:
            for k in range(6):
                queries.add((e, l, f, a, b, k, max(a, i), max(b, j)))
assert len(selected) == 522 and len(queries) == 522*13*6+6
with NamedTemporaryFile(mode='w', dir='.') as request:
    for key in sorted(queries):
        print(*key, file=request)
    request.flush()
    with subprocess.Popen([sys.executable, '-I', '-B', 'input.py', '0', '174'],
                          stdout=subprocess.PIPE) as producer:
        data = subprocess.run(['./derivcheck.bin', request.name],
                              stdin=producer.stdout, stdout=subprocess.PIPE, check=True)
        producer.stdout.close()
        assert producer.wait() == 0

samples = {}
for line in data.stdout.splitlines():
    row = tuple(map(int, line.split()))
    assert len(row) == 17 and row[:8] not in samples
    samples[row[:8]] = row[8:]
assert samples.keys() == queries
for key in reports:
    check(key, samples[key])
for key in sorted(queries-reports.keys()):
    check(key, samples[key])
print('Additional cells', len(selected), 'strips 0..110,111..166,167..173',
      *(sum(a <= e < b for e, l in selected) for a, b in [(0,111), (111,167), (167,174)]))
print('Stream orders 00 01 02 03 10 11 12 20 21 30, Bernoulli 00 01 10, k=0..5')
print('Enclosed', len(samples), 'coefficients and', 2*len(samples), 'parameter restrictions')
print('PASS exact derivative enclosures')
