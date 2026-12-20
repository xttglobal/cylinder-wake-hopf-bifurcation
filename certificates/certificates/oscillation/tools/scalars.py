"""Rational checks for the jet comparisons of Computation 6.2 of the paper.

Read the same 397 dyadic words as JetData. Norms use integer square roots.
No identification of a computed column with a continuum field is tested.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError('Enable assertions')
root = Path(__file__).resolve().parents[3]
data = (root / 'certificates/oscillation/data/jet.hex').read_bytes()
assert len(data) == 397 * 21
words = []
for pos in range(0, len(data), 21):
    a = data[pos:pos + 21]
    assert a[0] in b'01' and a[20] in b' \n'
    assert all(c in b'0123456789abcdef' for c in a[1:20])
    words.append((-1 if a[0] == 49 else 1) * Q(int(a[4:20], 16), 2**int(a[1:4], 16)))


def above(x, y, precision=20):
    # The next rational grid point above the Euclidean norm.
    n = 10**precision
    return Q(1 + isqrt(int(n*n*(x*x + y*y))), n)


def table(offset, length):
    return {(k, i): words[offset + length*k + i] for k in (0, 1) for i in range(length)}


rr, dr, vv, dv = (table(*args) for args in [(9, 13), (35, 13), (61, 6), (73, 6)])
degree = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0),
          (2, 1), (1, 2), (0, 3), (4, 0), (3, 1), (2, 2)]
up = Q('1.0000001')
safety = Q('1.00000001')
lc = Q(6604810328515543, 2**48)
t0 = Q(5764607523034235, 2**62)
h0 = Q(5764607523034235, 2**57)
wide, tight = Q('1.437e-8'), Q('4.2e-9')
w = [a*up for a in words[:9]]
s0 = (Q('23.46396844') - lc) / h0
delta = Q('.00005256') / h0
S, D = Q('.028'), Q('.00402')
slope = [Q(0), Q(0)]
variation = discard = fees = Q(0)
poly = [defaultdict(Q), defaultdict(Q)]
for k in (0, 1):
    grouped = defaultdict(lambda: [Q(0), Q(0)])
    for i, (a, b) in enumerate(degree):
        for j, (c, d) in enumerate(degree[:6]):
            n, m = a+c, b+d
            p = 85 + 2*(78*k + 6*i + j)
            x, y = words[p:p+2]
            grouped[n, m][0] += x
            grouped[n, m][1] += y
            err = (rr[k, i]*dv[1-k, j] + dr[k, i]*(vv[1-k, j]+dv[1-k, j])
                   + Q('1e-8')*rr[k, i]*vv[1-k, j])
            coeff = 0 if (i, j) in ((0, 2), (2, 0)) else above(x, y)
            poly[k][n, m] += coeff + up*err + Q('1e-135')
            if k == 0:
                fees += safety*err + Q('1e-140')
                discard += coeff*S**n
                if m == 1:
                    slope[0] += x*s0**n
                    slope[1] += y*s0**n
                    variation += above(x, y)*n*delta*S**max(0, n-1)
                else:
                    variation += above(x, y)*S**n*m*D**max(0, m-1)
    x, y = grouped.pop((0, 1))
    if k == 0:
        assert x*x + y*y > Q('.0000167')**2
        assert (fees + sum(above(*z) for z in grouped.values()))*safety**2 < Q('3.7e-7')
    else:
        assert x > Q('.0000167')
    v = [(vv[k, j] + dv[k, j])*safety for j in range(6)]
    low = (vv[k, 0] - dv[k, 0])/safety - v[1] - v[3]
    assert low > Q('.98')*safety and v[2]+v[4]+v[5] < Q('.99')*low
print('hA hB hOther hLow hDegree pass')


def residuals(s, t, g):
    def price(k, x, y, length):
        return up*sum((x[k, i]+y[k, i])*s**a*t**b
                      for i, (a, b) in enumerate(degree[:length]))
    u, z = [price(k, vv, dv, 6) for k in (0, 1)]
    a, b = [price(k, rr, dr, 13) for k in (0, 1)]
    nl = Q('.000025')*(s*h0/Q('.04'))**2
    r = s*h0/lc
    tail = r**3/(1-r)
    outer = lc*Q('.000002')
    return (a + lc*g*w[0] + outer*w[6] + nl*w[4] + tail*u,
            b + (lc*g*w[1] + outer*w[7] + nl*z)/Q('.186') + tail*z,
            lc*g*w[2] + outer*w[8] + nl*w[3] + tail*u*z)


def ratio(s, t, k, corrected=False):
    a, b, f = residuals(s, t, tight if k else wide)
    p = sum(z*s**n*t**m for (n, m), z in poly[k].items())
    return (p+f+a*(Q('.00007455') if corrected else b/Q('.088')))/Q('.0000167')


coarse = ratio(Q('.106'), Q('.068'), 0)
assert 0 < coarse <= 1 and ratio(Q('.031'), coarse, 0) < D
assert ratio(S, D, 1, True) < Q('.000597')
disc = ratio(Q('.2761'), Q('.110'), 1)
assert 0 < disc <= 1
loss = ratio(Q('.026'), 1, 1)/(1-Q('.000597'))
a, b = [x/Q('.088') for x in residuals(Q('.026'), Q('.000597'), tight)[:2]]
motion = ((Q('.034') + Q('1.27')*a/Q('.186') + Q('12.7')*b + 92*a*b)*Q('6.84e-6')
          + (Q('1.1e-12') + Q('9e-6')*a/Q('.186') + Q('3.2e-6')*b + a*b/Q('.186'))*Q('.000466'))
total = ((1+Q('.03901')/lc)*t0*ratio(Q('.2761'), disc, 1)/Q('.01')
         + Q('23.49')*t0*motion/(Q('.0000167')*(1-loss)))
assert loss < Q('.01139') and total < Q('.001509')
print('hc hf hcDisc hcTotal pass')

# Subtract the same non-leading coefficients used in ratio, leaving
# only the error terms. The slope uses both leading entries.
error = ratio(S, 1, 0)*Q('.0000167') - discard
radius = (above(slope[0]/t0-Q('.01336003'), slope[1]/t0-Q('.00066265'), 25)
          + (variation + error/(1-D))/t0)
assert radius < Q('.000078')
for k, nums in enumerate([(28708, 20973, 12957), (29170, 21571, 14806)]):
    v = [up*(vv[k, j] + dv[k, j]) for j in range(6)]
    e = [Q(n, 10**9) for n in nums]
    tr = D*(v[2]+S*v[4]+D*v[5])
    move = delta*(v[1]+2*S*v[3])+tr+e[0]+e[1]*abs(s0)+e[2]*s0**2
    assert tr < Q('.000014') and move < Q(['.00005562', '.00004018'][k])
    if k == 0:
        assert Q('.00003467') + abs(s0)*(v[1]+e[1]) + s0**2*(v[3]+e[2]) < Q('.000282')
print('hRadius hShift hComp pass')

# Supply explicit scalar witnesses. Their bounds on the actual operators
# belong to bandData, variation and other analytic assumptions.
with np.load(root / 'certificates/oscillation/runs/jetC_data.npz', allow_pickle=False) as jet:
    kap = Q(float(jet['kap']))
    for name, values in [('rr', rr), ('dr', dr), ('vv', vv), ('dv', dv)]:
        assert all(Q(float(jet[name][key])) == val for key, val in values.items())
    assert all(Q(float(x)) == v for x, v in zip(jet['weights'], words[:9], strict=True))
    for k, name in enumerate(['P', 'B']):
        for i, val in enumerate(jet[name].flat):
            p = 85 + 2*(78*k+i)
            assert words[p:p+2] == [Q(float(val.real)), Q(float(val.imag))]
ck = Q(isqrt(int(kap*10**60)), 10**30)
assert Q('.186')*safety < ck and ck**2 <= kap < Q('.035')
for i, lim in zip([0, 1, 2, 6, 7, 8], ['12.7', '1.27', '.034', '3.2e-6', '9e-6', '1.1e-12']):
    assert w[i]*safety < Q(lim)
u, z = [sum((vv[k, j]+dv[k, j])*up for j in range(6)) for k in (0, 1)]
for nl, bounds in [(Q('.000010'), (121, 189, 37)), (Q('.000025'), (149, 270, 79))]:
    ec, eo, err = lc*Q('1e-7'), lc*Q('2e-6'), Q('5.1e-9')
    pert = [(ec*w[0]+eo*w[6]+nl*w[4]+err*u)*up,
            ((ec*w[1]+eo*w[7]+nl*z)/ck+err*z)*up]
    scalar = (ec*w[2]+eo*w[8]+nl*w[3]+err*u*z)*up
    assert scalar*safety < Q(bounds[2], 10**8)
    for k in (0, 1):
        v = [(vv[k, j]+dv[k, j])*safety for j in range(6)]
        low = (vv[k, 0]-dv[k, 0])/safety-v[1]-v[3]
        res = [(rr[k, i]+dr[k, i])*safety for i in range(13)]
        ref = sum(x for x, (_, m) in zip(res, degree) if not m)
        assert (ref+pert[k]+t0*w[4+k]/ck)/low*safety**2 < Q(['.0128', '.0054'][k])
        assert (sum(res)+pert[k])*safety**2 < Q(bounds[k], 10**6)
print('hKap hShiftMass hWeights hCol hTotal hScalar pass')

# Reconstruct the degree-17 Gram matrix by exact integration. Check a
# particular choice of intermediate scalars in the rounding inequalities.
g, weights = np.polynomial.legendre.leggauss(18)
nodes = list(map(Q, map(float, (g+1)/2)))
weights = list(map(Q, map(float, weights/2)))
assert len(set(nodes)) == 18 and min(weights) > 0
basis = []
for i, x in enumerate(nodes):
    p = [Q(1)]
    denom = Q(1)
    for j, y in enumerate(nodes):
        if i != j:
            p = [a-y*b for a, b in zip([0]+p, p+[0])]
            denom *= x-y
    basis.append([a/denom for a in p])
moments = [[sum(a/(n+k+1) for k, a in enumerate(p)) for n in range(18)] for p in basis]
gram = sum((sum(a*b for a, b in zip(p, m)) - (weights[i] if i == j else 0))**2
           for i, p in enumerate(basis) for j, m in enumerate(moments))

# Floats propose the witnesses. All eight tests use their exact dyadics.
f, r = float(gram), float(gram)**.5
e = r*(1+1e-12)
a = 2*float(max(weights))+e
b, c = e*a, float(min(weights))**2
d = b/c
q = Q(d*(1+1e-12))
assert q == Q(1219134578510647, 618970019642690137449562112)
assert ('quadrature error '+str(float(q))) in (root/'certificates/oscillation/runs/jetC.log').read_text().splitlines()
f, r, e, a, b, c, d = map(Q, [f, r, e, a, b, c, d])
lo, hi = Q('1.00000000000001'), Q('1.00000000000099')
assert gram <= lo*f and r > 0 and f <= (lo*r)**2 and hi*r <= lo*e
assert 2*max(weights)+e <= lo*a and e*a <= lo*b and 0 < c <= lo*min(weights)**2
assert b/c <= lo*d and hi*d <= lo*q
print('hQuad hGram pass for the 18 generated nodes and weights')
