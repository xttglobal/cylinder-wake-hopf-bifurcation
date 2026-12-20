"""Rational comparison for the phase of the pairing in Section 6."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import json

import numpy as np

from localize import lc, H0, T0, main, modulus, orders, stresses, restrict
import portable
import refine

S, t = Q('.028'), Q('.00402')
G = Q('1.437e-8')
lam = Q('23.46396844')
s0 = (lam-lc)/H0
D0 = (Q('.01336003'), Q('.00066265'))


def norm(x, y):
    from math import isqrt
    return Q(1+isqrt(int((x*x+y*y)*10**50)), 10**25)


def check(d, rec):
    # The crossing bracket and small t follow from refine.eleventh.
    l, r = Q('23.463916'), Q('23.464021')
    ds = max(lam-l, r-lam)/H0
    assert l < lam < r and abs(s0)+ds < S
    def bound(z):
        return restrict(d, S, z, G, gap=refine.gap)
    assert bound(Q('.068'))[0] < Q('.005')
    assert bound(Q('.005'))[0] < t
    _, a, b = bound(t)
    E = bound(Q(1))[0]*main
    slope = [Q(0), Q(0)]
    varying = Q(0)
    for i, (u, v) in enumerate(stresses):
        for j, (w, y) in enumerate(orders):
            n, k = u+w, v+y
            z = d['P'][i, j]
            m = modulus(z)
            if (i, j) not in ((0, 2), (2, 0)):
                E -= m*S**n
            if k == 1:
                slope[0] += Q(float(z.real))*s0**n
                slope[1] += Q(float(z.imag))*s0**n
                if n:
                    varying += m*n*ds*S**(n-1)
            elif k > 1:
                varying += m*S**n*k*t**(k-1)
    assert E > 0
    def distance(d0):
        return norm(*(x/T0-y for x,y in zip(slope,d0)))+(varying+E/(1-t))/T0
    radius = Q('.000078')
    assert distance(D0) < radius < distance((D0[0], -D0[1]))
    assert radius**2 < Q('.00584')**2*sum(x*x for x in D0)
    # Fixed compressed trials at lam. No renormalization of the two null vectors.
    errors = []
    for j, rho in enumerate((a, b)):
        def v(k):
            return Q('1.0000001')*(Q(float(d['vv'][j, k]))+Q(float(d['dv'][j, k])))
        comp = sum(Q(x, 10**9)*abs(s0)**k for k, x in enumerate(rec['nano'][j]))
        moving = ds*(v(1)+2*S*v(3)) + t*(v(2)+S*v(4)+t*v(5))
        assert moving+comp < Q(('.00005562','.00004018')[j])
        assert t*(v(2)+S*v(4)+t*v(5)) < Q('.000014')
        errors.append(rho/refine.gap+moving+comp)
    assert errors[0] < Q('.000595') and errors[1] < Q('.00106')
    assert errors[0] > Q('.00058') and errors[1] > Q('.00105')
    print('Pairing radius, conjugate control, primal and dual radii',
          *map(float,(distance(D0), distance((D0[0],-D0[1])), *errors)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    portable.read()
    with open(portable.RECORD) as f, np.load(portable.JET) as d:
        check(d, json.load(f))
