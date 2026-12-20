"""Exact checks on all binary64 rules used in verified oscillation tests."""
from functools import lru_cache
from gmpy2 import mpq as Q, isqrt
import numpy as np

if not __debug__:
    raise RuntimeError("enable assertions")

@lru_cache(None)
def rule(n):
    g,w = np.polynomial.legendre.leggauss(n)
    z,w = (1+g)/2,w/2
    x = list(map(Q,map(float,z)))
    a = list(map(Q,map(float,w)))
    assert len(set(x)) == n and min(x) > 0 and max(x) < 1
    assert min(a) > 0 and abs(sum(a)-1) < Q(1,10**13)
    p = [[Q(1)]*n,[2*y-1 for y in x]]
    for k in range(2,n):
        p.append([((2*k-1)*y*u-(k-1)*v)/k for y,u,v in zip(p[1],p[-1],p[-2],strict=True)])
    e2 = sum((2*i+1)*(2*j+1)*(sum(u*v*r for u,v,r in zip(urow,vrow,a,strict=True))
                              -Q(int(i==j),2*i+1))**2
             for i,urow in enumerate(p) for j,vrow in enumerate(p))
    d = Q(1+isqrt(int(e2*10**40)),10**20)
    assert d**2 >= e2 and d < 1
    r = (2*d+d*d)/(1-2*d-d*d)
    assert 0 < r < Q(1,10**12)
    if n==18: assert r < Q(4,10**13)
    print('rule',n,'degrees 0 to',n-1,'univariate Gram error <',float(d),
          'tensor relative error < 1e-12',flush=True)
    return z,w,p

if __name__=='__main__':
    for n in [8,15,17,18,20,25]:
        rule(n)
