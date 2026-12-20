"""Conditional transversality up to both endpoints of I double prime."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import bridge, frozen, localize, splitsteady as ss


def inner_hull(path):
    import resid
    frozen.check(path)
    s=resid.Stored(path)
    assert s.p==12 and s.nth==11 and len(s.u)==6
    for i in range(s.nx):
        if frozen.dy(s.tx[i])>=8:
            continue
        ms=list(map(frozen.dy,s.ms[s.lev[i]]))
        assert min(b-a for a,b in zip(ms,ms[1:]))*3/11>Q('.0005')
        assert sum(13**k*frozen.dy(max(abs(v[i][0]))) for k,v in enumerate(s.u))<2


def slope(n,mag,a,b):
    h,rho=Q('.0249'),950
    assert Q('23.465')-h==Q('23.4401') and Q('23.465')+h==Q('23.4899')
    assert h*(1+(rho+Q(1,rho))/2)<12
    e=Q(2*mag,rho**(n+1))
    rem=e/(1-Q(1,rho))
    drem=e*(n+1)**2/h/(1-Q(4,rho))
    assert 2*n<=36
    return n*n*(a+rem)/h+b*(2*n+6)+drem


def real_bounds(D,X,M,H):
    m,ma=map(Q,('1e-8','2.35e-9'))
    r,L=Q('1.01'),11
    U=r*M
    A=(ma+M*M/ss.ka)/(1-ss.q*(1+2*M/ss.ka))
    a=D*X/2+ss.D1*(M+m)+ss.D0*A+Q('.18')*Q('4.26e-9')+ss.L4*H**2
    b=D*X*(44+2/Q('23.44'))
    extra=Q('.18')*Q('5.17e-9')+ss.q*(Q('1.028e-7')+M*L)
    return (r*a,r*b),(r*ss.q*(m+U+U**2/ss.ka),r*ss.q*U*L),extra


def frozen_change(ni=13,no=10,rule=slope,*,original=False):
    D,X,M,H=map(Q,('34','9.1e-9','8.7e-7','1.02e-8'))
    if original:
        D,X,H=map(Q,('24.25','1.33e-8','1.437e-8'))
    inner,outer,extra=real_bounds(D,X,M,H)
    return rule(ni,10**30,*inner)+rule(no,10**23,*outer)+extra


def check(d):
    zeta=Q('.00485')
    z=frozen_change()
    assert z<zeta and frozen_change(no=9)>zeta
    s=Q('.626')
    assert max(localize.lc-Q('23.44'),Q('23.49')-localize.lc)<s*localize.H0
    def speed(u):
        N,Y,_=bridge.bounds(u,improved=True)
        return localize.price(d,s,Q('1.5e-8'),N,Y)[1]
    N,Y,_=bridge.bounds('.0016',improved=True)
    assert N<Q('.0004') and Y<Q('.015')
    v=speed(zeta)
    assert v>Q('.006') and speed(Q('.0054'))<0
    print('Endpoint frozen comparison and speed',float(z),float(v),'low degree and large increment rejected')


if __name__=='__main__':
    import numpy as np
    import sys
    inner_hull(sys.argv[1])
    with np.load(sys.argv[2]) as d:
        check(d)
