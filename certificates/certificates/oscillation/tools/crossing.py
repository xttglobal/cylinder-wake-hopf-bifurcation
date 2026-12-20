"""Conditional complex slope and physical parameters. See Section 6 §5."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import bridge, endpoint
from localize import lc,H0,T0,x,y,u,v,restrict,bracket,b,rootkap,main

left,right=Q('23.4608'),Q('23.4671')


def center(n,mag,a,b1):
    h,rho=Q('.0206'),1100
    assert n%2 and n<16
    assert Q('23.4401')<left-h and right+h<Q('23.4899')
    assert h*(rho+Q(1,rho))/2<12
    e=Q(2*mag,rho**(n+1))
    return n*(a+e/(1-Q(1,rho)))/h+4*b1+e*(n+1)**2/h/(1-Q(4,rho))


def atan_recip(k):
    def partial(n):
        return sum(Q((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(n))
    return partial(8),partial(9)


def check(d):
    # Call after the local and endpoint comparisons.
    zeta=endpoint.frozen_change(13,11,center)
    assert zeta<Q('.0006')<endpoint.frozen_change(11,9,center)
    N,Y,_=bridge.bounds('.0006',improved=True)
    C,O,G=map(Q,('.00008','.0032','1.02e-8'))
    assert N<C and Y<O
    s,t,h=map(Q,('.106','.0065','.014'))
    assert max(lc-left,right-lc)<s*H0
    w=restrict(d,s+h/H0,Q('.110'),G)[0]
    assert w<Q('.0181')
    fixed=(1+Q('.03901')/lc)*T0*w/h
    j=restrict(d,s,Q(1),G)[0]/(1-t)
    assert j<Q('.016')
    tp,r,z=restrict(d,s,t,G)
    assert tp<t
    a,f=r/b,z/b
    inner=Q('.034')+Q('1.27')*a/rootkap+Q('12.7')*f+92*a*f
    outer=Q('1.1e-12')+Q('9e-6')*a/rootkap+Q('3.2e-6')*f+a*f/rootkap
    err=fixed+right*T0*(inner*C+outer*O)/(main*(1-j))
    assert Q('.0100')<err<Q('.0101')
    for intercept,slope,lo,hi in ((x,u,'.087','.1074'),(y,v,'.3898','.4101')):
        assert slope>0
        assert Q(lo)+err<(intercept+slope*(2*left-lc))/lc
        assert (intercept+slope*(2*right-lc))/lc<Q(hi)-err
    l,r,t0=map(Q,('23.463903','23.464034','.00504'))
    assert left<l<r<right and max(lc-l,r-lc)<Q('.031')*H0
    assert restrict(d,Q('.031'),t,G)[0]<t0
    _,wl,wr=bracket(l,r,t0)
    assert Q('8.556022')<wl<wr<Q('8.556088')
    assert 2*l==Q('46.927806') and 2*r==Q('46.928068')
    al,au=atan_recip(5)
    bl,bu=atan_recip(239)
    pl,pu=16*al-4*bu,16*au-4*bl
    stl=(y+v*(l-lc)-T0*t0)/(lc*pu)
    stu=(y+v*(r-lc)+T0*t0)/(lc*pl)
    assert Q('.11607048')<stl<stu<Q('.11607072')
    print('Centered variation, slope error, St',*map(float,(zeta,err,stl,stu)),
          'lower truncation rejected')


if __name__=='__main__':
    import numpy as np
    import sys
    with np.load(sys.argv[1]) as d:
        check(d)
