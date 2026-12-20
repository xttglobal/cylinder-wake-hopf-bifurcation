"""Periodic-branch direction from the two response comparisons (Section 7)."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import json
from pathlib import Path

import numpy as np

from pairing import D0,s0
from patchbound import sqrt
from tight import a
import portable

ell,h = Q('23.4639607'),Q('23.4639762')
wl,wh = Q('8.5560509'),Q('8.5560587')
rl,rh = Q('.09567'),Q('.09870')
il,ih = Q('.39844'),Q('.40147')


def print_pair(label, pair, low, high):
    x,y=pair
    print(label,float(x),float(y))
    assert Q(low)<x<y<Q(high)
    return pair


def norm_data():
    portable.read()
    n=json.loads(Path(portable.RECORD).read_text())['nano'][0]
    with np.load(portable.JET) as f:
        v,e=f['vv'][0],f['dv'][0]
    guard=Q('1.0000001')
    def val(j):
        return (Q(float(v[j]))+Q(float(e[j])))*guard
    lo=(Q(float(v[0]))-Q(float(e[0])))/guard-Q(n[0],10**9)
    hi=val(0)+Q(n[0],10**9)
    price=a+sum(abs(s0)**k*(val(j)+Q(n[k],10**9)) for k,j in [(1,1),(2,3)])
    assert Q('.99997')<lo<hi<Q('1.00003') and price<Q('.000282')<2*price
    print('portable constant, change to fitted',*map(float,(lo,hi,price)))
    unit=lo-price,hi+price
    proj=1-price/lo,1+price/lo
    mass=Q('1.803')-price/Q('.186'),Q('1.804')+price/Q('.186')
    return unit,proj,mass


def cubic(incident=1):
    # Millionths. Bound both coordinates of the rotated numerator.
    X,Y=D0
    j=X*X+Y*Y
    H=sqrt(j)
    L=H-Q('1e-29')
    assert 0<L and L*L<j<H*H
    A=Q('.05024')*X+Q('.167052')*Y
    B=Q('.167052')*X-Q('.05024')*Y
    assert A>0 and B>0
    e,s,t,u,v=map(Q,
                      ('.0026','.154','4e-7','.042','.21'))
    other=Q('16.41')*e+Q('.00628')*s+Q('.00821')*t
    r=Q('.12')+Q('.4161')+Q('.1161')+incident*(u+other)
    i=Q('1.36')+Q('.4161')+Q('.1161')+incident*(v+other)
    x0,x1=Q('1.74215')-A/L-r,Q('1.74215')-A/H+r
    y0,y1=Q('6.2822')+B/H-i,Q('6.2822')+B/L+i
    assert x1>abs(x0) and y1>abs(y0)
    eps=Q('.00602')
    d=eps*sqrt(x1*x1+y1*y1)
    # The reciprocal of the relative D disc has centre 1/(1-eps^2).
    k0=ell/((1-eps**2)*H*10**6)
    k1=h/((1-eps**2)*L*10**6)
    print('rotated Re and minus Im, reciprocal loss',*map(float,(x0,x1,y0,y1,d)))
    if incident==1:
        assert Q('.94586')<x0<x1<Q('2.42153') and Q('4.30072')<y0<y1<Q('8.59240')
    else:
        assert incident==20 and x0<=d and y0<=d
        print('both sign tests fail',float(x0-d),float(y0-d))
    if not (x0>d and y0>d):
        raise ArithmeticError('sign comparison')
    return (k0*(x0-d),k1*(x1+d)),(k0*(y0-d),k1*(y1+d))


def pi_bounds():
    # Machin with alternating series bounds.
    def f(q,n):
        return sum(Q((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n))
    return 16*f(5,12)-4*f(239,5),16*f(5,13)-4*f(239,4)


def check():
    unit,proj,mass=norm_data()
    x,y=cubic()
    try:
        cubic(20)
    except ArithmeticError as exc:
        assert str(exc)=='sign comparison'
    else:
        raise ArithmeticError('twentyfold incident error accepted')
    print_pair('Re F_s',x,'.0015649','.0043421')
    print_pair('-Im F_s',y,'.0074500','.0151670')
    l=x[0]/rh,x[1]/rl
    assert 2*ell==Q('46.9279214') and 2*h==Q('46.9279524')
    assert Q('.0158556')<l[0]<l[1]<Q('.0453862')
    w=il*l[0]+y[0],ih*l[1]+y[1]
    for name,(a,b) in [('fitted',(Q(1),Q(1))),('projection',proj),('unit V',unit)]:
        for label,(p,q),lo,hi in [('lambda',l,'.01584','.04542'),('omega',w,'.01375','.03341')]:
            print_pair(name+' '+label,(p/b**2,q/a**2),lo,hi)
    print_pair('dK/dlambda',(mass[0]**2/(4*l[1]),mass[1]**2/(4*l[0])),'17.87','51.40')
    slope=print_pair('domega/dlambda',(il+rl*y[0]/x[1],ih+rh*y[1]/x[0]),'.5625','1.3581')
    pl,ph=pi_bounds()
    print_pair('St',(wl/(ph*h),wh/(pl*ell)),'.11607050','.11607069')
    print_pair('dSt/dRe_D',((slope[0]-wh/ell)/(2*ph*h),(slope[1]-wl/h)/(2*pl*ell)),
               '.001342','.006739')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    check()
