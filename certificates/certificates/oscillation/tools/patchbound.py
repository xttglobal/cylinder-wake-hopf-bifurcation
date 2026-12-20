"""Rational comparisons for the corrected first harmonic at the crossing."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from math import isqrt, ceil

import numpy as np

import refine
import offmesh
from localize import lc, H0, T0, rootkap, orders, stresses, modulus
from pairing import S, t, G, lam, s0

iv = offmesh.iv
M = Q('3.045e-7')
circle = Q('2.32')
pi2 = Q('6.28')


def up(x):
    assert x >= 0
    return Q(float(x))*Q('1.0000001')+Q('1e-120')


def sqrt(x):
    return Q(1+isqrt(int(x*10**60)),10**30)


def harmonic(n):
    return Q(sum((10**6+i-1)//i for i in range(1,n+1)),10**6)


def angular(bx,mass,V):
    # Split the energy of a Dirichlet multiplier at angular order N.
    L = iv.log(1600)
    assert iv.mpf('7.37')<L<iv.mpf('7.38') and iv.exp(iv.mpf('.125'))<iv.mpf('1.134')
    assert iv.exp(iv.mpf('2.74'))>11 and 2*iv.pi>iv.mpf('6.28')
    assert len(bx)==1+len(mass)
    bins = [Q(0)]*61
    trace = None
    for a,b,m in zip(bx,bx[1:],mass):
        if iv.mpf(float(a))>L:
            break
        y = up(m)
        k = min(60,ceil(8*Q(float(b))))
        assert 1<=k<=60
        bins[k] += y*y
        if iv.mpf(float(a))<L<iv.mpf(float(b)):
            h = Q(float(b))-Q(float(a))
            trace = 10*y*sqrt(1/(1600*h))
    assert trace is not None
    mass2 = sum(bins)
    moment = sum(min(Q('1.134')**k,1600)**2*u for k,u in enumerate(bins))
    swift = mass2/pi2+sqrt(moment)*V
    def bound(n):
        hn = harmonic(n)
        low = sum((min(Q(k,8),Q('7.38'))+hn+(Q('.1') if k<=48 else hn))*u
                  for k,u in enumerate(bins))/pi2
        return sqrt(low+swift/(n+1)),n
    q,n = min(bound(n) for n in (12,20,32,50,80,128,200,320,500,800,1250,2000))
    # Global version for all unmeasured terms.
    hn = harmonic(10000)
    assert ((Q('7.38')+2*hn)/pi2/rootkap**2+
            (1/pi2/rootkap**2+1600/rootkap)/10001)<12**2
    print('angular',n,float(q),'mass',float(sqrt(mass2)),'trace',float(trace))
    return q,trace


def modulus_lower(scale):
    assert Q(float(scale.real))**2+Q(float(scale.imag))**2>Q('.9999')**2
    return Q('.9999')


def bound(d,c,adj,*,localized=False,G=G,M=M,S=S,t=t,ds=None):
    assert c['sha']==d['sha'] and c['grid']==d['grid']
    assert bool(d['adj'])==bool(c['adj'])==adj
    assert not c['exterior']
    def norms(k):
        return [up(x)+up(y) for x,y in zip(d[k+k],d['d'+k])]
    r,v = norms('r'),norms('v')
    assert len(r)==len(stresses) and len(v)==len(orders)
    def price(a,ords):
        return sum(x*S**i*t**j for x,(i,j) in zip(a[1:],ords[1:]))
    (r0,e0,v0,f0,m0),(r1,e1,v1,f1,m1) = [list(map(up,row)) for row in c['acc']]
    diff = v1+f1
    vmore = price(v,orders)
    V = v0+f0+vmore
    h = H0*S
    extra = S*(r1+e1)+(h/lc)**2*diff+t*T0*m1/rootkap
    stress = r0+e0+extra+price(r,stresses)
    a,trace = angular(c['bx'],c['mass'],v0+f0)
    if localized:
        from meantrace import schur
        a = schur(c['bx'],c['mass'],9)
        print('Schur',float(a))
    a += 12*vmore
    inn,out,om,first = map(up,d['weights'])
    factor = 1/rootkap if adj else Q(1)
    if adj:
        az = 2*a
        if localized:
            # Holder for the term with the derivative on the multiplier.
            C = sqrt(sqrt(1/(Q('12.56')*rootkap**2)))
            az = a+C*(Q('.1982')+C*Q('.00002510'))/modulus_lower(d['scale'])
        flow = G*az+2*M*circle*(trace+circle*vmore)+M*(out+diff)/rootkap
    else:
        flow = G*a+M*(out+m1)
    nonlin = Q('.000025')*(h/Q('.04'))**2
    tail = (h/lc)**3/(1-h/lc)
    flow = lc*flow+nonlin*V/rootkap+tail*V
    assert circle**2*rootkap>1
    join = lc*Q('.005')*(om*factor+Q('.123')*first)
    residue = stress+flow+join
    if ds is None:
        ds = max(lam-Q('23.463916'),Q('23.464021')-lam)/H0
    assert abs(s0)+ds<S
    moving = ds*(v[1]+2*S*v[3])+t*(v[2]+S*v[4]+t*v[5])
    scale = modulus(complex(d['scale']))
    trial = Q(float(d['distance']))+scale*(diff+moving)
    result = trial+scale*residue/refine.gap
    for name,val in [('extra',extra),('stress',stress),('flow',flow),('join',join),
                     ('residue',residue),('change',diff),('trial',trial),('radius',result)]:
        print(name,float(val))
    if localized:
        return result,scale*residue/refine.gap
    return result,trial


def replay(side):
    with np.load('runs/sharp'+side+'_data.npz') as f:
        d = dict(f)
    with np.load('runs/patch'+side+'_data.npz') as f:
        c = dict(f)
    print(side,c['corrected'])
    r,trial = bound(d,c,side=='Z')
    print('quadrupled constant stress control')
    c['acc'][0,0] *= 4
    bad,_ = bound(d,c,side=='Z')
    return r,trial,bad


def phase(u,z):
    a = (u+Q('.00005562'))/Q('.979986')
    b = (z+Q('.00004018'))/Q('.979986')
    def compare(c):
        return (1+c*a)*(1+c*b)*Q('1.00584')-1
    print('normalization factors',float(a),float(b),'D relative',float(compare(1)),
          'double change control',float(compare(2)))
    assert compare(1)<Q('.00602')<compare(2)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    u,v,f = replay('U')
    z,w,g = replay('Z')
    phase(v,w)
    assert z<Q('.00003842')<g
    assert u<Q('.00006561')<f
