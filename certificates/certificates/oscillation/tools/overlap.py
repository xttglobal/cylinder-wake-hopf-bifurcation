"""Product norms for replacing the fixed modes in the second harmonic."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import hashlib
import time
from types import SimpleNamespace

import numpy as np

import cert2
import doublecheck
import fem
import major
import twomesh
from patchbound import iv, up, sqrt


def products():
    start = time.monotonic()
    bx,bt,(p,pa) = twomesh.fixed(False)
    _,_,(z,za) = twomesh.fixed(True)
    edge = 300
    f = SimpleNamespace(nx=edge,nt=len(bt)-1,par='o',p=7)
    fem.Fem.number(f)

    def trial(path,digest):
        with np.load(path) as d:
            assert np.array_equal(d['bx'],bx[:edge+1]) and np.array_equal(d['bt'],bt)
            x = d['x']
        assert x.dtype==np.complex128 and x.shape==(f.N+1,) and x[-1]==0
        assert hashlib.sha256(x.tobytes()).hexdigest()==digest
        return x
    with np.load('runs/doubleC_data.npz') as data:
        h = trial('runs/h2C.npz',data['ph'])
        d = trial('runs/d2C.npz',data['dh'])
    a,w,r = cert2.quad(15)
    assert r<1e-9
    basis = major.shape(cert2.shapes(7)[0],a,3)
    hx,ht = np.diff(bx),np.diff(bt)
    assert min(hx.min(),ht.min())>1e-5
    def tab(h):
        y = basis[None]/h[:,None,None,None]**np.arange(3)[None,:,None,None]
        y[:,:,[1,3]] *= h[:,None,None,None]
        return y

    E = SimpleNamespace(F=f,t=[tab(ht)])
    def mag(c,abs_c=None):
        u = doublecheck.Samples.poly(E,c,mag=abs_c)
        def upper(v):
            return abs(v.v)+v.e
        return np.hypot(upper(u(1,0)),upper(u(0,1))),upper(u(2,0)+u(0,2))

    sums = np.zeros(8)
    base = ht[:,None,None]*w[None,:,None]*w[None,None,:]/2
    for i,step in enumerate(hx):
        E.x = [tab(hx[i:i+1])]
        P,L = mag(p[i],pa[i])
        Z,_ = mag(z[i],za[i])
        m = float(iv.exp(-iv.mpf(float(bx[i]))).b)*(1+1e-13)
        W = base*step*m*m
        features = [P*P,Z*Z]
        if i<edge:
            ids = f.gm[i*f.nt:(i+1)*f.nt,:64]
            H,K = mag(h[ids])
            D,_ = mag(d[ids])
            features += [H*H,H*P,H*Z,m*K*Z,P*D,m*L*D]
        sums[:len(features)] += [np.sum(W*y*y) for y in features]

    print('seconds',time.monotonic()-start)
    print('pp zz hh hp hz curl(h)z pd curl(p)d',np.sqrt(sums))
    return np.sqrt(sums)


def bound(moments,a,b):
    pp,zz,hh,hp,hz,kz,pd,ld = map(up,moments)
    p,z,h = map(sqrt,(pp,zz,hh))
    k,j = Q('.186'),Q('.373')
    def c4(rate):
        return sqrt(sqrt(1/(Q('12.56')*rate**2)))
    C,D = c4(k),c4(j)
    r = sqrt(Q(2))
    w = Q('23.464021')/4
    db = w*r*(p+C*a/2)*C*a
    dl = (C+D)*z*a+r*(p+C*a)*D*b
    first = w*a*sqrt(pd**2+(ld/k)**2)+r*hp*b+a*sqrt(hz**2+(kz/k)**2)
    second = w/2*r*(C*a)**2*Q('.001249')+r*h*C*a*b
    cross = Q('1.0011')/Q('.0733')*(db*(dl+Q('6.472e-6'))+dl*Q('3.613e-5'))
    radius = Q('3.922e-9')+first+second+cross
    for label,x in [('db',db),('dl',dl),('first',first),('second',second),
                    ('cross',cross),('radius',radius)]:
        print(label,float(x))
    return radius


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    m = products()
    a,b = Q('.00006561'),Q('.00003842')
    ok = bound(m,a,b)
    print('doubled mode error control')
    bad = bound(m,2*a,2*b)
    assert ok<Q('2.514e-7')<Q('7.06e-7')<bad
