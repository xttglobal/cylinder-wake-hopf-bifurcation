"""Dirichlet multipliers and outer traces for the mean output. See Section 15."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from types import SimpleNamespace
from math import floor, ceil

import numpy as np

import cert2
import doublecheck
import major
import twomesh
from patchbound import iv, up

def schur(bx,m,degree=7):
    # Each x interval can meet any part of this 1/200 bin.
    den = 200
    L = iv.log(1600)
    end = 1476
    assert (end-1 < den*L < end) and 2*iv.pi > iv.mpf('6.28')
    def logterm(j):
        d = iv.mpf(j)/den
        return float((-iv.log(1-iv.exp(-d))).b)+1.e-13
    table = np.array([0.]+[logterm(j) for j in range(1,2*end+1)])
    boxes = np.arange(end)
    total = np.zeros(end)
    for a,b,c in zip(bx,bx[1:],m):
        if iv.mpf(float(a))>L:
            break
        lo = floor(Q(float(a))*den)
        hi = min(end,ceil(Q(float(b))*den))
        # Cap the integral of either log singularity on one strip.
        h = iv.mpf(float(b))-iv.mpf(float(a))
        table[0] = float((1+iv.log(1+2*(degree+1)**2/h)).b)+1.e-13
        direct = np.maximum(0,np.maximum(lo-boxes-1,boxes-hi))
        image = np.maximum(0,2*(end-1)-hi-boxes-1)
        total += (np.minimum(hi,boxes+1)/den+table[direct]+table[image])*c*c
    return up(np.sqrt(total.max()/6.28))

def measure(adj):
    bx,bt,(coef,mag) = twomesh.fixed(adj)
    a,w,r = cert2.quad(8)
    assert r < 1e-8
    H = major.shape(cert2.shapes(7)[0],a,3)
    hx,ht = np.diff(bx),np.diff(bt)
    def tab(h):
        y = H[None]/h[:,None,None,None]**np.arange(3)[None,:,None,None]
        y[:,:,[1,3]] *= h[:,None,None,None]
        return y
    E = SimpleNamespace(F=SimpleNamespace(nt=len(ht)),t=[tab(ht)])
    base = ht[:,None,None]*w[None,:,None]*w[None,None,:]
    m = np.zeros(len(hx))
    out = np.zeros((2,2))
    trace = None
    ends = [iv.log(1280),iv.log(1600)]
    for i,h in enumerate(hx):
        E.x = [tab(hx[i:i+1])]
        f = doublecheck.Samples.poly(E,coef[i],mag=mag[i])
        x,t = f(1,0),f(0,1)
        def amp(f):
            return abs(f.v)+f.e
        W = base*h
        m[i] = np.sqrt(np.sum(W*(amp(x)**2+amp(t)**2)))
        l,u = iv.mpf(float(bx[i])),iv.mpf(float(bx[i+1]))
        if u<ends[0]:
            continue
        assert u>ends[0]
        if l<ends[1]<u:
            trace = float((8*m[i]/iv.sqrt(1600*(u-l))).b)
        def neg(v):
            return doublecheck.Poly(-v.v,v.e)
        p = f(1,1)+neg(t)
        q = f(0,2)+x+x+neg(f(2,0))
        ir = float(iv.exp(-l).b)
        D2 = ir**2*np.sum(W*(4*amp(p)**2+amp(q)**2))
        for j,e in enumerate(ends):
            if u>e:
                out[j] += [m[i]**2,D2]
            else:
                assert u<e
    A = schur(bx,m)
    assert trace is not None
    y = [up(z) for z in np.sqrt(out).ravel()]
    print('Z' if adj else 'P','mass',np.linalg.norm(m),'Schur',float(A),
          'trace',trace,'outer mass, strain',*map(float,y))
    return A,up(trace),*y

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    measure(False)
    measure(True)
