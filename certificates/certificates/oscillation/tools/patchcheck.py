"""Certify a corrected zeroth coefficient against the original sharp jet."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
from fractions import Fraction as Q
import hashlib
import math
import resource
import time
from types import SimpleNamespace

import numpy as np

import cert2
import closing
import doublecheck
import fem
import jetcheck
import major
import meshcert
import patchmode
import portable
import shared
import sharpcheck
import twomesh
from doublecheck import Poly, eps
from localize import lc, H0, T0, rootkap, orders, stresses, modulus
from pairing import S, t, G, lam, s0


def digest(x):
    return hashlib.sha256(memoryview(x).cast('B')).hexdigest()


def load(path, patch, adj):
    bx,bt,F,X,sha = twomesh.trial(path,adj)
    grid = hashlib.sha256(bx.tobytes()+bt.tobytes()).hexdigest()
    with np.load(path+'_data.npz') as d:
        assert sha==d['sha'] and grid==d['grid'] and d['adj']==adj
    u = X[:,0].copy()
    del X
    f = SimpleNamespace(nx=F.nx,nt=F.nt,p=9,par='e',bx=bx,bt=bt,hx=np.diff(bx),
                        ht=np.diff(bt),lam=closing.LC)
    with np.load(portable.JET) as j:
        f.kap = float(j['kap'])
    assert f.kap==fem.rates(8.5561,f.lam,.35,.5)[1] and Q(f.kap)>rootkap**2
    fem.Fem.number(f)
    ids = f.gm[:,patchmode.extend(9)]
    assert np.array_equal(ids<0,F.gm<0)
    a,b = cert2.shapes(9)
    assert (a[:8],b[:7])==cert2.shapes(7)
    v = np.zeros(f.N+1,complex)
    v[ids] = u[F.gm]
    assert v[-1]==0 and np.array_equal(v[ids],u[F.gm])
    del ids,F
    with np.load(patch+'.npz') as d:
        assert d['p']==9 and d['sha']==digest(u)
        used,dx = d['used'],d['x']
    assert used.ndim==1 and used.dtype==np.int32 and dx.shape==used.shape
    assert used.min()>=0 and used.max()<f.N and (np.diff(used)>0).all()
    w = v.copy()
    w[used] += dx
    assert w[-1]==0 and abs(w).max()<1e10
    return f,w,w-v,sha,grid


class Samples(doublecheck.Samples):
    def __init__(self,F,A,R):
        self.F,self.A,self.R = F,A,R
        assert A.shape==(12,F.nx,F.nt,11,11) and R.shape==A.shape[:3]
        assert np.max(abs(A))<1e9 and np.max(R)<1e7 and np.min(R)>=0
        self.n = n = 20
        z,w,self.qerr = cert2.quad(n)
        assert self.qerr<1e-9
        self.w = np.sqrt(w[:,None]*w)
        self.P = major.legt(z,10)
        p,q = cert2.shapes(9)
        self.b,self.c = major.shape(p,z,3),major.shape(q,z,2)
        self.k = math.sqrt(F.kap)
        self.lam = F.lam

    def strip(self,i):
        jetcheck.Eval.strip(self,i)
        self.fields = [(u,s,r+eps*s+1e-150)
                       for u,s,r in zip(self.f,self.s,self.R[:,i])]
        return self

    def poly(self,c,k=0):
        b = c.reshape(self.F.nt,10-k,10-k)
        m = abs(b)
        x,t = self.x[k],self.t[k]
        def get(i,j):
            u,v = x[:,i].swapaxes(-1,-2),t[:,j]
            return Poly(u@b@v,eps*(abs(u)@m@abs(v))+1e-150)
        return get

    def test(self,u,adj,change):
        c = u[self.gm]
        d = self.poly(c[:,:100])
        dx,dt = d(1,0),d(0,1)
        lap = d(2,0)+d(0,2)
        k,l = self.k,self.lam
        V = [[(1,0,lap)],[(k,None,dx)],[(k,None,dt)]]
        if change:
            j = 5
            nu = closing.H*closing.SLOPE
            A = [[(-closing.H/l,0,lap)],[],[]]
        else:
            j = 0
            nu = closing.NU
            h,g = self.poly(c[:,100:181],1),self.poly(c[:,181:],1)
            A = [[(1,0,lap),(1,1,h(0,0))],
                 [(1/k,None,h(1,0)),(-1/k,None,g(0,1))],
                 [(1/k,None,h(0,1)),(1/k,None,g(1,0))]]
        if adj:
            nu = nu.conjugate()
            A[0] += [(l,j+6,dx),(-l,j+5,dt)]
            A[1].append((-l/k,j+4,dt))
            A[2].append((l/k,j+4,dx))
        else:
            A[1] += [(l/k,j+3,lap),(l/k,j+4,dt)]
            A[2] += [(-l/k,j+2,lap),(-l/k,j+4,dx)]
        A[1].append((nu/k,None,dx))
        A[2].append((nu/k,None,dt))
        a,e = self.features(A)
        v,b = self.features(V)
        m = np.linalg.norm(v.reshape(3,-1)[1:])/k+b/k
        return np.array([np.linalg.norm(a),e,np.linalg.norm(v),b,m])


def evaluate(base,path,patch,adj,sample):
    start = time.monotonic()
    with open(base,'rb') as a:
        assert hashlib.sha256(a.read()).hexdigest()==sharpcheck.BASE
    C = shared.check(base)
    F,w,dw,sha,grid = load(path,patch,adj)
    bx,bt = F.bx,F.bt
    edge, = np.flatnonzero(bx==C.bx[165])
    changed = (dw[F.gm]!=0).reshape(F.nx,-1).any(axis=1)
    print('changed',sum(changed),'last',np.flatnonzero(changed)[-1],'join',edge)
    els = [0,1,50,edge-1] if sample else None
    a,b = meshcert.surrogates(C,bx[:edge+1],bt,mode=True,els=els)
    c,d = sharpcheck.uniform(bx[edge:],bt)
    A,R = np.concatenate((a,c),axis=1),np.concatenate((b,d),axis=1)
    del a,b,c,d
    E = Samples(F,A,R)
    acc = np.zeros((2,5))
    mass = np.zeros(F.nx)
    for i in (els+[edge,F.nx-1] if sample else range(F.nx)):
        B = E.strip(i).test(w,adj,False)
        acc[0] += B**2
        mass[i] = B[-1]
        if changed[i]:
            acc[1] += E.test(dw,adj,True)**2
        if i%100==0 or sample:
            print('strip',i,'time',round(time.monotonic()-start,2),flush=True)
    print('time',time.monotonic()-start,'peak KiB',resource.getrusage(0).ru_maxrss)
    print('norms',np.sqrt(acc))
    if not sample:
        return dict(sha=sha,grid=grid,adj=adj,corrected=digest(w),bx=bx,
                    acc=np.sqrt(acc),mass=mass,exterior=changed[edge:].any())


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',choices=['U','Z'])
    p.add_argument('--sample',action='store_true')
    args = p.parse_args()
    path,patch = 'runs/sharp'+args.side,'runs/patch'+args.side
    d = evaluate('runs/base_spline.npz',path,patch,args.side=='Z',args.sample)
    if d is not None:
        np.savez(patch+'_data.npz',**d)
