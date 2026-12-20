"""Rebuild the 12 derivative tables needed by rig.py from the pinned
reference, in blocks. No input cache and no generated file.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import hashlib
import resource
import time

import gmpy2
import numpy as np

import ball as bl
import flowb
from ball import B,LD

def nodes(u):
    # Choose actual binary64 samples. Check their normalized distances
    # to the extrema independently of the implementation of np.cos.
    a,h=u[:-1,None],np.diff(u)[:,None]
    c=(1-np.cos(np.pi*np.arange(25)/24))/2
    c[0],c[-1]=0,1
    z=np.clip(a+h*c,a,u[1:,None])
    ideal=bl.ld([(1-gmpy2.cos(gmpy2.const_pi()*j/24))/2 for j in range(25)])
    delta=(B(z)-a)*(B(u[1:,None])-a).inv()-ideal
    assert np.max(delta.a())<1e-8
    # The exact sample is the midpoint. Keep the same radius as Flow.sups.
    return B(z,h*1e-15)

def block(f,u,e):
    n=e+f.p
    A=f.rows(nodes(u),10,ii=np.arange(n))
    out={}
    inflation=1/np.cos(f.p*np.pi/48)*1.0001*(1+1e-9)
    assert inflation>1.41435
    for l in (0,1,2,7,8,9):
        D=A[l,:n]
        for m in range(10-l):
            if max(m,l)>=7:
                a=D.a().max(-1)
                out[m,l]=np.stack([a[i:i+f.p+1-m].max(0) for i in range(e)])*inflation
            if m<9-l:
                i=np.arange(len(D.m)-1)
                w=(B(f.tx[i+f.p+1])-B(f.tx[i+m+1])).inv()*LD(f.p-m)
                D=(D[1:]-D[:-1])*w[:,None,None]
    return out

class Fresh(flowb.Flow):
    def sups(self):
        assert __debug__ and self.hash==flowb.PIN
        assert self.p==12 and len(self.u)==1 and self.nth==11
        u=np.unique(np.concatenate(self.ms))
        e=int(np.searchsorted(self.bx,8.8125))
        assert self.bx[e]>=8.8125 and min(np.diff(u))>=2**-14
        start=time.monotonic()
        tables=[block(self,u[j:j+25],e) for j in range(0,len(u)-1,24)]
        D={k:np.hstack([t[k] for t in tables]) for k in sorted(tables[0])}
        assert len(D)==12
        for a in D.values():
            assert a.shape==(e,len(u)-1) and np.isfinite(a).all() and a.min()>=0
        sha=hashlib.sha256(b''.join(a.tobytes() for a in D.values())).hexdigest()
        print('reference',self.hash,'derivatives',sha,'shape',e,len(u)-1,
              'seconds',round(time.monotonic()-start,2),'peak MiB',
              resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,flush=True)
        return u,D

if __name__=='__main__':
    Fresh().sups()
