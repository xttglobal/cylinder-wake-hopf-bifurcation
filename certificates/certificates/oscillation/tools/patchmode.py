"""NUMERICAL. Raise the degree only on the support of the large residual."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
import hashlib
import resource
import time

import numpy as np
from scipy.ndimage import maximum_filter

import fem
import resparts


def extend(p):
    # Local indices of the degree seven basis in the degree p basis.
    a = (p+1)**2
    def grid(n,k):
        return np.arange(n*n).reshape(n,n)[:k,:k].ravel()
    b = grid(p,7)
    return np.r_[grid(p+1,8),a+b,a+p*p+b]


class Patch(fem.Fem):
    def restrict(self,mask):
        cell = self.cell = np.flatnonzero(mask)
        ids = self.gm
        free = np.ones(self.N+1,bool)
        free[-1] = False
        free[ids[~mask.ravel()]] = False
        self.used = np.flatnonzero(free)
        numbering = np.full(self.N+1,-1)
        self.N = len(self.used)
        numbering[self.used] = np.arange(self.N)
        self.gm = numbering[ids[cell]]
        assert self.gm[:,self.B].min() >= 0
        ends = np.r_[0,1+np.flatnonzero(np.diff(cell)>1),len(cell)]
        self.els = [(c,min(c+self.chunk,b)) for a,b in zip(ends,ends[1:])
                    for c in range(a,b,self.chunk)]
        print('active',len(cell),'of',mask.size,'variables',self.N,'blocks',len(self.els))

    def tab(self,a,b):
        assert self.cell[b-1]-self.cell[a]==b-a-1
        return super().tab(self.cell[a],1+self.cell[b-1])


def improve(F,u,mask,p):
    P = Patch(F.flow,F.bx,F.bt,F.par,F.kap,p=p,adj=F.adj,chunk=24)
    P.restrict(mask)
    P.factor(F.nu)
    base = u[F.gm[P.cell]]
    idx = extend(p)
    def update(x):
        sums = np.zeros(3)
        def load(a,b):
            U,B,V = P.tab(a,b)
            K = U+F.nu*B
            r = K[:,:,idx]@base[a:b,:,None]
            if x is not None:
                c = x[P.gm[a:b],None]
                r += K@c
                v = V@c[:,:(p+1)**2]
                sums[1] += np.linalg.norm(v)**2
                sums[2] += np.linalg.norm(v[:,P.q**2:])**2/P.kap
            sums[0] += np.linalg.norm(r)**2
            return -K.conj().transpose(0,2,1)@r
        rhs = P.load(load,1)
        print('stress, V change, mass change',np.sqrt(sums),flush=True)
        return rhs
    y = np.concatenate(P.solve(update(None)))[:,:,0]
    x = np.zeros(P.N+1,complex)
    x[P.gm] = y
    assert np.array_equal(x[P.gm],y) and x[-1]==0
    update(x)
    return P.used,x[:-1]


def run(path,p,leave,pilot,out):
    start = time.monotonic()
    F,u = resparts.read(path,q=9)
    assert F.p==7
    if pilot:
        mask = np.zeros((F.nx,F.nt),bool)
        i = np.searchsorted(F.bx,np.log(420 if F.adj else 40))
        mask[i:i+28,-10:] = True
        if not F.adj:
            mask = mask[:,::-1]
    else:
        e = resparts.spectra(F,u).sum((2,3,4))
        v = np.sort(e.ravel())
        j = np.searchsorted(np.cumsum(v),(leave*1e-6)**2)
        mask = maximum_filter(e>=v[j],size=5)
        print('full and omitted',np.sqrt(e.sum()),np.sqrt(e[~mask].sum()))
    used,x = improve(F,u,mask,p)
    if out:
        sha = hashlib.sha256(u.tobytes()).hexdigest()
        np.savez(out,used=used.astype(np.int32),x=x,p=p,sha=sha)
    print('peak GiB',resource.getrusage(0).ru_maxrss/2**20,
          'time',time.monotonic()-start)


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('path')
    ap.add_argument('--p',type=int,default=9)
    ap.add_argument('--leave',type=float,default=.2)
    ap.add_argument('--pilot',action='store_true')
    ap.add_argument('--out')
    run(**vars(ap.parse_args()))
