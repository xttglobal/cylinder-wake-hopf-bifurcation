"""NUMERICAL. Stress size by component and tensor degree, also after patch steps."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys

import numpy as np
import fem
import modefields
import sharp


def read(path,q=10):
    with np.load(path) as d:
        f = sharp.Extended(str(d['base']))
        F = fem.Fem(f,d['bx'],d['bt'],'e',float(d['kap']),p=int(d['p']),q=q,
                    adj=bool(d['adj']),chunk=192)
        F.nu = complex(d['mu'])
        return F,d['x']


def spectra(F,u):
    L = np.polynomial.legendre.legvander(2*F.g-1,F.q-1)
    L *= np.sqrt(F.w[:,None]*(2*np.arange(F.q)+1))
    z = modefields.Fields(F)
    rows = []
    for i,j in F.els:
        _,B,_,A,*_ = z.block(i,j).values(u[F.gm[i:j],None],F.adj)
        r = (A+F.nu*B).reshape(-1,3,F.q,F.q)
        c = abs(L.T@r@L)**2
        rows.append(c)
    return np.concatenate(rows).reshape(F.nx,F.nt,3,F.q,F.q)


def report(F,v):
    r = np.exp(F.bx[:-1])
    print('r    total    three features   low X T   radial subsets  >1/10 peak boxes')
    for lo,hi in [(1,1e10),(1,3),(3,20),(20,60),(60,160),(160,350),(350,600),
                  (600,1000),(1000,1800),(1800,3000),(3000,1e10)]:
        w = v[(r>=lo)&(r<hi)]
        f = w.sum((0,1))
        n = w.sum((2,3,4))
        z = np.r_[f.sum(),f.sum((1,2)),f[:,:5,:5].sum(),f[:,5:].sum(),
                  f[:,:5,5:].sum(),f[:,5:].sum((1,2))]
        print('%5d'%lo, ' '.join('%5.2f'%k for k in 1e6*np.sqrt(z)),
              np.sum(n>.1*n.max()))


if __name__=='__main__':
    for path in sys.argv[1:]:
        F,u = read(path)
        print(path,F.nx,F.nt)
        report(F,spectra(F,u))
        del F,u
