"""NUMERICAL forced second harmonic and adjoint at fixed portable P,Z."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
import resource
import time

import numpy as np

import fem
import flow
import twomesh

LAM = 23.46396844
OMEGA = 8.55605483
KAP = .1396046504387051


def fixed():
    bx, bt, (p, _) = twomesh.fixed(False)
    x, t, (z, _) = twomesh.fixed(True)
    assert np.array_equal(x,bx) and np.array_equal(t,bt)
    return bx, bt, np.stack([p,z],axis=2)


def forcing(F, coeff, a, b):
    """Return weighted samples b and adjoint source ell in the stress metric."""
    i,j = np.divmod(np.arange(a,b), F.nt)
    hx, ht = F.hx[i], F.ht[j]
    c = coeff[i,j]
    def basis(h):
        t = np.stack(F.c1)[None]/h[:,None,None,None]**np.arange(3)[None,:,None,None]
        t[:,:,[1,3]] *= h[:,None,None,None]
        return t
    u,v = basis(hx), basis(ht)
    def jet(k,l):
        return u[:,k].swapaxes(-1,-2)[:,None]@c@v[:,l,None]
    px,zx = jet(1,0).transpose(1,0,2,3)
    pt,zt = jet(0,1).transpose(1,0,2,3)
    lp = (jet(2,0)+jet(0,2))[:,0]
    r = np.exp(F.bx[i,None]+hx[:,None]*F.g)[:,:,None]
    W = np.sqrt(hx[:,None,None]*ht[:,None,None]*F.w[:,None]*F.w/2)
    s = W*lp/(np.sqrt(F.kap)*r*r)
    data = [(np.zeros_like(lp),-LAM/4*s*pt,LAM/4*s*px),
            (W/r*(pt*zx-px*zt),-s*zt,s*zx)]
    return np.stack(data,axis=-1).transpose(1,0,2,3,4).reshape(b-a,-1,2)


def outwards(bx,bt,c):
    from types import SimpleNamespace
    F = SimpleNamespace(bx=bx,bt=bt,hx=np.diff(bx),ht=np.diff(bt),nt=len(bt)-1,
                        kap=KAP,q=11)
    g,w = np.polynomial.legendre.leggauss(F.q)
    F.g,F.w = (1+g)/2,w/2
    F.c1 = fem.local1(7,F.g)[0]
    n = len(F.hx)*F.nt
    D = [np.sum(abs(forcing(F,c,i,min(i+256,n)))**2,axis=1) for i in range(0,n,256)]
    sq = np.concatenate(D).reshape(-1,F.nt,2).sum(1)
    for r in (1,20,60,100,160,250,350,500,750,1000,1600,3000):
        k = np.searchsorted(bx,np.log(r))
        print('%4d %4d %.5g %.5g'%(r,k,*np.sqrt(sq[k:].sum(0))))


def solve(base, out, bx, bt, c, radius, adj, refine):
    start = time.monotonic()
    edge = np.searchsorted(bx,np.log(radius))
    assert 1 <= edge < len(bx)
    C = flow.Base(base,R=160000,lam=LAM)
    F = fem.Fem(C,bx[:edge+1],bt,'o',KAP,p=7,adj=adj,chunk=64)
    mu = (-2j if adj else 2j)*OMEGA
    print('mesh', F.nx,F.nt,'R',np.exp(F.bx[-1]),'adjoint',adj,'N',F.N,flush=True)
    F.factor(mu)
    def rhs(a,b):
        return forcing(F,c,a,b)[:,:,int(adj),None]
    Y = np.concatenate(F.lsq(mu,rhs,1,refine=refine,verbose=True))
    u = np.zeros(F.N+1,complex)
    u[F.gm] = Y[:,:,0]
    assert u[-1] == 0 and np.array_equal(u[F.gm],Y[:,:,0])
    if out:
        np.savez(out, x=u, bx=F.bx, bt=F.bt, kap=KAP, adj=adj, p=7)
    import modefields
    Z = modefields.Fields(F)
    stress = []
    v2 = m2 = 0.
    value = 0j
    for a,b in F.els:
        V,B,_,A,*_ = Z.block(a,b).values(Y[a:b],adj)
        r,l = forcing(F,c,a,b).transpose(2,0,1)
        res = (A+mu*B)[:,:,0]-(l if adj else r)
        stress.append(np.sum(abs(res)**2,axis=1))
        value += np.vdot(V[:,:,0],r) if adj else np.vdot(l,V[:,:,0])
        v2 += np.linalg.norm(V)**2
        m2 += np.linalg.norm(V[:,F.q**2:])**2/KAP
    sums = np.concatenate(stress).reshape(F.nx,F.nt).sum(1)
    print('interior residual',np.sqrt(sums.sum()),'V',v2**.5,'mass',m2**.5)
    print('pairing',value,'scaled',LAM*value/(.01336003+.00066265j))
    bins = [1,4,12,30,60,100,200,350,600,1000,1e9]
    r = np.exp(F.bx[:-1])
    for l,h in zip(bins,bins[1:]):
        s = (r>=l)&(r<h)
        if s.any():
            print('r %5g res %.5g peak %.4g'%(l,np.sqrt(sums[s].sum()),r[s][sums[s].argmax()]))
    print('peak GiB',resource.getrusage(0).ru_maxrss/2**20,'seconds',time.monotonic()-start)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--tail',action='store_true')
    p.add_argument('--base',default='runs/base_spline.npz')
    p.add_argument('--out')
    p.add_argument('--adj',action='store_true')
    p.add_argument('--radius',type=float,default=750.)
    p.add_argument('--refine',type=int,default=1)
    args = p.parse_args()
    bx,bt,c = fixed()
    if args.tail:
        outwards(bx,bt,c)
    else:
        solve(args.base,args.out,bx,bt,c,args.radius,args.adj,args.refine)
