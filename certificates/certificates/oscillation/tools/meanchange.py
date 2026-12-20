"""Localized mode change in the dual of the Dirichlet energy, for Section 15."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
from fractions import Fraction as Q
import resource
import time

from gmpy2 import mpq
import numpy as np

import cert2
import fem
import meantrace
import patchcheck
import twomesh
from pairing import s0, S, t, lam
from localize import H0, orders, modulus
from patchbound import iv, up, sqrt

ds = max(lam-Q('23.463916'),Q('23.464021')-lam)/H0
assert abs(s0)+ds<S

def run(side,sample):
    start=time.monotonic()
    adj=side=='Z'
    ax,at,(old,oldmag)=twomesh.fixed(adj)
    bx,bt,(other,othermag)=twomesh.fixed(not adj)
    assert np.array_equal(ax,bx) and np.array_equal(at,bt)
    path,pat='runs/sharp'+side,'runs/patch'+side
    f,y,_,sha,grid=patchcheck.load(path,pat,adj)
    del _
    with np.load(pat+'_data.npz') as c:
        corrected=patchcheck.digest(y)
        assert str(c['corrected'])==corrected
        assert sha==c['sha'] and grid==c['grid']
    with np.load(path+'_data.npz') as d:
        assert d['grid']==grid and d['sha']==sha
        scale=complex(d['scale'])
    new=np.zeros((3,f.nx,f.nt,10,10),complex)
    new[0]=y[f.gm[:,:100]].reshape(f.nx,f.nt,10,10)
    del y
    # The two degree-one jet coefficients enter the movement terms.
    g=twomesh.number(f.bx,f.bt)
    with np.load(path+'_data.npz') as d:
        v=[up(a)+up(b) for a,b in zip(d['vv'],d['dv'])]
    # All six were digest-checked in patchcheck.load. Use their local streams.
    for i,k in enumerate(('10','01','20'),1):
        with np.load(path+'_'+k+'.npz') as d:
            a=d['x'][g.gm[:,:64]].reshape(g.nx,g.nt,8,8)
        if i<3:
            new[i,:,:,:8,:8]=a
        else:
            second=a
    del g
    x,theta=np.union1d(ax,f.bx),np.union1d(at,f.bt)
    end=min(len(x)-1,1+np.searchsorted(x,7.38))
    x=x[:end+1]
    print('shape',end,len(theta)-1,flush=True)
    z,w,rq=cert2.quad(17)
    assert rq<1e-8
    nodes=tuple(mpq(float(a)) for a in z)
    def tables(a,b,d):
        return twomesh.moments(a,b,nodes,cert2.shapes(d)[0])
    ia,rx=tables(ax,x,7)
    ja,rt=tables(at,theta,7)
    ib,sx=tables(f.bx,x,9)
    jb,st=tables(f.bt,theta,9)
    print('setup',time.monotonic()-start,flush=True)
    def cast(f,i,j):
        return f[i[:,None],j[None,:]]
    wt=np.diff(theta)[:,None,None]*np.outer(w,w)
    prices=np.zeros((3,end))
    controls=np.zeros(end)
    squares=np.zeros_like(prices)
    def block(i,j):
        W=np.diff(x)[i:j,None,None,None]*wt
        ir=np.array([float(iv.exp(-iv.mpf(float(a))).b) for a in x[i:j]])
        def features(R,T,c,m,grad):
            def diff(a,b):
                r=R[i:j,None,a]
                q=T[:,b].swapaxes(-1,-2)
                return r@c@q,abs(r)@m@abs(q)
            u,mu=diff(1,0)
            v,mv=diff(0,1)
            if not grad:
                return (u,v),(mu,mv)
            a,ma=diff(1,1)
            b,mb=diff(0,2)
            d,md=diff(2,0)
            return (2*(a-v),b+2*u-d),(2*(ma+mv),mb+2*mu+md)
        def portable(a,m,grad):
            return features(rx,rt,cast(a,ia[i:j],ja),cast(m,ia[i:j],ja),grad)
        def norm2(q,d):
            return sum((abs(a)+1e-12*b+1e-150)**2 for a,b in zip(q,d))
        def integrate(q):
            return np.sum(W*q,axis=(-2,-1))
        r,m=portable(old,oldmag,adj)
        f2=norm2(*portable(other,othermag,not adj))
        factor=ir[:,None]*np.sqrt(integrate(f2))
        def price(q,d,k=None):
            g2=norm2(q,d)
            if k is not None:
                squares[k,i:j]=ir**4*np.sum(integrate(f2*g2),axis=1)
            return np.sum(factor*np.sqrt(integrate(g2)),axis=1)
        u=cast(new[0],ib[i:j],jb)
        b=cast(new[1],ib[i:j],jb)
        h=cast(second,ib[i:j],jb)
        s=float(s0)
        c=u.copy()
        c[:,:,:8,:8]+=s*(b[:,:,:8,:8]+s*h)
        e=abs(u)+abs(s)*abs(b)
        e[:,:,:8,:8]+=s*s*abs(h)
        a,ma=features(sx,st,c,e,adj)
        d=[y+abs(scale)*z for y,z in zip(m,ma)]
        prices[0,i:j]=price([y-scale*z for y,z in zip(r,a)],d,0)
        controls[i:j]=price([y-1j*scale*z for y,z in zip(r,a)],d)
        for k in (1,2):
            p=b if k==1 else cast(new[2],ib[i:j],jb)
            prices[k,i:j]=price(*features(sx,st,p,abs(p),adj),k=k)
    completed=0
    for i in range(0,end,12):
        assert i==completed
        stop=min(i+12,end)
        block(i,stop)
        completed=stop
        if sample and i>=48:
            break
    print('elapsed',time.monotonic()-start,'peak KiB',resource.getrusage(0).ru_maxrss,flush=True)
    def assess(p):
        a=meantrace.schur(x,np.sqrt(p),9)
        return a*sqrt(up(p.sum()))
    def residual():
        return modulus(scale)*(2*S*ds*v[3]+S*t*v[4]+t*t*v[5])
    summary=[assess(p) for p in prices]
    c=assess(controls)
    total=summary[0]+modulus(scale)*(ds*summary[1]+t*summary[2])
    print('parts',*map(float,summary),'combined',float(total),'higher V',float(residual()),'control',float(c))
    mixed=[sqrt(up(p.sum())*sqrt(up(s.sum()))) for p,s in zip(prices,squares)]
    local=mixed[0]+modulus(scale)*(ds*mixed[1]+t*mixed[2])
    print('L4 dual',*map(float,mixed),'combined',float(local))
    if not sample:
        # The central part does not shrink when restricting the bracket.
        c0,l0=('2.169e-7','1.195e-7') if side=='U' else ('6.297e-7','2.342e-7')
        assert summary[0]<Q(c0) and mixed[0]<Q(l0)
    return total,residual(),c,local,completed,end,sha,corrected

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('side',choices=('U','Z'))
    p.add_argument('--sample',action='store_true')
    a=p.parse_args()
    total,rest,c,local,completed,end,sha,corrected=run(a.side,a.sample)
    if not a.sample:
        assert c>Q('.026')
        if a.side=='U':
            assert total<Q('9.643e-7') and rest<Q('1.62e-8') and local<Q('6.038e-7')
        else:
            assert total<Q('9.311e-7') and rest<Q('1.27e-8') and local<Q('3.470e-7')
        assert completed==end
        print('COMPLETE',a.side,completed,end,sha,corrected)
    else:
        print('SAMPLE',a.side,completed,end,sha,corrected)
