if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import ctypes as C
import sys,time,resource
import numpy as np
import ball as bl
from ball import B,LD
_extract=bl.lib('extract',['-O3','-ffp-contract=off']).restrict1
_extract.restype=C.c_int
_extract.argtypes=[C.c_int]*3+[C.c_void_p]*6

def restrict(K,p,x,c):
    """Bernstein coefficients on each [x_j,x_{j+1}], from exact knots and coeffs."""
    K,x,c=(np.ascontiguousarray(v,dtype=t) for v,t in ((K,float),(x,float),(c,LD)))
    n=len(x)-1
    assert len(K)==len(c)+p+1 and np.all(np.isfinite(c)) and np.abs(c).max() < 1e100
    span=np.searchsorted(K,x[:-1],side='right').astype(np.int64)-1
    out=np.empty((n,p+1),LD); scale=np.empty(n)
    assert _extract(p,n,len(c),*[v.ctypes.data for v in (span,K,x,c,out,scale)])==0
    return B(out,(10*(p+1)*2.**-64*scale+1e-300)[:,None])

def active(F,xlast):
    # Row i has support [tx_i, tx_{i+p+1}].
    return np.searchsorted(F.tx[:F.nx],xlast,side='left')

def grid(flows,xlast,extra_x=(),extra_t=()):
    nth=flows[0].nth
    assert all(f.nth==nth and f.p==12 and f.bx[-1]>=xlast for f in flows)
    x=np.unique(np.concatenate([f.bx for f in flows]+[np.asarray(extra_x),[xlast]]))
    ts=[f.ms[j] for f in flows for j in set(f.lev[:active(f,xlast)])]
    t=np.unique(np.concatenate(ts+[np.asarray(extra_t)]))
    return x[(x>=0)&(x<=xlast)],t[(t>=0)&(t<=nth)]

class Nets:
    """Only a moving window of p+1 angular rows is retained. X extraction
    is periodic in the basis index modulo p+1 because all active B-splines
    have distinct residues within each span."""
    def __init__(s,F,x,t,k=0):
        s.F,s.x,s.t,s.k=F,x,t,k
        p=F.p; s.P=p+1
        s.j=np.searchsorted(F.tx,x[:-1],side='right')-1
        ids=s.j[:,None]-p+np.arange(p+1)
        cols=[restrict(F.tx,p,x,(np.arange(F.nx)%(p+1)==i).astype(LD)) for i in range(p+1)]
        A=bl.stack(cols,1)
        s.X=A[np.arange(len(ids))[:,None],ids%(p+1)].tr(0,2,1)
        s.cache={}
    def row(s,i):
        if i not in s.cache:
            s.cache[i]=restrict(s.F.K[s.F.lev[i]],s.F.p,s.t,s.F.u[s.k][i])
        return s.cache[i]
    def pieces(s,e):
        j=s.j[e]; i=j-s.P+1
        for h in list(s.cache):
            if h<i:del s.cache[h]
        rows=bl.stack([s.row(h) for h in range(i,j+1)])
        return bl.mul(s.X[e],rows.re(s.P,-1)).re(s.P,len(s.t)-1,s.P)
    def jet(s,e,order=1):
        return jet(s.pieces(e),s.x[e],s.x[e+1],s.t,s.F.nth,order)

def jet(net,a,b,t,nth,order=1):
    """Bounds in the Bernstein basis, axes (xi coefficient, angle span, angle coefficient)."""
    dx=(B(LD(b))-LD(a)).inv()
    dt=((B(t[1:])-B(t[:-1]))*bl.PI/LD(nth)).inv()[None,:,None]
    out={(0,0):net}
    for m in range(order+1):
        if m:
            v=out[m-1,0];out[m,0]=(v[1:]-v[:-1])*LD(v.shape[0]-1)*dx
        for l in range(1,order+1-m):
            v=out[m,l-1];out[m,l]=(v[:,:,1:]-v[:,:,:-1])*LD(v.shape[2]-1)*dt
    return out

