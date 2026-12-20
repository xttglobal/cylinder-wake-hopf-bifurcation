"""Ball Bernstein nets on a common refinement of the stored flow files.
python3 tools/patches.py STORED.npz [control]    (23.465 r |w-w_ref| vs D)
Only the spline difference is needed, since the explicit lift cancels.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import ctypes as C
import sys,time,resource
import numpy as np
import ball as bl
from ball import B,LD
import flowb,tube
_extract=bl.lib('extract',['-O3','-ffp-contract=off']).restrict1
_extract.restype=C.c_int
_extract.argtypes=[C.c_int]*3+[C.c_void_p]*6

def power(x,n):
    v=1
    for _ in range(n):v=v*x
    return v

def norm(x,y): return np.sqrt(x*x+y*y+1e-280)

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

def match(G,control=False,limit=None,design=None,extended=False):
    start=time.time()
    F=flowb.Flow();D=tube.Tube(extended)
    need=np.zeros_like(D.d)
    assert F.lam==G.lam==23.465 and 1<=len(G.u)<=10
    # The next larger mesh line is strictly beyond log(6400).
    last=8.8125
    assert bl.expb(B(LD(last))).lo()>6400
    # Additional dyadic xi and t breaks reduce the overestimate at D jumps.
    # Two nearby dyadic lines leave only a narrow strip exposed to the
    # smaller of two neighbouring bounds. Their location need not be
    # certified: the actual overlap test below uses interval angles.
    t0=np.rint(D.y*G.nth/np.pi*2**20)/2**20
    x,t=grid([F,G],last,D.x,np.r_[t0-2**-20,t0+2**-20])
    assert x[0]==t[0]==0 and t[-1]==G.nth and x[-1]==last
    Y=B(t)*bl.PI/LD(G.nth)
    y0,y1=Y.lo()[:-1],Y.hi()[1:]
    j0=np.searchsorted(D.y,y0,side='left')-1
    j1=np.searchsorted(D.y,y1,side='right')-1
    assert j0.min()>=0 and j1.max()<D.d.shape[1]
    # C[0] is the exact stored centre. Enlarge for both decimal and
    # binary64 conventions for the centre in the Taylor parameter.
    tmax=LD(.02500000000001)
    ref=Nets(F,x,t);approx=[Nets(G,x,t,k) for k in range(len(G.u))]
    print('reference',F.hash,'candidate',G.hash,'tube',D.pin,flush=True)
    print('orders',len(approx),'grid',len(x)-1,len(t)-1,'control',control,flush=True)
    worst=(0.,); nbad=0
    for e,(a,b) in enumerate(zip(x[:-1],x[1:])):
        if limit is not None and e>=limit:break
        # Exact dyadic xi. Approaching a shared side within either cell
        # gives the bound on its closure by continuity.
        spans=(D.x[:-1]<b)&(D.x[1:]>a)
        assert spans.sum()==1
        d=D.d[spans][0]
        allowed=np.array([d[j:k+1].min() for j,k in zip(j0,j1)])
        delta=approx[0].pieces(e)
        if control:delta=delta*LD(1.25)
        diff=delta-ref.pieces(e)
        deriv=jet(diff,a,b,t,G.nth)
        def vel(z):
            return norm(z[1,0].a().max((0,2)),z[0,1].a().max((0,2)))
        v=vel(deriv)
        for k in range(1,len(approx)):
            v+=float(power(tmax,k))*vel(approx[k].jet(e))
        if design is not None:
            i=int(np.flatnonzero(spans)[0])
            bound=v*F.lam*(1+1e-10)
            # Update every angular tube rectangle touching this patch.
            np.maximum.at(need[i],j0,bound)
            np.maximum.at(need[i],j1,bound)
            assert np.all(j1<=j0+1)
        ratio=(v*F.lam/allowed)*(1+1e-10)
        assert np.isfinite(ratio).all()
        j=int(ratio.argmax());worst=max(worst,(float(ratio[j]),e,j,float(a),float(y0[j])))
        nbad+=int((ratio>1).sum())
        if control and nbad:break
    print('worst',worst,'failures',nbad,'elapsed %.1fs'%(time.time()-start),
          'peak %.3f GiB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20),flush=True)
    if limit is not None:return
    if design is not None:
        assert not control and not extended
        data=np.maximum(D.d,np.ceil((need*1.04+.0002)*65536)/65536)
        np.savez(design,x=D.x,y=D.y,d=data)
        print('DESIGN ONLY',design,'changed',np.sum(data>D.d))
        return
    if nbad:raise SystemExit('OUTSIDE or unproved')
    assert not control
    assert not extended or worst[0] < .96283599999
    print('INSIDE for all lambda in I')
if __name__=='__main__':
    match(flowb.Flow(sys.argv[1]),'control' in sys.argv[2:],design=next((z[7:] for z in sys.argv[2:] if z.startswith('design=')),None),extended='extended' in sys.argv[2:])
