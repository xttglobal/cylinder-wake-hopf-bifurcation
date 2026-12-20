"""Radial B-spline and angular Bernstein hulls for the reference derivatives.
Only mixed orders required by the order-seven interpolation test are built.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np
import ball as bl
from ball import B,LD
from patches import restrict

def differentiate(D,K,p,m):
    # Derivative of order m+1 from the order m coefficients.
    i=np.arange(D.shape[0]-1)
    span=B(K[i+p+1])-B(K[i+m+1])
    assert span.lo().min()>0
    scale=span.inv()*LD(p-m)
    if len(D.shape)>1:scale=scale[:,None,None]
    return (D[1:]-D[:-1])*scale

def controls(K,p,u,A):
    z=restrict(K,p,u,A.m)
    span=np.searchsorted(K,u[:-1],side='right')-1
    rad=A.r[span[:,None]-p+np.arange(p+1)].max(1)
    # Each Bernstein coefficient is convex in the p+1 active inputs.
    return B(z.m,(z.r+rad[:,None])*(1+1e-12))

def table(F):
    assert F.p==12 and len(F.u)==1
    p=F.p
    # This exact knot extends strictly past all requested Xi cells,
    # including the padding of Rig.sup at log 6400.
    e=int(np.searchsorted(F.bx,8.8125))
    assert e<len(F.bx) and bl.expb(B(LD(F.bx[e])-LD(1e-6))).lo()>6400
    n=e+p
    u=np.unique(np.concatenate([F.ms[j] for j in set(F.lev[:n])]))
    rows=[B(v) for v in F.u[0][:n]]
    K=[F.K[k] for k in F.lev[:n]]
    out={};angular=LD(F.nth)*bl.PI.inv()
    for l in range(10):
        if l<=2 or l>=7:
            D=bl.stack([controls(knots[l:len(knots)-l],p-l,u,v)
                        for knots,v in zip(K,rows)])
            for m in range(10-l):
                if max(m,l)>=7:
                    a=D.a().max(-1)
                    out[m,l]=np.stack([a[i:i+p-m+1].max(0) for i in range(e)])
                    assert np.isfinite(out[m,l]).all()
                if m<9-l:D=differentiate(D,F.tx,p,m)
        if l<9:rows=[differentiate(v,knots,p,l)*angular for knots,v in zip(K,rows)]
    return u,out
if __name__=='__main__':
    import flowb,resource,time,sys
    t=time.time()
    F=flowb.anchor(int(sys.argv[1])) if sys.argv[1:] else flowb.Flow()
    u,D=table(F)
    print(F.hash,len(u)-1,len(D),'peak MiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,
          'seconds',round(time.time()-t,2))
    print(sorted((k,float(a.max())) for k,a in D.items()))
