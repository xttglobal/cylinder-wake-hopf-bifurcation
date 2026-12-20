"""Certified upper bounds for the two constant-source dual norms on the
whole tube. See Section 11. Only the two pinned data files are read.
  python3 tools/dual.py [trace] [extended] [cut=1800] [control]
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import math,resource,sys,time
import numpy as np
import gmpy2
import ball as bl
from ball import B,LD,PI,mul,cat,stack,ld
from patches import restrict
import flowb,tube
Q=gmpy2.mpfr
N=128
P=12
CUT=1800 if __name__=='__main__' and 'cut=1800' in sys.argv[1:] else 1600
L=ld(gmpy2.log(Q(CUT)))
U=ld(Q('23.49'))
COLLAR=__name__=='__main__' and 'collar' in sys.argv[1:]
C0=LD(.6953125)
def zero(*s):return B(np.zeros(s,LD))
def quadrature(a):
    x,w,_=bl.gauss(24)
    h=a[1:]-a[:-1]
    assert h.lo().min()>0
    return a[:-1,None]+h[:,None]*x,h[:,None]*w
def basis(n):
    x=bl.gauss(24)[0]
    v=[zero(*x.shape)+LD(1)]
    for _ in range(n):
        v=[v[0]*(LD(1)-x)]+[a*x+b*(LD(1)-x) for a,b in zip(v,v[1:])]+[v[-1]*x]
    return stack(v,0)
def blocks(A,B0):
    # A^T B0 in chunks so every elementary positive sum stays short.
    parts=[mul(A[j:j+512].T,B0[j:j+512]) for j in range(0,A.shape[0],512)]
    return stack(parts).sum(0)
def addrad(A,r):return B(A.m,(A.r+r)*(1+1e-12))
def trig(y):
    sn=[zero(*y.shape),bl.fun(gmpy2.sin,y,1.)]
    cs=[zero(*y.shape)+LD(1),bl.fun(gmpy2.cos,y,1.)]
    for n in range(2,N+1):
        a,b=n//2,(n+1)//2
        sn.append(sn[a]*cs[b]+cs[a]*sn[b])
        cs.append(cs[a]*cs[b]-sn[a]*sn[b])
    return stack(sn,1),stack(cs,1)
def angles(F,n):
    t=np.unique(np.concatenate([F.ms[i] for i in set(F.lev[:n])]+[np.linspace(0,F.nth,129)]))
    assert t[0]==0 and t[-1]==F.nth
    dt=B(t[1:])-B(t[:-1]); scale=PI/LD(F.nth)
    assert (dt*scale).hi().max()<.03125
    u,w=quadrature(B(t))
    y=(u*scale).re(-1);w=(w*scale*LD(2)).re(-1)
    # Exact local Bernstein expansion of each angular coefficient.
    a=stack([restrict(F.K[F.lev[i]],P,t,F.u[0][i]) for i in range(n)])
    b=(a[:,:,1:]-a[:,:,:-1])*LD(P)/(dt*scale)[None,:,None]
    assert a.a().max()<2 and b.a().max()<200
    V=mul(a.re(-1,P+1),basis(P)).re(n,-1).T
    D=mul(b.re(-1,P),basis(P-1)).re(n,-1).T
    S,C=trig(y)
    s,c=S[:,1:2],C[:,1:2]
    # H1=cos(y) S_x - sin(y) S_y + 2 x exp(-x) sin(2y)
    # H2=sin(y) S_x + cos(y) S_y - exp(-x)(1+2x cos(2y)).
    z=zero(len(y.m),1)
    for H,A in [(cat([c*V,-s*D,z,S[:,2:3]],1),S[:,1:]),
                (cat([s*V,c*D,C[:,:1],-C[:,2:3]],1),C)]:
        A=A/PI.sqrt()
        if A.shape[1]==N+1:A.put((slice(None),0),A[:,0]/B(LD(2)).sqrt())
        G=blocks(H,H*w[:,None])
        M=blocks(H,A*w[:,None])
        yield addrad(G,1e-22),addrad(M,1e-22)
def radial(F,n):
    q=F.bx[F.bx<L.lo()]
    assert F.bx[len(q)]>L.hi() and q[0]==0
    a=np.linspace(q,np.r_[q[1:],float(L.m)],4,endpoint=False).T.ravel()
    if COLLAR:a=np.unique(np.r_[a,float(C0)])
    xb=cat([B(a),L.re(1)])
    assert (xb[1:]-xb[:-1]).hi().max()<.03125
    x,w=quadrature(xb)
    x=cat([x.re(-1),L.re(1)])
    j=np.searchsorted(F.tx,x.m.astype(float))-1
    assert (F.tx[j]<=x.lo()).all() and (x.hi()<=F.tx[j+1]).all() and j.max()<n and j.min()>=P
    X=zero(x.shape[0],2*n+2)
    U0,U1=bl.basis(F.tx,P,j,x.re(-1,1),2)
    for k,v in enumerate([U1,U0]):
        X.put((np.arange(x.shape[0])[:,None],k*n+j[:,None]-P+np.arange(P+1)),v[:,0])
    E=bl.expb(-x)
    X.put((slice(None),-2),-E)
    X.put((slice(None),-1),E*x*LD(2))
    return X,x[:-1],w.re(-1)
def sum0(Y):
    return stack([Y[i:i+256].sum(0) for i in range(0,Y.shape[0],256)]).sum(0)
def kernel(x):
    # exp(-j*x), exp(j*(x-L)), via repeated multiplication.
    def powers(t):
        v=[zero(*x.shape)+LD(1),bl.expb(t)]
        for j in range(2,N+2):v.append(v[j//2]*v[(j+1)//2])
        return stack(v,1)
    a=powers(-x); b=powers(x-L)
    K=-(b[:,1:]*LD(.5))
    K.put((slice(None),0),-b[:,1])
    K.put((slice(None),1),K[:,1]-LD(.5))
    e=np.maximum(1,np.arange(N+1)-1)
    ext=B(LD(.125))/B(e);ext.m[:2]=0;ext.r[:2]=0
    fac=bl.expb(-L*e)*LD(.25)/B(e)
    return K,cat([a[:,:1],a[:,:N]],1),ext,fac
def perturbation(T):
    dx=B(T.x[1:])-B(T.x[:-1]);dy=B(T.y[1:])-B(T.y[:-1])
    d2=B(T.d)*B(T.d)
    b=(d2*dy[None,:]).sum(1)*LD(2)
    i=int(np.searchsorted(T.x,L.lo())-1);assert 0<=i and T.x[i+1]>L.hi()
    assert T.x[0]<=0 and T.y[0]<=0 and T.y[-1]>PI.hi()
    # Overintegrate through the right edge of the last interval.
    area=(dx[:i+1]*b[:i+1]).sum(0)
    # Largest squared kernel norm, at mode 1, <= L/4+5/16.
    return (area.sqrt()+(b[i]*(L*LD(.25)+LD(.3125))).sqrt())*U/LD(23.465)
def evaluate(control=False,trace=False,extended=False):
    start=time.time()
    F=flowb.Flow()
    n=int(np.searchsorted(F.tx,L.hi()))
    assert F.p==P and F.lam==23.465 and np.diff(F.bx).min()>.04
    X,x,w=radial(F,n)
    K,Z,ext,fac=kernel(x)
    T=tube.Tube(extended)
    pd=perturbation(T)
    print('cut',CUT,'reference',F.hash,'tube',T.pin,'modes',N,'perturbation <=',pd.hi(),flush=True)
    bounds=[]
    for h,(G,M) in enumerate(angles(F,n)):
        j=1-h;z,wK,outer,zouter=Z[:,j:],K[:,j:],ext[j:],fac[j:]
        sq=(mul(X,G)*X).sum(1)
        H=mul(X,M); A=H[-1];H=H[:-1]
        def integrate(q):return addrad(sum0(q*(w[:,None] if len(q.shape)==2 else w)),1e-10)
        B0=integrate(sq[:-1]);B1=sq[-1]
        C=H+wK*A[None,:]
        lo=integrate(C*C)+outer*A*A
        proj=integrate(C*z)+zouter*A
        weight=LD(2)*np.maximum(0,np.arange(j,N+1)-1)
        assert np.max(proj.a()*weight)<1e8
        cn=lo-proj*proj*weight
        low=cn.sum(0)
        tail=B0-integrate(H*H).sum(0)
        edge=B1-(A*A).sum(0)
        assert tail.lo()>0 and edge.lo()>0
        remainder=tail.sqrt()+(edge*(B(LD(.125))/LD(N)+B(LD(.125))/LD(N+2))).sqrt()
        base=(low+remainder*remainder).sqrt()*U
        full=base+pd
        lower=low.sqrt()*ld(Q('23.44'))-pd
        assert lower.lo()>[32.,316.][h]
        print('e%d'% (h+1),'reference <=',base.hi(),'including tube >=',lower.lo(),'and <=',full.hi(),
              'bulk^2',B0.hi(),'circle^2',B1.hi(),'low^2',low.hi(),'tail^2',(remainder*remainder).hi(),flush=True)
        bounds.append(float(full.hi()))
        if COLLAR:
            # Projection onto the complement of tests supported off the lift.
            # On the outer half-line only the decaying mode survives.
            assert CUT==1800 and C0>ld(gmpy2.log(Q(2))).hi()
            nn=np.arange(j,N+1)
            nn1=np.maximum(1,nn-1)
            first=int(np.searchsorted(x.m,C0))
            assert x[:first].hi().max()<C0<x[first:].lo().min() and first%24==0
            Y=C-z*(proj*weight)[None,:]
            y=Y[:first]
            inside=addrad(sum0(y*y*w[:first,None]),1.e-10)
            v=bl.expb(-x[first:]+C0)
            powers=[zero(*v.shape)+LD(1),v]
            for k in range(2,N):
                powers.append(powers[k//2]*powers[(k+1)//2])
            decay=stack(powers,1)[:,nn1]
            tailamp=addrad(sum0(Y[first:]*decay*w[first:,None]),1.e-10)
            outeramp=A-proj*weight*zouter*nn1*LD(8)
            term=tailamp+bl.expb((-L+C0)*nn1)*outeramp*LD(.25)/B(nn1)
            local=((inside+term*term*weight).sum(0)+remainder*remainder).sqrt()*U+pd
            print('collar projection e%d <='%(h+1),local.hi(),flush=True)
            bounds.append(float(local.hi()))
        if trace or (COLLAR and h==0):
            # Components in the radial span of the velocity trace on R1.
            # For n>=2 each mode uses two disjoint exponentials, x<L and x>L.
            ii=integrate((C-z*(proj*weight)[None,:])*(wK*LD(-2)))
            nn=np.arange(j,N+1)
            extamp=A-proj*weight*zouter*np.maximum(1,nn-1)*LD(8)
            hn=ii*ii*(2*(nn+1))*LD(1.00000000001)+extamp*extamp*outer
            # Compress the two trace exponentials to the annihilator
            # complement. Their squared Gram matrix loses <= 5/R^2.
            hn=hn*LD(1.000002)
            hn.put(slice(0,2-j),cn[:2-j])
            if COLLAR:
                # E1, sine mode one. Bound the two polar components directly.
                assert j==1
                d=integrate(C[:,0]*wK[:,0])
                v=integrate(C[:,0]*(wK[:,0]+LD(1)))
                amp=max((d*U/PI.sqrt()).a(),(v*U/PI.sqrt()).a())
                rest=(hn[1:].sum(0)+remainder*remainder).sqrt()*U+pd
                print('e1 first trace amplitude <=',amp,'remaining projection <=',rest.hi(),flush=True)
                assert amp<18.999 and rest.hi()<1.999
                continue
            tr=(hn.sum(0)+remainder*remainder).sqrt()*U+pd
            print('trace projection e%d <='%(h+1),tr.hi(),flush=True)
            bounds.append(float(tr.hi()))
    target=[30.,300.] if control else [33.24,324.9]
    if trace:target=[30.,27.,300.,90.] if control else [33.24,28.5,324.9,104.]
    if CUT==1800 and not control:target=[33.31,28.47,333.22,108.78] if trace else [33.31,333.22]
    if COLLAR:
        assert extended and not trace
        target=[33.31,7.,333.22,50.] if control else [33.31,14.,333.22,100.2]
        if control:assert bounds[1]>target[1] and bounds[3]>target[3]
    print('target',target,'wall %.1f s, %.3f GiB'%(time.time()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
    if not np.all(np.array(bounds)*1.00000000001<target):raise SystemExit('REJECTED')
    print('PASS')
if __name__=='__main__':evaluate('control' in sys.argv[1:],'trace' in sys.argv[1:],'extended' in sys.argv[1:])
