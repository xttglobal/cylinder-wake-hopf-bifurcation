"""Legendre surrogates and uniform errors on a FEM mesh from the common file.
Exact affine changes on every intersection of a spline and a FEM cell.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys,time,math,functools,resource
import numpy as np
from gmpy2 import mpq
from polyres import Cell, H, Poly, l1
import shared, rig

def fields(c,mode=False):
    X,S,C,E,M,M2=c.X,c.S,c.C,c.E,c.M,c.M2
    t=X*M*2
    px=c.px+(E-M+t)*S
    pt=c.pt+(E-M-t)*C
    lp=c.L+M*S*4
    if mode:
        l=[px*M2,pt*M2,lp*M2,px*M,pt*M]
        return [M,E]+[Poly(f.m[:,j:j+1],f.r) for j in (0,1) for f in l]
    q1=c.pxt-c.pt+2*t*C
    q2=c.ptt-c.pxx+2*c.px+(4*t-4*M)*S
    sn,cs=2*C*S,C*C-S*S
    return [u*M2 for u in (px,pt,lp,q1,q2)]+[M,E,M*S,M*C,
            E*E,px*px+pt*pt,lp,q1*cs-.5*q2*sn,q1*sn+.5*q2*cs]

@functools.lru_cache(8192)
def restrict(u,h,n,poly):
    """Columns are powers or Legendre polynomials at u+hX in the Legendre basis."""
    assert 0<h<=1 and abs(u)+h<=1
    A=np.zeros((n,n),object)
    A[0,0]=mpq(1)
    for i in range(n-1):
        for k in range(i+1):
            r=A[k,i]
            A[k,i+1]+=u*r
            x=h*r/(2*k+1)
            if k: A[k-1,i+1]+=k*x
            A[k+1,i+1]+=(k+1)*x
        if not poly and i:
            for k in range(i+2):
                A[k,i+1]=((2*i+1)*A[k,i+1]-i*A[k,i-1])/(i+1)
    return np.asarray(A,float)

def maps(l,r,a,b,n,d):
    # l,r: spline span. a,b: trial element. Coordinates are exact rationals.
    x,y=max(l,a),min(r,b)
    assert x<y
    P=restrict((x+y-l-r)/(r-l),(y-x)/(r-l),n,True)
    T=restrict((x+y-a-b)/(b-a),(y-x)/(b-a),d+1,False)
    V=np.zeros((n,d+1))
    V[:d+1]=T
    # The candidate is an L2 projection, which need not be rigorous.
    U=(float((y-x)/(b-a))*(1+2*np.arange(d+1))[:,None]*T.T)@(P[:d+1]/(1+2*np.arange(d+1))[:,None])
    return P,V,U

def intersections(a,b,n,d):
    i=j=0
    while i<len(a)-1 and j<len(b)-1:
        x,y=a[i+1],b[j+1]
        if min(x,y)>max(a[i],b[j]):
            yield i,j,maps(a[i],x,b[j],y,n,d)
        if x<=y:i+=1
        if y<=x:j+=1

def rat(u): return mpq(float(u))

def prepare(terms,n):
    # Truncate in local powers. The remainder is charged before projection.
    a=np.zeros((len(terms[0].m),len(terms),n,n))
    error=np.empty(a.shape[:2])
    for k,v in enumerate(terms):
        assert v.m.shape[1]==1
        m=v.m[:,0]
        x,t=min(n,m.shape[1]),min(n,m.shape[2])
        a[:,k,:x,:t]=m[:,:x,:t]
        loss=abs(m[:,n:]).astype(float).sum((1,2))+abs(m[:,:n,n:]).astype(float).sum((1,2))
        error[:,k]=(loss+v.r)*(1+1e-12)
    return a,error

def norm1(A):
    return np.sum(abs(A),axis=-2).max(axis=-1)

def surrogates(S,bx,bt,els=None,n=14,d=10,control=False,mode=False):
    assert 2<=d<n<=20
    assert bx[0]==bt[0]==0 and bt[-1]==np.pi
    assert (np.diff(bx)>1e-8).all() and (np.diff(bt)>1e-8).all()
    assert bx[-1]<=S.bx[167] and np.max(np.diff(S.bx))<.106
    x=list(map(rat,bx))
    t=[rat(v)*S.nth/rat(np.pi) for v in bt]
    nx,nt=len(x)-1,len(t)-1
    if mode:
        from copy import copy
        S=copy(S)
        S.u=S.u[:2]
    nf=12 if mode else 14
    A=np.zeros((nx,nt,nf,d+1,d+1))
    R=np.zeros((nx,nt,nf))
    seen=np.zeros((nx,nt),bool)
    # The mesh keeps all radial lines. Do not rely on float incidence.
    cache={}
    t0=time.time()
    for e,i,(P,V,U) in intersections(list(map(rat,S.bx)),x,n,d):
        if els is not None and i not in els: continue
        assert x[i]>=rat(S.bx[e]) and x[i+1]<=rat(S.bx[e+1])
        if e not in cache:
            cache.clear()
            c=Cell(S,e,.04 if mode else 0)
            assert max(c.ht)<.16
            ids=list(intersections(list(map(rat,c.knots)),t,n,d))
            cells=np.array([a for a,b,_ in ids])
            js=np.array([b for a,b,_ in ids])
            Q,Y,Z=[np.stack(x)[:,None] for x in zip(*(m for a,b,m in ids))]
            a,er=prepare(fields(c,mode),n)
            cache[e]=a[cells],er[cells],js,Q,Y,Z
        B,er,js,Q,Y,Z=cache[e]
        np.add.at(A[i],js,U@B@Z.swapaxes(-1,-2))
        if control:A[i,:,1,0,0]+=.01
        C=A[i,js]
        body=P@B@Q.swapaxes(-1,-2)
        trial=V@C@Y.swapaxes(-1,-2)
        diff=abs(body-trial).sum((-1,-2))
        mag=norm1(P)*norm1(Q)*abs(B).sum((-1,-2))+norm1(V)*norm1(Y)*abs(C).sum((-1,-2))
        err=(diff+er+1.5e-14*mag+1e-265)*(1+1e-10)
        np.maximum.at(R[i],js,err)
        assert not seen[i].any()
        seen[i,js]=True
        assert seen[i].all()
        if i%20==0 or els is not None:
            print('i%d e%d r %.6g t %.1fs tau'%(i,e,np.exp(bx[i]),time.time()-t0),
                  np.array2string(R[i].max(0),precision=2),flush=True)
    if els is None: assert seen.all()
    else: assert seen[els].all()
    assert np.isfinite(A).all() and np.isfinite(R).all()
    return A.transpose(2,0,1,3,4),R.transpose(2,0,1)

def compare(Fl,bx,bt,A,ta,els):
    # Numerical cross-check at interior points, including trigonometric signs.
    fr=np.array([.153,.63,.971])
    for i in els:
        x=bx[i]+np.diff(bx)[i]*fr
        t=(bt[:-1,None]+np.diff(bt)[:,None]*fr).ravel()
        P=Fl(x,t)
        y=np.concatenate((rig.ffields(P,x,t),rig.cfields(P,x,t)))
        z=rig.fval(A,x,t,bx,bt)
        tol=ta[:,i].repeat(len(fr),1)[:,None,:]
        print('direct i%d'%i,'max discrepancies',np.array2string(abs(y-z).max((1,2)),precision=2),
              'max beyond tau',np.array2string(np.maximum(abs(y-z)-tol,0).max((1,2)),precision=2))

def run(base,out=None,els=None,d=10,n=14,control=False,R=20000,**kw):
    import fem,flow
    S=shared.check(base)
    Fl=flow.Base(base,R=R)
    bx,bt=fem.grid(Fl,**kw)
    print('mesh',len(bx)-1,len(bt)-1,'end',np.exp(bx[-1]),flush=True)
    t=time.time()
    A,T=surrogates(S,bx,bt,els,n,d,control)
    print('tau',T.max((1,2)),'elapsed %.2fs peak %.3f GiB'%(time.time()-t,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
    if els is not None:
        compare(Fl,bx,bt,A,T,els)
        return
    assert out and not control
    with np.load(base) as f: sha=f['flow_sha256']
    for key,s in [('coef',slice(0,9)),('cell',slice(9,14))]:
        np.savez(out+'_'+key+'.npz',bx=bx,bt=bt,A=A[s],tau=T[s],d=d,flow_sha256=sha)

if __name__=='__main__':run(**eval('dict(%s)'%sys.argv[1]))
