"""Propose polynomial-in-angle adjoint and equilibrated flux coefficients.
The coefficients, including the flux-balance corrections, are dyadic choices.
No precision assumption on the generator is used by the check.
"""
import numpy as np,os,sys,resource,time
from fields import Grid,weight,kap,R1
from scan import Family
from powers import sample,evaluate,product
def primitive(g,u,div):
    # Project on the plain Legendre basis. The constant coefficient is
    # fixed by the shared edge unknowns, updated by the prefix recurrence.
    a=u.reshape(g.nx,g.ny,34,-1).copy()
    m=g.m
    P=np.polynomial.legendre.legvander(2*g.t-1,7)
    T=(P.T*g.w)*(2*np.arange(8)[:,None]+1)
    p=np.einsum('ai,bj,cxiyjz->xycabz',T,T,div.reshape(2,g.nx,m,g.ny,m,-1),optimize=True)
    for j in (0,1):
        k=16+9*j+5
        for i in reversed(range(g.nx)):
            r=a[i,:,k:k+4]
            if i+1<g.nx:r[:,1]=a[i+1,:,k]
            r[:,0]=r[:,1]+r[:,3]-r[:,2]-g.hx[i]*g.hy[:,None]*p[i,:,j,0,0]
    return a,p
def propose(X,Y,alpha,half,d,p,rows,den,cache=None):
    # Collocation only supplies powers for a trial. Use a few extra
    # nodes to approximate the low Taylor coefficients of the true load.
    g=Grid(X,Y,int(os.getenv('ORDER',6)))
    q0=alpha*np.sqrt(kap*R1);dq=half*np.sqrt(kap*R1)
    scale=weight(d,q0*np.sqrt(1+d/R1))[rows]/den
    m=p+3
    pts=np.cos(np.pi*np.arange(m+1)/m)
    V=np.linalg.inv(np.vander(pts,increasing=True))[:p+1]
    def fields(g):
        out=grad=None
        for r,t in enumerate(pts):
            a,b=sample(g,d,q0+t*dq,q0,rows)
            if out is None:
                out=np.zeros((p+1,)+a.shape);grad=np.zeros((p+1,)+b.shape)
            for l,v in enumerate(V[:,r]):
                out[l]+=v*a;grad[l]+=v*b
        g.drift=out[0,:2];g.f=out[0,2:];g.wind=g.drift*0
        return out,grad*scale
    A,F=fields(g);print('load',len(rows),'on',g.nx,g.ny,'order',g.m,flush=True)
    fam=None if cache is None else cache.get('fam')
    if fam is None:
        fam=Family(g,0,float(os.getenv('BE',25)))
        if cache is not None:cache['fam']=fam
    else:
        assert np.array_equal(g.drift,fam.G.drift) and np.array_equal(g.f,fam.G.f)
    Z=[];coef=[]
    for i in range(p+1):
        f=F[i].copy()
        for k in range(i):f-=product(A[i-k],Z[k])
        v,e,r=fam.columns((rows,f[:4],f[4:]))
        Z.append(evaluate(g,v))
        coef.append(v)
        print('mode',i,(np.sqrt(e.diagonal())+2.4*np.sqrt(abs(r.diagonal()))).round(4),flush=True)
    del fam,Z,A,F
    # More accurate quadrature for the flux primitive.
    g=Grid(X,Y,9);Z=[evaluate(g,v) for v in coef]
    # Accumulate div in place and retain only the two components.
    D=None
    for r,t in enumerate(pts):
        a,b=sample(g,d,q0+t*dq,q0,rows)
        if D is None:D=np.zeros((p+1,)+b[4:].shape)
        z=Z[0].copy()
        for i in range(1,p+1):z+=t**i*Z[i]
        w=b[4:]*scale-product(a,z)[4:]
        for l,v in enumerate(V[:,r]):D[l]+=v*w
    C=[];P=[]
    for j in range(p+1):
        a,b=primitive(g,coef[j],D[j]);C.append(a);P.append(b)
    return np.stack(C,axis=-2),np.stack(P,axis=-2)
def make(file,output,d,p,rows):
    data=np.load(file,allow_pickle=False)
    a,h=data['gamma'];X,Y=data['X'],data['Y']
    den=weight(d,(a+h)*np.sqrt(kap*(1600+d)))[rows]*.998
    C,P=propose(X,Y,a,h,d,p,rows,den)
    np.savez(output,X=X,Y=Y,gamma=[a,h],d=d,rows=rows,den=den,co=C,p=P)
    print('shapes',C.shape,P.shape,'divisor',den,flush=True)
if __name__=='__main__':
    s=time.time()
    make(*sys.argv[1:3],float(sys.argv[3]),int(sys.argv[4]),np.array(list(map(int,sys.argv[5:]))))
    print('elapsed',time.time()-s,'peak KiB',resource.getrusage(0).ru_maxrss)
