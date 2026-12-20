"""Test a common factorization for all angular powers, floating only.
OPENBLAS_NUM_THREADS=1 python3 -B powers.py n d q0 dq degree
"""
from trial import basis,mesh
from scan import Family
from fields import Grid,incident,R1,R2,kap,lam,weight
from family_probe import chart,angle,rot
import numpy as np,time,resource,sys,os
def op(g,gamma):
    # Pull back both Cartesian vectors by gamma.
    c,s=np.cos(gamma),np.sin(gamma)
    R=np.array([[c,-s],[s,c]])
    f=np.einsum('ij,ilxy,lk->jkxy',R,np.array(g.f).reshape(2,2,len(g.x),len(g.y)),R).reshape(4,len(g.x),len(g.y))
    return np.concatenate((np.array(g.drift),f))
def sample(g0,d,q,q0,which):
    theta=angle(q)
    g=Grid(g0.xi,g0.th+theta,g0.m)
    g.flow()
    k=q*np.sqrt(1+d/R1);k0=q0*np.sqrt(1+d/R1)
    # Common divisor throughout the angular approximation.
    r=weight(d,k)[which]/weight(d,k0)[which]
    rows,field,lift,grad=incident(g,d,k,0)
    pull=lambda f,h: rot(f[...,which]*r,h[...,which]*r,theta)
    a,b=pull(*field);L1,L2=pull(*lift)
    v1,v2=pull(grad[0],grad[2]);t1,t2=pull(grad[1],grad[3])
    O=op(g,theta)
    nr=len(which);ni,nl=len(a),len(L1)
    x,y=(f[:ni,:,None] for f in g.wind)
    F=np.zeros((6,len(g.x),len(g.y),nr))
    F[:4,:ni]=[x*a,y*a,x*b,y*b]
    u,v=(f[:nl,:,None]-w[:nl] for f,w in zip(O[:2],(x,y)))
    F[:4,:nl]-=[v1+u*L1,t1+v*L1,v2+u*L2,t2+v*L2]
    for j in range(2):
        F[4+j,:ni]=O[2+j,:ni,:,None]*a+O[4+j,:ni,:,None]*b
    return O,F
def evaluate(g,v):
    m=g.m; b=basis(g.t,0)
    a=v[:,:16].reshape(g.nx,g.ny,4,4,-1).copy()
    a[:,:,1::2]*=g.hx[:,None,None,None,None]
    a[:,:,:,1::2]*=g.hy[None,:,None,None,None]
    def der(i,j):
        z=np.einsum('im,jn,xymnk->xiyjk',b[i],b[j],a,optimize=True)
        return z.reshape(len(g.x),len(g.y),-1)/(np.repeat(g.hx,m)[:,None,None]**i*np.repeat(g.hy,m)[None,:,None]**j)
    px,pt=der(1,0),der(0,1)
    return np.array([g.C[:,None]*pt+g.S[:,None]*px,g.S[:,None]*pt-g.C[:,None]*px])/g.r[None,:,:,None]
def product(O,z):
    # unknown z_j appears with negative sign in M and f
    x,y,a,b,c,d=O[...,None];p,q=z
    return np.stack([x*p,y*p,x*q,y*q,a*p+c*q,b*p+d*q])
def run(n,d,q0,dq,p):
    start=time.time()
    g=Grid(*chart(n),int(os.getenv('ORDER',6)));which=np.array([0,1,2,3,4,5])
    A,B=sample(g,d,q0,q0,which)
    g.drift=A[:2];g.f=A[2:];g.wind=np.zeros_like(g.drift)
    family=Family(g,0,float(os.getenv('BE',20)))
    # Powers of t in [-1,1], collocated at Chebyshev extrema.
    pts=np.cos(np.pi*np.arange(p+1)/p)
    V=np.linalg.inv(np.vander(pts,increasing=True))
    O=np.zeros((p+1,)+A.shape);F=np.zeros((p+1,)+B.shape)
    for j,t in enumerate(pts):
        a,b=sample(g,d,q0+t*dq,q0,which)
        for l in range(p+1):
            O[l]+=V[l,j]*a;F[l]+=V[l,j]*b
    print('build',time.time()-start,'grid',g.nx,g.ny,flush=True)
    E=[];R=[];Z=[]
    for i in range(p+1):
        f=F[i].copy()
        for j in range(i):f-=product(O[i-j],Z[j])
        v,e,r=family.columns((which,f[:4],f[4:]))
        Z.append(evaluate(g,v))
        E.append(e);R.append(r)
        print('degree',i,'cost',np.round(np.sqrt(e.diagonal())+2.4*np.sqrt(abs(r.diagonal())),4),flush=True)
    print('l1',np.round((np.sqrt(np.diagonal(E,axis1=1,axis2=2))+2.4*np.sqrt(abs(np.diagonal(R,axis1=1,axis2=2)))).sum(0),4),flush=True)
    W=np.outer(np.kron(g.hx,g.w),np.kron(g.hy,g.w))
    def price(f):
        grad=np.sqrt(np.einsum('nijk,ij->k',f[:4]**2,W))
        load=np.einsum('ijk,ij->k',np.sqrt((f[4:]**2).sum(0)),W)
        return 2.4*(grad+2*load)
    high=np.zeros(len(which))
    for i in range(p+1,2*p+1):
        f=sum(product(O[i-j],Z[j]) for j in range(i-p,p+1))
        high+=price(f)
    print('omitted tail',high.round(3),flush=True)
    for t in [-.93,.17,.53,.93]:
        a,b=sample(g,d,q0+t*dq,q0,which)
        scale=t**np.arange(p+1)
        diff=lambda U:np.tensordot(scale,U,axes=1)
        print('sample interp',t,price((b-diff(F))-product(a-diff(O),diff(Z))).round(3))
    print('elapsed',time.time()-start,'peak KiB',resource.getrusage(0).ru_maxrss,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),*map(float,sys.argv[2:5]),int(sys.argv[5]))
