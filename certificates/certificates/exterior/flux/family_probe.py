"""Size the two interpolation remainders in the rotating chart. Numerical.
python3 -B family_probe.py size d q half_logd half_q n
"""
import sys,os,numpy as np
from fields import Grid,incident,weight,kap,R1,R2,lam
from trial import mesh,basis
from rotate import sample
def chart(n):
    x,y=mesh(n,1.,0)
    return x,np.r_[-y[:0:-1],y]
def angle(q):return q/np.sqrt(kap*R1)
def rot(a,b,t):
    c,s=np.cos(t),np.sin(t)
    return c*a+s*b,c*b-s*a
def norm2(a):
    return np.sqrt(np.maximum(0.,(a*a).sum((-1,-2))))
def load(n,d,q,m,which):
    x,y=chart(n);theta=angle(q)
    g=Grid(x,y+theta,m)
    g.flow()
    k=q*np.sqrt(1+d/R1)
    _,field,lift,grad=incident(g,d,k,0)
    z=lambda a:np.moveaxis(a[...,which],-1,0)
    a,b=rot(*map(z,field),theta)
    z1,z2=map(z,field)
    fx,fy=rot(g.f[0][:a.shape[1]]*z1+g.f[2][:a.shape[1]]*z2,g.f[1][:a.shape[1]]*z1+g.f[3][:a.shape[1]]*z2,theta)
    kx,ky=[f[:a.shape[1]] for f in g.wind]
    M=np.stack([a*kx,a*ky,b*kx,b*ky])
    h,j=rot(*map(z,lift),theta)
    gx,gy,hx,hy=map(z,grad)
    px,ux=rot(gx,hx,theta);py,uy=rot(gy,hy,theta)
    dx,dy=[(f-f0)[:h.shape[1]] for f,f0 in zip(g.drift,g.wind)]
    M[:,:,:h.shape[1]]-=np.stack([px+h*dx,py+h*dy,ux+j*dx,uy+j*dy])
    f=np.stack([fx,fy])
    W=np.outer(np.kron(g.hx,g.w),np.kron(g.hy,g.w))[:a.shape[1]]
    return M,f,W
def price(M,f,W):
    m=np.sqrt((W*(M*M).sum(0)).sum((-1,-2)))
    v=np.sqrt((f*f).sum(0));a=(W*v).sum((-1,-2))
    t=(W*v*v).sum((-1,-2))**.5
    return np.array([m,a,(3.6*a*a+3.e-5*a*t)**.5])
def test(n,d,q,h,k,p):
    which=np.arange(6);r=lambda v,w:load(n,d*np.exp(h*v),q+k*w,4,which)
    V,H,W=r(0,0);print('norm',price(V,H,W).round(3),flush=True)
    nodes=np.cos(np.pi*np.arange(p)/(p-1)) if p>1 else [0.]
    for s in [0,1]:
        T=[]
        for a in nodes:
            u,v,_=r(a,0) if s==0 else r(0,a)
            T.append((u,v))
        # interior error
        a=.5 if p%2==1 else 0.
        V,H,_=r(a,0) if s==0 else r(0,a)
        for i,(u,v) in enumerate(T):
            w=np.delete(nodes,i)
            c=np.prod((a-w)/(nodes[i]-w))
            V-=c*u;H-=c*v
        print(['radius','angle'][s],price(V,H,W).round(4),flush=True)
if __name__=='__main__':
    test(int(sys.argv[1]),*map(float,sys.argv[2:6]),int(sys.argv[6]))
