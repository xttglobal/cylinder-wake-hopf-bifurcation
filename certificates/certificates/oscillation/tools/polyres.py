"""Power coefficients on each spline cell, with an l1 error for the whole cell.
X,T are the two local variables in [-1,1], u=(lambda-lc)/H.
Usage: python3 tools/polyres.py STORED [ELEMENT ...]
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import os, sys, ctypes as ct, functools, time, math
import numpy as np
import gmpy2 as gp
from resid import B, dot, ld, LD, UL, SL, Stored, envlow, Iv
gp.get_context().precision=170
mp=gp.mpfr
q=gp.mpq
I=ct.c_int
P=ct.c_void_p
prod=ct.CDLL(os.path.abspath('runs/polyprod.so')).polyprod
prod.argtypes=[I]+[I,I,I,P]*3+[P]
prod.restype=None
MAXD=32
H=LD('.02500000001')

def l1(v): return abs(v).astype(float).sum((1,2,3))*(1+1e-12)

class Poly:
    def __init__(self,m,r=0):
        self.m=np.ascontiguousarray(m,LD)
        self.r=np.broadcast_to(np.asarray(r,float),(m.shape[0],))
    def __neg__(self): return Poly(-self.m,self.r)
    def __sub__(self,b): return self+-b
    def __add__(self,b):
        sh=np.maximum(self.m.shape,b.m.shape)
        v=np.zeros(sh,LD)
        for x in (self.m,b.m):
            v[tuple(slice(i) for i in x.shape)]+=x
        return Poly(v,(self.r+b.r+UL*l1(v))*SL)
    def __mul__(self,b):
        if not isinstance(b,Poly):
            v=self.m*LD(b)
            return Poly(v,(abs(float(b))*self.r+UL*l1(v))*SL)
        a=self
        nc=a.m.shape[0]
        assert b.m.shape[0]==nc
        dim=np.minimum(np.add(a.m.shape[1:],b.m.shape[1:])-1,[16,MAXD,MAXD])
        assert max(dim)<=MAXD and dim[0]<=16
        c=np.zeros((nc,*dim),LD)
        lost=np.empty(nc)
        prod(nc,*a.m.shape[1:],a.m.ctypes.data,*b.m.shape[1:],b.m.ctypes.data,*dim,c.ctypes.data,lost.ctypes.data)
        return Poly(c,(lost+a.r*(l1(b.m)+b.r)+b.r*l1(a.m))*SL)
    __rmul__=__mul__

def mm(v):
    """Rounded 170-bit values. A tiny absolute guard covers near-zero values."""
    m=ld(np.asarray(v,object))
    return B(m,2*UL*abs(m).astype(float)+1e-36)

@functools.lru_cache(8192)
def basis_power(p,z):
    """Exact rationals. Knots z in local coordinates, z[p]=−1, z[p+1]=1
    for an unsplit cell. The integration cell can be a subinterval of the span."""
    b=[[q(1)]]
    for d in range(1,p+1):
        new=[[q(0) for _ in range(d+1)] for _ in range(d+1)]
        for k,v in enumerate(b):
            lo,hi=z[p-d+1+k],z[p+1+k]
            for m,x in enumerate(v):
                u=x/(hi-lo)
                new[k][m]+=hi*u
                new[k][m+1]-=u
                new[k+1][m]-=lo*u
                new[k+1][m+1]+=u
        b=new
    return mm([[mp(x) for x in row] for row in zip(*b)])

def transfer(p,K,j,c,h):
    z=tuple((q(float(x))-c)/h for x in K[j-p:j+p+2])
    return basis_power(p,z)

def stack(vals):
    return B(np.stack([v.m for v in vals]),np.stack([v.r for v in vals]))

def pack(v):
    m=v.m
    return Poly(m,v.r.sum((1,2,3))*(1+1e-12))

def analytic(mid,width,nc,axis,kind,degree=19):
    # Tensor Taylor in just one variable. mid and width are mpfr arrays.
    a=np.array(mid,object).ravel()
    h=np.array(width,object).ravel()
    if kind in ('sin','cos'):
        s=np.array([gp.sin(v) for v in a])
        c=np.array([gp.cos(v) for v in a])
        d=(s,c,-s,-c)
        der=lambda k:d[(k+(kind=='cos'))%4]
    elif kind=='x':
        d=(a,np.array([mp(1)]))
        der=lambda k:d[k]
    else:
        e=np.array([gp.exp(v*kind) for v in a])
        der=lambda k:e*(kind**k)
    u=np.array([mp(1)])
    v=[]
    for i in range(degree+1):
        v.append(der(i)*u)
        u=u*h/(i+1)
    sh=(nc,1,degree+1,1) if axis==0 else (nc,1,1,degree+1)
    v=mm(np.broadcast_to(np.stack(v,1),(nc,degree+1))).re(*sh)
    tail=0. if kind=='x' else np.broadcast_to(np.asarray(2*abs(u*der(degree+1)) if kind not in ("sin","cos") else 2*abs(u),float), (nc,))
    return Poly(v.m,(v.r.sum((1,2,3))+tail)*(1+1e-12))

class Cell:
    def __init__(self,S,e,hpar=H):
        p=S.p
        ids=range(e,e+p+1)
        levels={S.lev[i] for i in ids}
        knots=np.unique(np.concatenate([S.ms[l] for l in levels]))
        T=[q(float(x)) for x in knots]
        mid=[(u+v)/2 for u,v in zip(T,T[1:])]
        half=[(v-u)/2 for u,v in zip(T,T[1:])]
        nc=len(mid)
        self.knots=knots
        self.th=np.array([mp(v)*gp.const_pi()/S.nth for v in mid])
        self.ht=np.array([mp(v)*gp.const_pi()/S.nth for v in half])
        a,b=map(lambda x:q(float(x)),S.bx[e:e+2])
        self.x,self.hx=mp((a+b)/2),mp((b-a)/2)
        X=transfer(p,S.tx,e+p,(a+b)/2,(b-a)/2)
        tab={}
        for l in levels:
            K=S.K[l]
            j=np.searchsorted(K,(knots[1:]+knots[:-1])/2)-1
            tab[l]=j[:,None]-p+np.arange(p+1),stack([transfer(p,K,z,c,h) for z,c,h in zip(j,mid,half)])
        self.nc=nc
        nk=len(S.u) if hpar else 1
        hp=LD(hpar)**np.arange(nk)
        def spline(f):
            # Shift all coefficients by the same constant on each cell before
            # differentiation. A second, row-specific shift for the theta transform
            # avoids losing the small angular variation in the potential region.
            U=[]
            for i in ids:
                ix,M=tab[S.lev[i]]
                u=np.stack([v[i][f][ix] for v in S.u[:nk]],2)
                U.append(u)
            anchor=U[p//2][:,p//2:p//2+1]
            C=[]
            for i,u in zip(ids,U):
                b=u[:,p//2:p//2+1]
                v=dot(tab[S.lev[i]][1],B.f(u-b))
                w=v[:,:1]+B.f(b-anchor)
                v.m[:,0]=w.m[:,0]
                v.r=v.r.copy()
                v.r[:,0]=w.r[:,0]
                C.append(v)
            # (radial functions, cells, powers T, parameter orders)
            C=stack(C)
            m=dot(X,C.re(p+1,-1)).re(p+1,nc,p+1,nk).T(1,3,0,2)
            scale=B(hp[None,:,None,None],abs(hp[None,:,None,None]).astype(float)*20*UL)
            offset=B(anchor.transpose(0,2,1)[:,:,:,None])*scale
            return m*scale,pack(offset)
        (psi,p0),(bq,q0)=spline(0),spline(1)
        self.p,self.q=pack(psi)+p0,pack(bq)+q0
        def deriv(A,i,j):
            dx=np.array([math.perm(k,i) for k in range(i,p+1)],LD)
            dt=np.array([math.perm(k,j) for k in range(j,p+1)],LD)
            sc=mm([1/(self.hx**i*u**j) for u in self.ht]).re(nc,1,1,1)
            return pack(A[:,:,i:,j:]*dx[None,None,:,None]*dt[None,None,None,:]*sc)
        d=lambda i,j:deriv(psi,i,j)
        self.px,self.pt=d(1,0),d(0,1)
        self.pxx,self.ptt,self.pxt=d(2,0),d(0,2),d(1,1)
        self.L=self.pxx+self.ptt
        self.Lx=d(3,0)+d(1,2)
        self.Lt=d(2,1)+d(0,3)
        self.qx,self.qt=deriv(bq,1,0),deriv(bq,0,1)
        self.lam=Poly(np.broadcast_to(np.array([LD(S.lc),LD(hpar)])[None,:,None,None],(nc,2,1,1)))
        self.S,self.C=[analytic(self.th,self.ht,nc,1,k) for k in ('sin','cos')]
        self.E,self.M,self.M2,self.M3=[analytic(self.x,self.hx,nc,0,k) for k in (1,-1,-2,-3)]
        self.X=analytic(self.x,self.hx,nc,0,'x',1)
    def residual(self):
        v=self.M3*self.S*4
        z=self.M2*self.L+v
        zx=self.M2*(self.Lx-self.L*2)-v*3
        zt=self.M2*self.Lt+self.M3*self.C*4
        t=self.X*self.M*2
        px=self.px+(self.E-self.M+t)*self.S
        pt=self.pt+(self.E-self.M-t)*self.C
        f1=self.qx-zt-self.lam*z*px
        f2=self.qt+zx-self.lam*z*pt
        return f1*self.C-f2*self.S,f1*self.S+f2*self.C
    def far(self,fields,show=False,per_cell=False):
        t=self.knots*np.pi/self.knots[-1]
        x,h=float(self.x),float(self.hx)
        r=Iv(float(gp.exp(self.x-self.hx))*(1-1e-14),float(gp.exp(self.x+self.hx))*(1+1e-14))
        p=envlow(r,Iv(t[:-1]*(1-1e-14),t[1:]*(1+1e-14)),Iv(23.439999999,23.490000001))
        worst=np.zeros(self.nc)
        for i,f in enumerate(fields):
            rad=f.r/p[i]
            z=bound(f,p[i])
            l=z.argmax()
            worst=np.maximum(worst,z)
            if show: print('  f%d sup %.3e rad %.2e at y %.3f, peak rad %.3e'%(i+1,z[l],rad[l],float(self.th[l])*np.sqrt(23.465*np.exp(x))/2,rad.max()))
        return worst if per_cell else worst.max()

    def near(self,fields):
        # Here F=r f, and a radial upper bound for the second r is taken
        # after the angular integrals. All angular integrals use the half circle.
        x,h=float(self.x),float(self.hx)
        xmax=(x+h)*(1+1e-13)
        r=float(gp.exp(self.x+self.hx))*(1+1e-13)
        ht=np.asarray(self.ht,float)
        assert len(ht)<1024
        def sq(A,h,axis):
            d=A.shape[axis]
            sh=[1]*A.ndim
            sh[axis]=d
            return (A*A/(2*np.arange(d)+1).reshape(sh)).sum(axis)*2*h
        fw,gm,mean=0.,0.,0.
        for i,f in enumerate(fields):
            _,_,nx,ny=f.m.shape
            a=leg(nx)@np.asarray(f.m,float)@leg(ny).T
            wt=ht[:,None,None]
            def norm(a):
                return np.sqrt((sq(a,wt,3).sum(0)/(2*np.arange(nx)+1)).sum(1)*2*h).sum()
            # Errors are measured before both angular projections. Subtraction
            # of the mean and mean-zero integration have L2 operator norm 1.
            fm=l1(f.m)
            err=np.sqrt(4*h*((f.r+2e-12*fm)**2*ht).sum())
            fw+=(norm(a)+err)**2
            d=(2*wt*a[:,:,:,0]).sum(0)/np.pi
            if i==0:
                mean=np.sqrt(sq(d,h,1)).sum()+err/np.sqrt(np.pi)
                a[:,:,:,0]-=d[None,:,:]
            u=np.zeros((*a.shape[:3],ny+1))
            v=a/(2*np.arange(ny)+1)
            u[:,:,:,1:]=v
            u[:,:,:,:-2]-=v[:,:,:,1:]
            u[:,:,:,0]+=a[:,:,:,0]
            u*=wt[:,:,:,None]
            z=2*wt*a[:,:,:,0]
            u[1:,:,:,0]+=np.cumsum(z[:-1],0)
            if i==1:
                u[:,:,:,0]-=(2*wt*u[:,:,:,0]).sum(0)[None,:,:]/np.pi
            rounding=1e-9*fm.max()*np.sqrt(2*np.pi*h)
            gm+=(norm(u)+err+rounding)**2
        return np.array([r*np.sqrt(2*np.pi*2*h*xmax)*mean, r*np.sqrt(2*gm),
                         2*r*(1+xmax)*np.sqrt(2*fw)])*(1+1e-10)

@functools.lru_cache(None)
def leg(n):
    # Columns express x^j in Legendre polynomials. Nonnegative, column sums 1.
    v=np.zeros((n,n))
    v[0,0]=1.
    for j in range(1,n):
        for k in range(j):
            t=v[k,j-1]/(2*k+1)
            v[k+1,j]+=(k+1)*t
            if k: v[k-1,j]+=k*t
    return v

@functools.lru_cache(None)
def grid(n):
    # 6n Chebyshev zeros, evaluated with MPFR and rounded to double.
    X=[gp.cos((2*j+1)*gp.const_pi()/(12*n)) for j in range(6*n)]
    return np.array([[float(x**k) for k in range(n)] for x in X])

def bound(f,den):
    # Start with the l1 bound. On the binding cells use the tensor grid.
    a=l1(f.m)
    z=(a+f.r)/den
    ix=np.where(z>2e-9)[0]
    if len(ix):
        tx,ty=grid(f.m.shape[2]),grid(f.m.shape[3])
        # At one point sum |coefficient polynomial| over parameter orders.
        for ids in np.array_split(ix,(len(ix)+5)//6):
            v=abs(tx@np.asarray(f.m[ids],float)@ty.T).sum(1).max((1,2))
            b=v/.933+2e-12*a[ids]
            z[ids]=np.minimum(z[ids],(b+f.r[ids])/den[ids])
    assert np.isfinite(z).all()
    return z*(1+1e-10)

def check(S,els,control=False,center=False):
    from math import fsum
    if control:
        S.C[0]*=LD('1.000001')
        S.u=[S.unfold(c) for c in S.C]
    print('control',control,'center only',center,'orders',len(S.C),'elements',len(els),flush=True)
    if not center:
        assert LD(S.lc)-H<LD('23.44') and LD(S.lc)+H>LD('23.49')
    near=[]
    far=[]
    t0=time.time()
    for e in els:
        c=Cell(S,e,0 if center else H)
        f=c.residual()
        lo,hi=np.exp(S.bx[e:e+2])
        v=[]
        if lo<=1600*(1+1e-13):
            r=c.near(f)
            near.append(r)
            v.append('mean %.4e g %.4e w %.4e'%tuple(r))
        if hi>=1600*(1-1e-13):
            m=c.far(f,show=len(els)<10)
            far.append((m,e))
            v.append('m %.5e'%m)
        print('e%d %.7g '%(e,lo)+' '.join(v)+' elapsed %.2fs'%(time.time()-t0),flush=True)
    if near:
        a,b,d=zip(*near)
        rho=np.hypot(fsum(a),np.linalg.norm(b))*(1+1e-10)
        rw=np.linalg.norm(d)*(1+1e-10)
        print('rho %.9e rho_w %.9e'%(rho,rw))
    if far: print('m %.9e element %d'%max(far))
    if len(els)==len(S.bx)-1:
        assert list(els)==list(range(len(S.bx)-1)) and np.exp(S.bx[-1])<5e6
        passed=rho<=3e-9 and rw<=1e-7 and max(far)[0]<=1e-8
        print('SPLINE', 'PASS' if passed else 'FAIL')
        assert passed!=control

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('stored')
    p.add_argument('elements',type=int,nargs='*')
    p.add_argument('--center',action='store_true')
    p.add_argument('--control',action='store_true')
    a=p.parse_args()
    s=Stored(a.stored)
    check(s,a.elements or range(len(s.bx)-1),a.control,a.center)
