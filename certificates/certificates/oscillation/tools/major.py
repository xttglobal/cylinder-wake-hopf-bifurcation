"""Element upper forms for joint.Sweep. The coefficient file must give
rig.tau enclosures on the very same elements. See Section 14."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Fr
from math import perm
import numpy as np
import cert2

def shape(c,z,m):
    # Exact evaluation at the dyadic nodes before conversion to binary64.
    def value(f,d,x):
        s=Fr(0)
        for j in range(len(f)-1,d-1,-1):
            s=s*x+int(f[j])*perm(j,d)
        return float(s)
    return np.array([[[value(f,d,Fr(float(x))) for x in z] for f in c] for d in range(m)])

def legt(z,n):
    def row(x):
        t=2*Fr(float(x))-1
        p=[Fr(1),t]
        for j in range(1,n): p.append(((2*j+1)*t*p[-1]-j*p[-2])/(j+1))
        return [float(v) for v in p]
    return np.array([row(x) for x in z])

class Table:
    inflate=1.00051
    def __init__(self,F,C,mu,a,mass,coef,N=18):
        self.F,self.C,self.mu,self.a=F,C,mu,a
        self.vmass=np.sqrt(a*a*F.kap+mass*mass)
        self.k=1/np.sqrt(F.kap)
        self.z,self.w,rq=cert2.quad(N)
        self.N=N
        self.W=np.sqrt(np.outer(self.w,self.w)).ravel()
        assert rq<1e-8 and 4<=F.p<=7 and 0<a<5 and 0<=mass<10
        assert 1e-6<F.kap<1e4 and abs(mu)<1e4 and 20<F.lam<30
        assert min(F.ht.min(), F.hx.min())>1e-8 and max(F.ht.max(),F.hx.max())<1
        u=np.load(coef)
        assert np.array_equal(u['bx'],F.bx) and np.array_equal(u['bt'],F.bt)
        self.A,self.tau=u['A'],u['tau']
        d=self.A.shape[-1]-1
        assert self.A.shape==(9,F.nx,F.nt,d+1,d+1)
        assert self.tau.shape==self.A.shape[:3] and np.min(self.tau)>=0
        assert np.max(abs(self.A))<1e8 and np.max(self.tau)<1e8
        assert d+F.p<N and d<=12 and N<=22
        self.S=abs(self.A).sum((-1,-2))
        self.lgb=np.sqrt(2*np.arange(len(C.MU))+1.)
        p=legt(self.z,max(d,len(C.MU)-1))
        self.P=p[:,:d+1]
        self.lg=p[:,:len(self.lgb)]*self.lgb
        c1,c0=cert2.shapes(F.p)
        t1=shape(c1,self.z,3)
        t0=shape(c0,self.z,2)
        def tables(h):
            b=t1[None]/h[:,None,None,None]**np.arange(3)[None,:,None,None]
            b[:,:,[1,3]]*=h[:,None,None,None]
            c=t0[None]/h[:,None,None,None]**np.arange(2)[None,:,None,None]
            return b,c
        self.bx,self.cx=tables(F.hx)
        self.bt,self.ct=tables(F.ht)
        self.unit=3e-13
        self.degree=d
        self.split=None
        print('surrogate degree',d,'quadrature',N,'rq',rq,flush=True)
    def legendre_price(self,s,u):
        """Reserve s of the gradient and u of the mass for local modes."""
        from mpmath import iv
        N=self.N
        assert N==18 and cert2.quad(N)[2]<3e-12
        assert .001<=s<=.75 and .001<=u<=.75
        r2=np.array([float(iv.exp(2*iv.mpf(float(x))).b)*(1+1e-12)
                     for x in self.F.bx[1:]])
        j=np.arange(N)
        P=legt(self.z,N-1).T*np.sqrt((2*j+1)[:,None]*self.w)
        self.split=s,u,r2,P,4*j*(j+1)
    def modes(self,i,j,x,err):
        s,u,r2,P,L=self.split
        mass=self.F.kap*r2[i]/s+2/u
        D=L[:,None]/self.F.hx[i]**2+L/self.F.ht[j]**2
        factor=1/np.sqrt(1-u+D/mass)
        err=2*err+2e-11*np.linalg.norm(x.reshape(len(x),-1),axis=1)
        x[:,0]/=np.sqrt(1-s)
        y=x[:,1:].reshape(-1,self.N,self.N)
        for part in (y.real,y.imag):
            part[:]=(P@np.ascontiguousarray(part)@P.T)*factor
        x[:,1:]=y.reshape(len(x),2,-1)
        return err
    def element(self,e):
        F,C=self.F,self.C
        i,j=divmod(e,F.nt)
        p,q,N=F.p,F.p+1,self.N
        m1,m2=q*q,p*p
        nr=len(C.el[e])
        n=F.nl+nr
        assert n<=256
        b,c=self.bx[i],self.bt[j]
        d,g=self.cx[i],self.ct[j]
        prod=lambda x,t: (x[:,None,:,None]*t[None,:,None,:]).reshape(len(x)*len(t),-1)
        Dx=prod(b[1],c[0]); Dt=prod(b[0],c[1])
        Lx=prod(b[2],c[0]); Lt=prod(b[0],c[2]); L=Lx+Lt
        H=prod(d[0],g[0]); Hx=prod(d[1],g[0]); Ht=prod(d[0],g[1])
        f=(self.P@self.A[:,i,j]@self.P.T).reshape(9,-1)
        W=self.W*np.sqrt(F.hx[i]*F.ht[j])
        x=np.zeros((n,3,N*N),complex)
        v=np.zeros((m1,3,N*N))
        P=slice(0,m1); h=slice(m1,m1+m2); t=slice(m1+m2,m1+2*m2)
        lm,k,a=self.F.lam,self.k,self.a
        x[P,0]=f[5]*L
        x[P,1]=k*(lm*(f[1]*L+f[2]*Dt)+self.mu*Dx)
        x[P,2]=k*(-lm*(f[0]*L+f[2]*Dx)+self.mu*Dt)
        x[h,0]=f[6]*H
        x[h,1]=k*Hx
        x[h,2]=k*Ht
        x[t,1]=-k*Ht
        x[t,2]=k*Hx
        v[:,0]=a*f[5]*L
        v[:,1]=self.vmass*Dx
        v[:,2]=self.vmass*Dt
        err=np.zeros(n)
        u=self.unit
        tau=self.tau[:,i,j]+u*self.S[:,i,j]
        # Sum L2 bounds before squaring. This handles a variable coefficient
        # error bounded uniformly times a polynomial shape without treating
        # the error itself as a polynomial.
        def norm(y):
            return np.sqrt((y*y)@(W*W))
        ld=norm(Lx)+norm(Lt); dd=norm(Dx)+norm(Dt)
        err[P]=((1+a)*tau[5]+k*lm*(tau[0]+tau[1]))*ld
        err[P]+=(k*(lm*tau[2]+u*abs(self.mu))+u*self.vmass)*dd
        err[h]=tau[6]*norm(H)+u*k*(norm(Hx)+norm(Ht))
        err[t]=u*k*(norm(Hx)+norm(Ht))
        if nr:
            if e in C.pc: assert self.degree+max(C.mxt[e])<N
            A,B,ab,bb,ids=cert2.Cert.rows(self,e,e+1,None)
            assert np.array_equal(ids[0],C.el[e])
            x[-nr:,1]=-k*(A[0].T*f[7]-B[0].T*f[8])
            x[-nr:,2]=-k*(A[0].T*f[8]+B[0].T*f[7])
            err[-nr:]=k*(ab+bb).ravel()*(tau[7]+tau[8])*np.sqrt(F.hx[i]*F.ht[j])
        x*=W
        v*=W
        if self.split is not None: err=self.modes(i,j,x,err)
        diag=(err**2)*(n*2001)+1e-190
        assert np.isfinite(diag).all()
        return x.reshape(n,-1).conj(),v.reshape(m1,-1),diag
