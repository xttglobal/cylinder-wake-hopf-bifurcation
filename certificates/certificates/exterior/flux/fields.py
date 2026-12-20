"""Float geometry and data for the complementary energy calculation."""
import numpy as np
from scipy.special import k0e,k1e
from base import Flow
import os
R1,R2,lam=1600.,6400.,23.465
kap=lam/2
class Grid:
    def __init__(self,xi,th,m):
        self.xi,self.th,self.m=xi,th,m
        self.hx,self.hy=[np.diff(v) for v in (xi,th)]
        self.nx,self.ny=len(xi)-1,len(th)-1
        self.t,w=np.polynomial.legendre.leggauss(m)
        self.t=(1+self.t)/2; self.w=w/2
        self.x=(xi[:-1,None]+np.outer(self.hx,self.t)).ravel()
        self.y=(th[:-1,None]+np.outer(self.hy,self.t)).ravel()
        self.r=np.exp(self.x)[:,None]
        self.C,self.S=np.cos(self.y),np.sin(self.y)
        self.z1,self.z2=self.C*self.r,self.S*self.r
    def flow(self):
        fl=Flow()
        assert fl.lam==lam
        th=self.y
        if th.min()<0 or th.max()>np.pi:
            th=(th+np.pi)%(2*np.pi)-np.pi
            p,q,t,pp,pt,tt=fl.derivs(np.minimum(self.x,np.log(R2)),abs(th))
            sg=np.sign(th)
            p*=sg;q*=sg;pp*=sg;tt*=sg
        else:
            p,q,t,pp,pt,tt=fl.derivs(np.minimum(self.x,np.log(R2)),th)
        c,s=self.C,self.S
        e=(self.r<R2)/self.r
        v1,v2=e*(c*t+s*q),e*(s*t-c*q)
        v1x,v1t=e*(c*pt+s*pp)-v1,e*(c*tt-s*t+c*q+s*pt)
        v2x,v2t=e*(s*pt-c*pp)-v2,e*(s*tt+c*t+s*q-c*pt)
        # Factors for the form, including log-polar area when appropriate
        self.wind=(lam*self.r*(c*v1+s*v2),lam*self.r*(-s*v1+c*v2))
        self.drift=(lam*self.r*c+self.wind[0],-lam*self.r*s+self.wind[1])
        self.f=(lam*self.r*(c*v1x-s*v1t),lam*self.r*(s*v1x+c*v1t),
                lam*self.r*(c*v2x-s*v2t),lam*self.r*(s*v2x+c*v2t))
def weight(d,q):
    r=R1+d
    L=2*lam*r*np.sin(.5*q/np.sqrt(kap*r))**2
    a=min(1,L/900);e=np.exp(-d/20000);t=max(1,d)
    hp=80*(.05/d)**.6 if d<.05 else np.exp(np.interp(np.log(d),np.log([.05,1,80]),np.log([80,4.5,1])))
    h=hp*max(1,40*a/t**.5)
    H=np.array([max(1,5*a*e),1.2*max(1,min(6,4*d**(-.3))),1.1*h,1.1*h,max(h,2500*a*t**(-.3)*e*max(1,d**(-.6))),1.1*h])
    if d>120000:H=np.array([1,1.2,1.1,1.1,1,1.1])
    return H*max(1,min(5e6,r)/R2)*np.array([1,.5085,5.2205,5.2205,6.4201,5.8808])/(1+r)**np.array([.5,1,1.5,1.5,1,1.5])/(1+L)**np.array([.5,0,.5,.5,1,.5])
def kernel(x,y):
    # E with physical wake in +x. K_j includes exp(kap*x).
    r=np.hypot(x,y); a=x/r; b=y/r; T=kap*r
    e=np.exp(-kap*np.where(x>0,y*y/np.maximum(r+x,1.e-200),r-x))/(4*np.pi)
    k0,k1,h=k0e(T)*e,k1e(T)*e,(1/(4*np.pi))/T
    if os.getenv('EXP_PART')=='1':h=0.
    D=k1-h;v=k0+a*D;w=b*D;u=k0-a*D
    def grad(c,i,j):
        d0=kap*(i*k0-c*k1)
        d1=kap*(i*k1-c*k0)-D*c/r
        p=(i-a*c)*D/r+a*d1
        return d0+p,(j-b*c)*D/r+b*d1,d0-p
    v1,w1,u1=grad(a,1,0);v2,w2,u2=grad(b,0,1)
    return np.stack([v,w,v1,w1,v2,w2],axis=-1),np.stack([w,u,w1,u1,w2,u2],axis=-1)
def incident(G,d,q,par):
    r=R1+d;th=q/np.sqrt(kap*r); X,Y=r*np.cos(th),r*np.sin(th)
    rows=np.array([0,2,5] if par==1 else [1,3,4]) if q==0 and par!=0 else np.arange(6)
    scale=weight(d,q)[rows]
    def evalp(x,y):
        a,b=kernel(X-x,Y-y)
        if q!=0 and par!=0:
            u,v=kernel(X-x,Y+y);a=(a+par*u)/2;b=(b-par*v)/2
        return a[...,rows]/scale,b[...,rows]/scale
    ni=(G.r[:,0]<R1).sum();nl=(G.r[:,0]<2).sum()
    a,b=evalp(G.z1[:ni],G.z2[:ni])
    # L=chi phi + J grad(chi) psi with psi(0)=0. Log derivatives of L.
    def lift(s,t):
        p,q=evalp(s,t);ps=0.
        nodes,weights=np.polynomial.legendre.leggauss(5)
        for n,w in zip((1+nodes)/2,weights/2):
            u,v=evalp(n*s,n*t)
            ps+=w*(t[...,None]*u-s[...,None]*v)
        r=np.hypot(s,t)[...,None];z=r-1
        chi=(1-z)**3*(1+3*z+6*z*z);fac=-30*z*z*(1-z)**2/r
        return chi*p+t[...,None]*fac*ps,chi*q-s[...,None]*fac*ps
    x=G.z1[:nl];y=G.z2[:nl];bump=lift(x,y)
    dif=[]
    for v,w in [(x,y),(-y,x)]:
        h=2.e-5
        p=lift(x+h*v,y+h*w);u=lift(x-h*v,y-h*w)
        dif.append([(t-z)/(2*h) for t,z in zip(p,u)])
    a[:nl]-=bump[0];b[:nl]-=bump[1]
    return rows,(a,b),bump,(dif[0][0],dif[1][0],dif[0][1],dif[1][1])
