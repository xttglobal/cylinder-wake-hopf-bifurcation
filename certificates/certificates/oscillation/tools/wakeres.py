"""Residual on v <= 9 for every r>=R. f here denotes r f in polar components.
Write the finite terms as Taylor coefficients in t and log r. Bound all terms
above the retained order by their absolute sums at R after division by t^3.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import math, time, sys
import numpy as np
import gmpy2 as gp
from wakepoly import Profiles, mag, mp, Poly, trim

class Series:
    def __init__(self,p,d,rem=0):
        self.p=p
        self.d=d
        self.rem=rem
    def __add__(self,b):
        d=self.d.copy()
        for i,x in b.d.items(): d[i]=d[i]+x if i in d else x
        return Series(self.p,d,self.rem+b.rem)
    def __neg__(self): return Series(self.p,{i:-v for i,v in self.d.items()},self.rem)
    def __sub__(self,b): return self+(-b)
    def norm(self):
        p=self.p
        return sum((mag(v)*p.t**j*p.l**k for (j,k),v in self.d.items()),self.rem)
    def __mul__(self,b):
        p=self.p
        if type(b)!=Series:
            return Series(p,{i:v*b for i,v in self.d.items()},self.rem*(mag(b) if type(b)==Poly else abs(b)))
        d={}
        rem=self.rem*b.norm()+b.rem*self.norm()
        ma={i:mag(v) for i,v in self.d.items()}
        mb={i:mag(v) for i,v in b.d.items()}
        for (i,k),a in self.d.items():
            for (j,l),c in b.d.items():
                h=(i+j,k+l)
                if i+j>p.maxord:
                    assert k+l<=i+j
                    rem+=ma[i,k]*mb[j,l]*p.t**(i+j)*p.l**(k+l)
                elif h in d: d[h]=d[h]+a*c
                else: d[h]=a*c
        return Series(p,d,rem)
    def shift(self,n):
        return Series(self.p,{(i+n,k):a for (i,k),a in self.d.items()},self.rem*self.p.t**n)
    def x(self,dv,extra=0):
        # extra adds to the power of t when taking the radial derivative.
        p=self.p
        assert np.max(self.rem)==0 and np.max(dv.rem)==0
        d={}
        for (j,k),a in self.d.items():
            v=dv.d[j,k]*p.v*.5-a*((j+extra)*.5)
            if (j,k+1) in self.d: v=v+self.d[j,k+1]*(k+1)
            d[j,k]=v
        # Some log coefficients may have been specified without lower terms.
        for j,k in self.d:
            if k and (j,k-1) not in self.d: d[j,k-1]=self.d[j,k]*k
        return Series(p,d)
    def parts(self):
        # Coefficients through order 2 and the log at order 3 are identically
        # zero for the residual by the identities in Section 9.
        p=self.p
        out={}
        for (j,k),u in self.d.items():
            if j<3 or (j==3 and k):
                # A numerical check on use of the identities, never an estimate
                # for small but nonzero coefficients in the definition.
                assert mag(u).max()<1e-6, ((j,k),mag(u).max())
                continue
            assert k<=j
            out[j]=out.get(j,0)+mag(u)*p.t**(j-3)*p.l**k
        out['rem']=self.rem/p.t**3
        return out

def angular(p,der=1,first=0):
    # Coefficients of H_x and H_theta about theta=0, using the harmonic
    # conjugate to differentiate. One extra angle power in sin(theta)/t.
    n=9
    V=p.v*p.bi
    h=[p.one]
    for i in range(1,n+1): h.append(h[-1]*V*p.co(1/mp(i)))
    tm=mag(V)*p.t
    c=Series(p,{(j,0):h[j]*(-1)**(j//2) for j in range(2,n+1,2)},tm**(n+1)/math.factorial(n+1))
    s=Series(p,{(j-1,0):h[j]*(-1)**(j//2) for j in range(1,n+1,2)},tm**(n+1)/(p.t*math.factorial(n+1)))
    hx,ht={},{}
    rem=0.
    assert der in (1,2)
    for j in range(first,7):
        d=max(1,j//2)
        # Initially complex coefficients of u_j A_j(l-i*pi).
        A=[[p.zero,p.zero] for k in range(d+1)]
        for m in range(d+1):
            if (j,m) not in p.A: continue
            u=p.A[j,m]
            for k in range(m+1):
                phase=((j%2==0)-(m-k))%4
                f=p.co(math.comb(m,k)*gp.const_pi()**(m-k)*(-1)**(phase//2))
                A[k][phase%2]=A[k][phase%2]+f*u
            # Cauchy on the unit disc in the complex angle, uniformly for l>=log R.
            z=p.l+4.142
            M=.5*j*z**m+m*z**(m-1)
            if der==2: M=.25*j*j*z**m+j*m*z**(m-1)+m*(m-1)*z**(m-2)
            rem+=mag(u)*p.t**j*math.exp(.5*j)*M*tm**(n+1)/(1-tm)
        if der==2:
            A=[[(k+1)*(A[k+1][i] if k<d else p.zero)-.5*j*t for i,t in enumerate(pair)]
               for k,pair in enumerate(A)]
        for i in range(n+1):
            D=[]
            for k,(a,b) in enumerate(A):
                u,v=A[k+1] if k<d else (p.zero,p.zero)
                x,y=(k+1)*u-.5*j*a,(k+1)*v-.5*j*b
                if k<=j//2:
                    key=j+i,k
                    hx[key]=hx.get(key,p.zero)+x*h[i]
                    ht[key]=ht.get(key,p.zero)-y*h[i]
                D.append((-y,x))
            A=D
    return Series(p,hx,rem),Series(p,ht,rem),s,c

def setup(p,R,maxord=7):
    assert 100000<=R<=5000000 and maxord>=5
    p.t=1/math.sqrt(R)
    p.l=math.log(R)
    p.maxord=maxord

def derivs(p):
    def der(U,n): return [Series(p,{i:v[k] for i,v in U.items()}) for k in range(n)]
    w,d,g,h=der(p.W,4)
    x=w.x(d)
    y=d.x(g,-1)
    z=g.x(h,-2)
    a=x.x(y)
    b=y.x(z,-1)
    # X^3 w uses just three v derivatives.
    return w,d,g,h,x,y,a,b,a.x(b)

def check(p,R,maxord=7,verbose=True):
    setup(p,R,maxord)
    w,d,g,h,x,y,a,b,a3=derivs(p)
    L=p.lam
    # Z=b0² Wvv + t² X² W ; pressure Q = lambda b0 Wv + J.
    B=p.b
    Z=g*(B*B)+a.shift(2)
    Zy=h*(B*B)+b.shift(2)
    Zx=Z.x(Zy,2)
    hx,ht,s,c=angular(p)
    q,dq=[Series(p,{i:v[k] for i,v in p.Q.items()}) for k in range(2)]
    dj=Series(p,{i:v[1] for i,v in p.J.items()})
    u=(q.x(dq,1)-Z*(s+(hx+x).shift(1))*L-Zy*B).shift(1)
    v=dj*B+(Zx-a*L).shift(2)-Z*(c+(d*B).shift(1)+ht.shift(2))*L
    # Universal lower bound on r lambda G Phi_i / t^3, both Cartesian entries.
    den=23.44*(R/6400)*(1.1*33.1**2*.002836*5.2205)/((1+1/R)**2*(1+2.04*mag(p.v)**2))
    z=np.zeros(p.nc)
    for name,t in zip(['r','theta'],[u,v]):
        vals=t.parts()
        if verbose:
            print(name,' '.join('%s %.3g'%(j,(np.asarray(x)/den).max()) for j,x in sorted(vals.items(),key=lambda r:str(r[0]))))
        z+=sum(vals.values())/den
    z*=1+1e-8
    k=z.argmax()
    print('inner wake R',R,'m <= %.6e at v %.6f'%(z[k],p.v.m[k,0,0,0]))
    return z.max()

if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument('profiles')
    a.add_argument('--N',type=int,default=8)
    a.add_argument('--lower',type=int,default=0)
    a.add_argument('--upper',type=int,default=9)
    a.add_argument('--R',type=int,default=180000)
    a.add_argument('--order',type=int,default=7)
    a.add_argument('--control',action='store_true')
    k=a.parse_args()
    t=time.time()
    p=Profiles(k.profiles,k.N,k.lower,k.upper,k.control)
    print('profiles loaded %.2fs'%(time.time()-t),flush=True)
    m=check(p,k.R,k.order)
    print('elapsed %.2fs'%(time.time()-t),flush=True)
    assert (m<1e-8)!=k.control
