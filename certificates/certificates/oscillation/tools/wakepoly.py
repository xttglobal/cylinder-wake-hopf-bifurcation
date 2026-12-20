"""Exterior profiles and their first three derivatives in v=(12/5)theta/t.
Coefficients on each v-cell are polynomials in (u,X). See Section 9.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import math, sys, time
import numpy as np
import gmpy2 as gp
from polyres import Poly, H, LD, UL, l1, mm, mp, q, pack
from polyenv import constant, power_lam, exp_wake, trim
from resid import B, dot, mq
import wakestore

def mag(z): return (l1(z.m)+z.r)*(1+1e-12)

def times(a,b,n=None):
    # Ordinary derivatives of a product.
    if n is None: n=min(len(a),len(b))
    return [sum((a[j]*b[i-j]*math.comb(i,j) for j in range(1,i+1)),a[0]*b[i]) for i in range(n)]

def gauss(v,c):
    # exp(-cv²), c affine in the parameter.
    g=exp_wake(-c*v*v,20,-185)
    d=-2*c*v
    h=g*d
    k=h*d-2*c*g
    return [g,h,k,k*d-4*c*h]

def integ(p,axis):
    s=list(p.m.shape)
    s[axis]+=1
    w=np.zeros(s,LD)
    ix=[slice(None)]*4
    ix[axis]=slice(1,None)
    d=[1]*4
    d[axis]=s[axis]-1
    w[tuple(ix)]=p.m/np.arange(1,s[axis]).reshape(d)
    return Poly(w,(p.r+UL*l1(w))*(1+1e-13))

def erfc(ctx,c,v,z,g):
    # erfc(sqrt(c)*v). z = sqrt(c), c is positive, affine in u.
    nc=c.m.shape[0]
    two=constant(nc,2/gp.sqrt(gp.const_pi()))
    der=[-two*z*p for p in g[:3]]
    r=integ(der[0],2)
    cc,dc=[mq(x) for x in c.m[0,:,0,0]]
    # c and z are not exact, including at u=0. For erfc use a supplied
    # mpfr centre and enclose the perturbation by |d_c erfc| <= 12.
    s=mm([gp.erfc(gp.sqrt(cc)*mq(x)) for x in v.m[:,0,0,0]])
    f=Poly(s.m[:,None,None,None],s.r+12*c.r)
    # ∂u erfc(z v) = -dc v exp(-cv²)/(sqrt(pi) z)
    # c = multiplier * lambda, use dc/z = z H / lambda.
    step=constant(nc,mq(ctx.lam.m[0,1,0,0]))
    du=der[0]*v*step*.5*power_lam(ctx,-1)
    h=integ(Poly(du.m[:,:,:1],du.r),1)
    return [f+h+r*ctx.h]+der

def basis(n,N,ids,custom=False):
    """T_k((2i+1-9N+X)/(9N)). Recurrence in integers."""
    d=9*N if not custom else 9*2**32
    R=[]
    for i in ids:
        v=2*int(i)+1-d if not custom else 2*int(i)-d
        r=1 if not custom else 2**32//N
        a=[1]+[0]*n
        b=[v,r]+[0]*(n-1)
        rows=[a,b]
        for j in range(2,n+1):
            p=[2*v*b[k]+(2*r*b[k-1] if k else 0)-d*d*a[k] for k in range(j+1)]
            a,b=b,p+[0]*(n-j)
            rows.append(b)
        R.append([[mp(x)/d**j for x in row] for j,row in enumerate(rows)])
    return mm(R)

def differentiate(p,h,n=4):
    out=[]
    for j in range(n):
        m=p.m.shape[-1]
        b=mm([mp(math.perm(i,j))/h**j for i in range(j,m)])
        a=p[:,:,j:]*b
        z=pack(a.re(*a.m.shape,1))
        out.append(trim(z,8,22))
    return out

def cutoff(v,mask,one,zero):
    # smoothstep on 7 <= v <= 9.
    x=(v-7*one)*.5
    z=one-x
    p=[z*z*z*(one+3*x+6*x*x),-15*x*x*z*z,-15*x*z*(one-2*x),
       -7.5*(one-6*x+6*x*x)]
    def select(a,b):
        m=a.m.copy()
        m[mask]=0
        m[mask,0,0,0]=b.m[mask,0,0,0]
        return Poly(m,np.where(mask,b.r,a.r))
    return [select(t,zero if k else one) for k,t in enumerate(p)]

class Profiles:
    def __init__(self,filename,N=8,start=0,end=9,control=False,centres=None,scale=1):
        C,lc,(slope,A,W,J),self.src=wakestore.read(filename)
        assert scale in (1,2)
        self.scale=scale
        if scale==2:
            # Stored exterior coefficients use (lambda-lc)/H.  Rescale
            # the monomials exactly to cover the doubled complex disc.
            def double(u):
                return np.ldexp(u,np.arange(len(u)).reshape((-1,)+(1,)*(u.ndim-1)))
            slope=double(slope)
            for table in A,W,J:
                for k in table: table[k]=double(table[k])
        self.N=N
        ids=np.arange(start*N,end*N)
        if centres is not None: ids=np.asarray(centres)
        nc=self.nc=len(ids)
        assert N in (2,4,8,16,32) and 0<=start<end<=9
        self.h=h=LD(.5)/N
        mid=(ids+.5)/N if centres is None else ids/2**32
        self.v=v=Poly(np.stack([mid,np.full(nc,h)],1)[:,None,:,None])
        self.lam=L=Poly(np.broadcast_to(np.array([LD(lc),scale*H])[None,:,None,None],(nc,2,1,1)))
        def co(u): return constant(nc,mp(u))
        def coef(u): return Poly(np.broadcast_to(u[None,:,None,None],(nc,len(u),1,1)))
        self.co=co
        self.zero=zero=co(0)
        self.one=one=co(1)
        self.pi=pi=co(gp.const_pi())
        self.b=b=co(mp(12)/5)
        self.bi=bi=co(mp(5)/12)
        self.F=F=coef(C[:,0]*(scale*H)**np.arange(len(C)))
        self.F=F=Poly(F.m,20*UL*l1(F.m))
        assert np.max(mag(F))<33.1
        self.rlam=rl=power_lam(self,.5)
        self.ilam=il=power_lam(self,-1)
        self.A=A={i:coef(u) for i,u in A.items()}
        if control: A[2,1]=A[2,1]*.98
        assert mag(coef(slope)).max()<=1 and all(mag(x).max()<=1e6 for x in A.values())
        A[0,1]=F*il*co(1/(2*gp.const_pi()))
        A[1,0]=-F*F*power_lam(self,-1.5)*co(1/(4*gp.sqrt(2*gp.const_pi())))
        c=L*co((mp(5)/24)**2)
        z=rl*co(mp(5)/24)
        g=gauss(v,c)
        g2=gauss(v,2*c)
        ec=erfc(self,c,v,z,g)
        c2=2*c
        ec2=erfc(self,c2,v,z*co(gp.sqrt(mp(2))),g2)
        err=[one-ec[0]]+[-d for d in ec[1:]]
        self.W=U={}
        U[0,0]=[-F*il*.5*a for a in ec]
        U[1,0]=[-A[1,0]*(a+d*co(1/gp.sqrt(mp(2)))) for a,d in zip(ec2,times(g,err))]
        V=[v,one,zero,zero]
        U[2,1]=[coef(slope)*z*a for a in times(V,g)]
        if centres is not None: assert np.all(mid+h<7)
        self.chi=chi=cutoff(v,mid<7,one,zero)
        self.Z0=g[0]
        self.endpoint={}
        # H(l,0) values per power of t,l.
        for j in range(7):
            for k in range(j//2+1):
                r=zero
                for (i,m),p in A.items():
                    if i==j and m>=k and (m-k)%2==1-j%2:
                        r=r+p*co(math.comb(m,k)*(-1)**((m-k)//2)*gp.const_pi()**(m-k))
                self.endpoint[j,k]=r
        T=basis(next(iter(W.values())).shape[1]-1,N,ids,centres is not None)
        def convert(u,n):
            y=dot(B(u[None]),T)
            return differentiate(y,mp(float(h)),n)
        e=gauss(v,Poly(np.broadcast_to(np.array([1.,0.])[None,:,None,None],(nc,2,1,1))))
        L2=times(times(V,V),e)
        L0=[a+d for a,d in zip(e,L2)]
        def end(j,k): return self.endpoint.get((j,k),zero)
        for j,k in wakestore.keys(2)+[(j,k) for j in (7,8) for k in range((j-2)//2+1)]:
            if (j,k)==(2,1): continue
            i=j-2
            c0=-end(j,k)
            c2=(end(i,k)*(i*i*.25)-i*(k+1)*end(i,k+1)+(k+1)*(k+2)*end(i,k+2))*bi*bi
            if (j,k) in W:
                t=W[j,k]
                w=convert(t,4)
                n=np.arange(t.shape[1])
                val=dot(B(t),B((-1)**n))
                dv=dot(B(t),mm([(-1)**int(m)*mp(int(m))**2*(int(m)**2-1)*4/243 for m in n]))
                def wrap(y): return Poly(coef(y.m).m,y.r.sum()*(1+1e-12))
                c0=c0-wrap(val)
                c2=c2-wrap(dv)
            else: w=[zero]*4
            U[j,k]=times([a+c0*d+c2*f*.5 for a,d,f in zip(w,L0,L2)],chi)
        self.J=R={i:times(convert(u,2),chi,2) for i,u in J.items()}
        wl=U[0,0][1:]
        u=U[1,0][1:].copy()
        u[0]=u[0]-A[0,1]*bi
        R[1,0]=[L*b*b*.5*p for p in times(wl,wl,2)]
        R[2,0]=[L*b*b*p for p in times(wl,u,2)]
        R[3,1]=[L*b*b*p for p in times(wl,U[2,1][1:],2)]
        self.Q={}
        for key,u in U.items():
            self.Q[key]=[L*b*d+f for d,f in zip(u[1:3],R.get(key,[zero,zero]))]

if __name__=='__main__':
    t0=time.time()
    p=Profiles(sys.argv[1],*map(int,sys.argv[2:5]))
    for i,(k,u) in enumerate(p.W.items()):
        print(k,'max',np.array([mag(z).max() for z in u]),'radius',np.array([z.r.max() for z in u]))
    print('elapsed %.2fs'%(time.time()-t0))
