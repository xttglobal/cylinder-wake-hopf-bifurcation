"""Real parameter derivatives of the exterior stream (variation of the transport, Section 11 of the paper).
All signed calculations use ball arithmetic. The positive formulas have a
single final guard, shared with transport.py. No wake construction is imported.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import math
import numpy as np
from ball import B, LD, PI, expb
from patches import power

T,L,Z = .002365,12.096,12.096+3.141593
CP,CPP = 3.56,20.81       # derivatives of the radial joining weight


def read(file,G):
    with np.load(file) as z:
        assert float(z['lc'])==G.lam and int(z['blend'])==167
        assert expb(B(G.bx[167])).lo()>179000 and 179000*T*T>1
        assert expb(B(LD(L))).lo()>179000 and expb(B(LD(12))).hi()<179000
        assert G.bx[-1]-G.bx[167]>.5273
        C,z=z['globals'][:,0],z['data']
    assert z.shape==(7,2295) and C.shape==(6,)
    assert np.isfinite(z).all() and np.isfinite(C).all()
    assert max(abs(z).max(),abs(C).max())<10000
    assert G.lam==23.465 and len(G.bx)==175 and len(G.u)==6
    keys=[(j,k) for j in range(2,7) for k in range(j//2+1)]
    wk=[i for i in keys if i!=(2,1)]
    jk=[i for i in keys if i[0]>=3 and i!=(3,1)]
    # 40 > 1/H_b, and |h_lambda| < H_b. Keep the n=0 terms
    # of s_f, F and lambda-dependent elementary profiles separately.
    slope=(abs(z[1:]).astype(float)*np.arange(1,7)[:,None]).sum(0)*40+1e-270
    A=dict(zip(keys,slope[1:]))
    D=slope[1+len(keys):].reshape(len(wk)+len(jk),95)
    n=np.arange(95)
    W={i:[d.sum(),(d*n*n).sum()*(2/9),(d*n*n*(n*n-1)).sum()*(4/243)]
       for i,d in zip(wk,D)}
    sf,ds=abs(z[:,0]).astype(float).sum()+1e-270,slope[0]
    h=B(LD(0),.02500000000001)
    lam=B(G.lam)+h
    F=sum((B(C[k])*power(h,k) for k in range(1,6)),B(C[0]))
    dF=sum((B(C[k])*LD(k)*power(h,k-1) for k in range(2,6)),B(C[1]))
    c=F/(lam*LD(2))
    dc=(dF-LD(2)*c)/(lam*LD(2))
    d=(PI*LD(2)).sqrt()*LD(4)*lam.sqrt()*lam
    a=-F*F/d
    da=-F*dF*LD(2)/d-a*LD(1.5)/lam
    A[0,1]=(dc/PI).a()
    A[1,0]=da.a()
    assert max(c.a(),dc.a(),a.a(),da.a(),sf,ds)<1.99
    return A,W,lam,c,dc,a.a(),sf,ds


def harmonic(A):
    # Unscaled gradient |r u|, either column |r^2 grad u|. Save the
    # j>=1 stream and first derivative for the join against H_0.
    u,d,w,du=0.,0.,0.,0.
    for (j,k),q in A.items():
        h,a=q*power(T,j),.5*j
        z=lambda i:power(Z,i)
        r=h*(a*z(k)+k*z(k-1))
        u+=r
        d+=h*((a*a+a)*z(k)+(2*a+1)*k*z(k-1)+k*(k-1)*z(k-2))
        if j:
            w+=h*z(k)
            du+=r
    q,s=1+T*T,T*T+2*23.49
    return np.array([u*np.sqrt(s*q),u*q,d*q*np.sqrt(s*q),d*s*q,d*q*np.sqrt(s*q)]),w,du


def packet_rows(v,pt,px,A,Bx,D):
    V,q=v/2.4,1+T*T
    u,v2=pt+T*T*V*px,px+V*pt
    e=A+V*(T*T*Bx+D)
    f=2*V*A+Bx+V*V*D
    g=2*T*T*V*A+T*T*T*T*V*V*Bx+D
    S=1+2.04*v*v
    return np.array([u*np.sqrt(S*q),v2*q,np.sqrt(e*e+T*T*f*f+1e-280)*q*np.sqrt(S*q),
                     g*S*q,e*q*np.sqrt(S*q)]).max(1)


def packet(A,W,lam,c,dc,aa,sf,ds):
    # Split at 7, 9. All higher Chebyshev terms use global derivative
    # bounds. The leading Gaussian retains sign inside the local brackets.
    N=64
    vl=np.arange(9*N)/N
    v=vl+1/N
    s=lam.sqrt()*LD(5)/LD(24)
    s0=s.hi()
    assert s.lo()>1 and s0<1.02
    y=s*B(vl+.5/N,.5/N)
    Y=v*s0
    G=expb(B(-vl*vl)).hi()
    M=LD(2)/PI.sqrt()
    c1=c/(LD(2)*lam)
    P={(0,0):[(dc.a()+M.hi()*c1.a()*Y)*G,
              (dc+c1*(1-LD(2)*y*y)).a()*M.hi()*s0*G,
              (-LD(2)*y*dc+c1*(-LD(6)*y+LD(4)*y*y*y)).a()*M.hi()*s0*s0*G]}
    # Absolute derivatives through order three of exp(-a*y^2)
    # and erfc(sqrt(a)*y), at a=1,2.
    def gaussian(a):
        t=2*a*Y
        g=G if a==1 else G*G
        return [g,t*g,(t*t+2*a)*g,(t*t*t+6*a*t)*g]
    def erfc(a):
        g=gaussian(a)
        return [g[0]]+[np.sqrt(a)*M.hi()*u for u in g[:3]]
    def product(d,e,i):
        return sum(math.comb(i,h)*d[h]*e[i-h] for h in range(i+1))
    ga,ef,e2=gaussian(1),erfc(1),erfc(2)
    ef[0]=1.
    f=[e2[i]+product(ga,ef,i)/np.sqrt(2) for i in range(4)]
    h=[product([Y,1,0,0],ga,i) for i in range(4)]
    for key,u,da,a in [((1,0),f,A[1,0],aa),((2,1),h,ds,sf)]:
        P[key]=[power(s0,i)*(da*u[i]+a/(2*23.44)*(i*u[i]+Y*u[i+1])) for i in range(3)]
    def end(j,k):
        return sum(a*math.comb(m,k)*power(3.141593,m-k)
                   for (i,m),a in A.items() if i==j and m>=k)
    # Corrections on the Chebyshev profiles. ga (at Y >= v)
    # is also an upper envelope for the derivatives at v.
    L2=[product([v*v,2*v,2,0],ga,i) for i in range(3)]
    L0=[ga[i]+L2[i] for i in range(3)]
    for j,k in list(W)+[(j,k) for j in (7,8) for k in range((j-2)//2+1)]:
        i=j-2
        w=W.get((j,k),[0.,0.,0.])
        e0=w[0]+end(j,k)
        e2=w[2]+(i*i*.25*end(i,k)+i*(k+1)*end(i,k+1)
                 +(k+1)*(k+2)*end(i,k+2))*(25/144)
        z=[w[m]+e0*L0[m]+.5*e2*L2[m] for m in range(3)]
        cut=[1.,(vl>=7).astype(float),2.*(vl>=7)]
        P[j,k]=[product(cut,z,m) for m in range(3)]
    w=d=g=x=b=a=rest=0.
    for (j,k),(p,q,r) in P.items():
        h=power(T,j)*power(L,k)
        l=.5*j+k/12
        w=w+h*p
        if j: rest=rest+h*p
        d=d+h*q
        g=g+h*r
        x=x+h*(.5*v*q+l*p)
        a=a+h*(.5*v*r+(l+.5)*q)
        b=b+h*(.25*v*v*r+(l+.25)*v*q+(l*l+l)*p)
    pure=packet_rows(v,2.4*d,x,2.4*a,b,2.4*2.4*g+T*T*x)
    join=packet_rows(v,0,CP*w,2.4*CP*d,2*CP*x+(CPP+CP)*w,T*T*CP*w)
    assert dc.lo()>0 and c.hi()<0
    return pure,join,CP*rest.max()*(1+T*T)
