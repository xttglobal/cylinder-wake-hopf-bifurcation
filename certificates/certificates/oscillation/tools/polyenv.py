"""Spline envelope. Subtract F E in the local power basis before taking norms."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np
import gmpy2 as gp
import time, os, ctypes as ct
from polyres import Cell, Poly, P, I, H, mp, LD, UL, l1, mm, analytic, Stored, grid
import far
exppoly=ct.CDLL(os.path.abspath('runs/polyprod.so')).exppoly
exppoly.argtypes=[I,I,I,P,I,I,I,P]
exppoly.restype=None

def exp_wake(d,n=16,cut=-42):
    """P approximates exp(D); with Euler operator E,
    |P-exp(D)| <= exp(l1(D-D0)) (|P0-exp(D0)|+l1(EP-P ED)).
    The Euler defect has zero constant term. Integrate along a radial segment.
    The ball on D is charged separately by the mean value theorem.
    """
    nc,k,x,y=d.m.shape
    assert k==2
    D=d.m.copy()
    v=D[:,0,0,0].copy()
    D[:,0,0,0]=0
    norm=l1(D)
    top=v.astype(float)+norm+d.r+1e-13*(abs(v).astype(float)+norm+d.r)
    act=top>cut
    assert np.all(norm[act]<25)
    ny=1 if y==1 else n
    p=np.zeros((nc,7,n,ny),LD)
    err=np.array([float(gp.exp(mp(t))) for t in np.maximum(top,-650)])*(1+1e-12)
    if np.any(act):
        b=np.ascontiguousarray(d.m[act])
        a=np.zeros_like(p[act])
        exppoly(len(b),x,y,b.ctypes.data,7,n,ny,a.ctypes.data)
        def euler(m):
            deg=sum(np.ogrid[tuple(slice(t) for t in m.shape[1:])])
            r=m*deg
            return Poly(r,UL*l1(r))
        z=euler(a)-Poly(a)*euler(b)
        from resid import mq
        c=mm([gp.exp(mq(u)) for u in v[act]])
        s=np.asarray(abs(c.m-a[:,0,0,0]),float)+c.r
        err[act]=(np.array([float(gp.exp(mp(t))) for t in norm[act]])*(s+l1(z.m)+z.r)+d.r[act]*err[act])*(1+1e-11)
        p[act]=a
    return Poly(p,err)

def constant(nc,v):
    z=mm([v])
    return Poly(np.full((nc,1,1,1),z.m[0],LD),z.r[0])

def power_lam(c,b):
    from resid import mq
    lam,hw=[mq(u) for u in c.lam.m[0,:,0,0]]
    v=[lam**mp(b)]
    for k in range(1,8): v.append(v[-1]*(mp(b)-k+1)/k*hw/lam)
    z=mm(v)
    d=float(abs(v[-1]*hw/lam))
    return Poly(np.broadcast_to(z.m[None,:,None,None],(c.nc,8,1,1)),z.r.sum()+2*d)

def trim(v,k=5,n=12):
    a=v.m[:,:k,:n,:n]
    u=v.m.copy()
    u[:,:k,:n,:n]=0
    return Poly(a,(v.r+l1(u))*(1+1e-13))

def geom(c):
    # For the perturbation only. r times velocity and r² times gradient.
    S,C,M,X=c.S,c.C,c.M,c.X
    sn,cs=2*S*C,C*C-S*S
    a0=M+2*X*M
    a1=2*X*M-M
    a2=3*M-2*X*M
    t=c.pt-a0*C
    x=c.px+a1*S
    a=c.pxt+a1*C-t
    b=c.pxx+a2*S-x
    d=c.ptt+a0*S+x
    return [C*t+S*x,S*t-C*x,cs*a+S*C*(b-d),sn*a+S*S*b+C*C*d,sn*a-C*C*b-S*S*d]

def oseen(c):
    # K_nu includes exp(kappa x_1). Expand through the quadratic term.
    one=constant(c.nc,mp(1))
    S,C=c.S,c.C
    T=c.lam*c.E*.5
    ti=2*power_lam(c,-1)*c.M
    R=c.E*constant(c.nc,1/(4*gp.const_pi()))
    h=T*(one-C)
    G=exp_wake(-h)
    a=trim(G)*power_lam(c,-.5)*constant(c.nc,gp.sqrt(gp.const_pi()))*analytic(c.x,c.hx,c.nc,0,mp('-.5'))
    u=ti*ti
    v=(l1(ti.m)+ti.r)**3
    def approx(p,b): return Poly(p.m,p.r+(l1(a.m)+a.r)*v*b*(1+1e-10))
    a=trim(a)
    k0=approx(a*(one-ti*.125+u*(9/128)),.08)
    k1=approx(a*(one+ti*.375-u*(15/128)),.11)
    D=k1-ti
    z=2*C*D
    # Group the K_1-K_0 cancellation before multiplying by t.
    dq=approx(a*(ti*.5-u*(24/128)),.19)
    return [R*(k0+C*D),R*S*D,R*(T*k0*S*S+(one-2*C*C)*D),
            -R*S*(T*(k1+C*k0)+z),-R*S*(T*((C-one)*k0-dq)+z)],one+2*h

def ratio(f,b,cut=.85):
    # Pointwise bound via tensor grid for cells near the threshold.
    a=l1(f.m)
    z=(a+f.r)/b
    ix=np.flatnonzero(z>cut)
    if len(ix):
        tx,ty=grid(f.m.shape[2]),grid(f.m.shape[3])
        for ids in np.array_split(ix,(len(ix)+4)//5):
            # Bound the Chebyshev grid sup with the actual effective degree,
            # using a smaller total degree when the discarded l1 mass permits.
            v=np.asarray(f.m[ids],float)
            for n in (9,14,21,32):
                w=v[:,:,:n,:n]
                rem=np.maximum(0,a[ids]-abs(w).sum((1,2,3)))+a[ids]*2e-12
                if np.any(rem/b[ids]>.0002) and n<32: continue
                M=min(len(tx),len(ty))
                factor=1-(3.141593*(n-1)/(2*M))**2
                u=abs(tx[:,:n]@w@ty[:,:n].T).sum(1).max((1,2))
                z[ids]=np.minimum(z[ids],(u/factor+rem+a[ids]*2e-12+f.r[ids])/b[ids])
                break
    assert np.isfinite(z).all()
    return z*(1+1e-11)

def envelope(c,F):
    E,G=oseen(c)
    w=geom(c)
    scale=analytic(c.x,c.hx,c.nc,0,mp('.5'))
    inv=analytic(c.x,c.hx,c.nc,0,mp('-.5'))
    rlo=float(gp.exp(c.x-c.hx))*(1-1e-13)
    rhi=float(gp.exp(c.x+c.hx))*(1+1e-13)
    sn=np.array([float(gp.sin(t/2)) for t in c.th-c.ht])
    glow=1+2*23.43999999*rlo*np.maximum(0,sn-1e-14)**2
    z=[]
    for i,k in enumerate([0,1,2,3,2]):
        # r or r^2 times the class allowance after removing F E.
        alpha=(.5,1,1.5,1)[k]
        d=1.1*33.1**2*far.KW[k]*np.sqrt(rlo/(1+rlo))**int(2*alpha)
        v=trim(w[i]-F*E[i])
        if k==1:
            b=np.full(c.nc,d+7/np.sqrt(rhi))
            z.append(ratio(v*scale,b*(1-1e-12)))
        elif k==3:
            b=d+14*glow/(rhi*np.sqrt(rhi))
            z.append(ratio(v*G*inv,b*(1-1e-12)))
        else:
            b=d+(7 if k==0 else 14)*np.sqrt(glow)/rhi
            z.append(np.sqrt(ratio(v*v*G,b*b*(1-1e-12))))
    # Section 12 also asks for the Euclidean length of the two x1 derivatives.
    d=1.1*33.1**2*far.KW[2]*np.sqrt(rlo/(1+rlo))**3
    b=d+14*np.sqrt(glow)/rhi
    u,v=[trim(w[i]-F*E[i]) for i in [2,4]]
    z.append(np.sqrt(ratio((u*u+v*v)*G,b*b*(1-1e-12))))
    return np.array(z)

def check(S,els,center=False,F0=None):
    from resid import mq
    hw=0 if center else H
    assert center or (LD(S.lc)-H<LD('23.44') and LD(S.lc)+H>LD('23.49'))
    assert S.glob==5
    v=[mq(LD(a[-S.glob]))*mq(LD(hw))**k for k,a in enumerate(S.C)]
    if F0 is not None: v=[mp(F0)]
    f=mm(v)
    assert (abs(f.m).sum()+f.r.sum())*(1+1e-12)<33.1
    t0=time.time()
    worst=0.
    for e in els:
        c=Cell(S,e,hw)
        F=Poly(np.broadcast_to(f.m[None,:,None,None],(c.nc,len(v),1,1)),f.r.sum()*(1+1e-12))
        z=envelope(c,F)
        worst=max(worst,z.max())
        print('e%d r %.6g ratio'% (e,np.exp(S.bx[e])),np.round(z.max(1),7),'arg',z.argmax(1),'%.2fs'%(time.time()-t0),flush=True)
    print('envelope max %.10g'%worst)
    return worst

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('stored')
    p.add_argument('elements',nargs='*',type=int)
    p.add_argument('--center',action='store_true')
    p.add_argument('--F')
    a=p.parse_args()
    S=Stored(a.stored)
    els=a.elements or np.flatnonzero(S.bx[1:]>=np.log(1600)-1e-12)
    assert check(S,els,a.center,a.F)<=1
