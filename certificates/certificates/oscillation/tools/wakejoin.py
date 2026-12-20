"""Junction by blending the stream function and Bernoulli pressure in log r."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import math, time, sys, ctypes as ct, os
import numpy as np
import gmpy2 as gp
from polyres import B, LD, UL, I, P, mp, mm, Poly, pack, dot, Cell, Stored, l1
from wakepoly import Profiles, mag
from wakeres import derivs
from polyenv import trim

compose=ct.CDLL(os.path.abspath('runs/polyprod.so')).polycompose
compose.argtypes=[I,I,I,I,I,P,P,P,P]
compose.restype=None
N=18

def weights(c,keys):
    """Powers of t and log r on the radial cell."""
    X,h=c.x,c.hx
    W=[]
    tail=[]
    for j,k in keys:
        a=-mp(j)/2
        L=[math.comb(k,i)*X**(k-i)*h**i for i in range(k+1)]
        E=[gp.exp(a*X)]
        for i in range(1,N): E.append(E[-1]*a*h/i)
        W.append(np.convolve(E,L)[:N])
        # Taylor remainder by Cauchy on radius one.
        tail.append(float(gp.exp(a*X+abs(a))*(X+1)**k*h**N/(1-h)))
    return mm(W),np.array(tail)*(1+1e-12)

def mapping(c,ix,h):
    # V=(v-v0)/h = a(X)+b(X)T. Midpoint v0 is an exact dyadic.
    M=mp(12)/5*gp.exp(c.x/2)
    v=c.th[ix]*M
    hv=c.ht[ix]*M
    centres=np.array([int(gp.floor(u*2**32)) for u in v])
    P=[mp(1)]
    for k in range(1,N): P.append(P[-1]*c.hx/(2*k))
    ab=mm(np.stack([np.outer(v,P),np.outer(hv,P)],axis=1)/h)
    ab.m[:,0,0]-=centres.astype(LD)/(2**32*LD(h))
    # Subtraction is exact by Sterbenz. Both norms must be <=1.
    loss=ab.r.sum((1,2))+(np.asarray(v+hv,float)/float(h))*1e-35
    assert np.max(ab.m.sum((1,2))+loss)<.99999 and np.min(ab.m)>=0
    return centres,ab.m,loss*(1+1e-12)

def change(s,V,r):
    nc,nk,nv,nx=s.m.shape
    assert nx==N and s.m.flags.c_contiguous and V.flags.c_contiguous
    y=np.zeros((nc,nk,N,N),LD)
    loss=np.empty(nc)
    compose(nc,nk,nv,nx,N,s.m.ctypes.data,V.ctypes.data,y.ctypes.data,loss.ctypes.data)
    return Poly(y,(loss+s.r+nv*l1(s.m)*r)*(1+1e-12))

def expand(c,d,V,r):
    w,tail=weights(c,list(d))
    nk,nv=8,22
    A=np.zeros((len(V),nk,nv,len(d)),LD)
    e=np.zeros(len(V))
    for i,p in enumerate(d.values()):
        v=trim(p,nk,nv)
        _,k,n,_=v.m.shape
        A[:,:k,:n,i]=v.m[:,:,:,0]
        e+=v.r*(w.a()[i].sum()+tail[i])+l1(v.m)*tail[i]
    # For coefficient errors computed by dot, the sum over input k,v
    # has already been taken for the discarded terms.
    p=pack(dot(B(A),w))
    return change(Poly(p.m,(p.r+e)*(1+1e-12)),V,r)

def packet(c,file,ix,scale=1):
    centres,V,r=mapping(c,ix,mp('.25'))
    p=Profiles(file,N=2,centres=centres,scale=scale)
    p.t=1  # shift acts on indices only, there is no remainder
    w,d,g,h,x,y,a,_,_=derivs(p)
    # No radial cutoff in this routine. The angular cutoff is constant.
    values={'p':w.d,'px':x.d,'pxx':a.d,'pt':(d*p.b).shift(-1).d,
            'pxt':(y*p.b).shift(-1).d,'ptt':(g*(p.b*p.b)).shift(-2).d,
            'q':{(j+1,k):v[0] for (j,k),v in p.Q.items()}}
    return {key:expand(c,t,V,r) for key,t in values.items()}

def harmonic(c,p,ix):
    # Truncated Taylor series of the holomorphic potential in x+i theta.
    # Delay multiplication by the parameter coefficients to the last step.
    n=len(ix)
    d=20
    items=list(p.A.items())
    V=[]
    radius=mp(4)
    tail=0.
    centre=np.array([gp.mpc(c.x,t) for t in c.th[ix]])
    for (j,k),u in items:
        a=-mp(j)/2
        z=centre-gp.mpc(0,gp.const_pi())
        base=np.array([gp.exp(a*t) for t in centre])*(1 if j%2 else gp.mpc(0,1))
        E=[mp(1)]
        for l in range(1,d+2): E.append(E[-1]*a/l)
        Q=[math.comb(k,i)*z**(k-i) for i in range(k+1)]
        row=[]
        for m in range(d+2):
            y=sum(Q[i]*E[m-i] for i in range(min(k,m)+1))
            row.append(base*y)
        V.append(np.stack(row,1))
        # Cauchy bound on h, h' and h'' on the disc of radius four.
        tail+=float(gp.exp(a*(c.x-radius))*(c.x+gp.const_pi()+radius)**k)*mag(u).max()*25
    V=np.stack(V,2)
    K=8
    A=np.zeros((len(items),K),LD)
    rad=[]
    for i,(_,u) in enumerate(items):
        t=trim(u,K,1)
        A[i,:t.m.shape[1]]=t.m[0,:,0,0]
        rad.append(t.r[0])
    def coeff(V):
        b=mm(V)
        # Overcharge each parameter coefficient by the row radius.
        return dot(b,B(A,np.array(rad)[:,None]))
    R,I=[coeff([[ [getattr(t,r) for t in y] for y in x] for x in V]) for r in ['real','imag']]
    x,y=np.tril_indices(d)
    i=x-y
    j=y
    # h^(a) from the coefficients of h, multiplied by (n+a)!/n!.
    b=mm([[math.comb(int(m),int(k))*c.hx**int(m-k)*h**int(k) for m,k in zip(x,y)] for h in c.ht[ix]])
    rho=(np.asarray(c.ht[ix],float)+float(c.hx))/4
    assert rho.max()<.1
    def term(order,im=False):
        w=(j+int(im))%4
        z1=R[:,x+order,:]
        z2=I[:,x+order,:]
        a1=np.where((w%2)[None,:,None]==0,z1.m,z2.m)
        a2=np.where((w%2)[None,:,None]==0,z1.r,z2.r)
        vec=B(a1,a2)*b[:,:,None]
        f=np.array([math.perm(int(v)+order,order) for v in x],LD)
        vec=vec*(f*np.array([1,-1,-1,1])[w])[None,:,None]
        u=np.zeros((n,K,d,d),LD)
        u[:,:,i,j]=vec.m.transpose(0,2,1)
        return Poly(u,(vec.r.sum((1,2))+tail*rho**d/(1-rho))*(1+1e-11))
    xx=term(2)
    return dict(p=term(0),px=term(1),pt=term(1,True),pxx=xx,ptt=-xx,pxt=term(2,True))

def far_packet(p):
    # On 6<=v<=9: 160000<=r<=500000, t<=1/400, 1/t<710, log r<14.
    w,d,g,_,x,y,a,_,_=derivs(p)
    def scale(f): return sum(mag(z)/400**j*14**k for (j,k),z in f.items()).max()*(1+1e-10)
    m=710*2.4
    return dict(p=scale(w.d),px=scale(x.d),pxx=scale(a.d),pt=scale(d.d)*m,
                pxt=scale(y.d)*m,ptt=scale(g.d)*m*m,q=scale({i:y[0] for i,y in p.Q.items()})/400)

def spline(c):
    a=c.M+2*c.X*c.M
    b=2*c.X*c.M-c.M
    d=3*c.M-2*c.X*c.M
    return dict(p=c.p-a*c.S,px=c.px+b*c.S,pt=c.pt-a*c.C,
                pxx=c.pxx+d*c.S,ptt=c.ptt+a*c.S,pxt=c.pxt+b*c.C,q=c.q)

def v_lower(c):
    return np.asarray((c.th-c.ht)*gp.exp((c.x-c.hx)/2)*(mp(12)/5),float)*(1-1e-13)

def mismatch(c,file,p,center=False,control=False,sample=None):
    s=spline(c)
    n=c.nc
    ix=np.arange(n) if sample is None else np.asarray(sample)
    h=harmonic(c,p,ix)
    vmin=v_lower(c)
    ix0=np.where(vmin[ix]<6)[0]
    pk=packet(c,file,ix[ix0],scale=p.scale) if len(ix0) else {}
    lim=far_packet(p)
    out={}
    for k,f in s.items():
        a=Poly(-f.m[ix],f.r[ix])
        if k in h: a=a+h[k]
        if control and k=='q': a.m[:,0,0,0]+=LD('1e-10')
        def sup(t): return mag(Poly(t.m[:,:1],t.r)) if center else mag(t)
        zero=np.where(vmin[ix]>=9,1e-21,lim[k]+1e-21)
        z=sup(a)+zero
        if len(ix0): z[ix0]=sup(Poly(a.m[ix0],a.r[ix0])+pk[k])
        out[k]=z*(1+1e-11)
    return s,out,ix

def blend(c,s,d,ix,xa,xb,details=True,per_cell=False):
    from resid import Iv,envlow
    h=float(xb-xa)
    # Localize the derivatives of smoothstep to this radial strip.
    assert h>.1
    z=min(.5,(float(c.x+c.hx)-xa)/h+1e-12,(xb-float(c.x-c.hx))/h+1e-12)
    assert 0<z<=.5
    A=30*z*z*(1-z)**2/h
    w=min(z,(3-math.sqrt(3))/6)
    B=60*w*(1-w)*(1-2*w)/h**2
    C=60/h**3
    lo,hi=[float(gp.exp(u)) for u in (c.x-c.hx,c.x+c.hx)]
    assert lo>160000.01 and hi<499999.99
    sn=mag(c.S)[ix]
    cs=mag(c.C)[ix]
    L=23.516 if c.lam.m[0,1,0,0]>.03 else 23.49
    t=c.knots*np.pi/c.knots[-1]
    den=np.array(envlow(Iv(lo*(1-1e-13),hi*(1+1e-13)),
              Iv(t[:-1]*(1-1e-13),t[1:]*(1+1e-13)),Iv(23.43999999,23.49000001)))[:,ix]
    a,x,y,b,g,h,q=[d[k] for k in ('p','px','pt','pxx','ptt','pxt','q')]
    delta=(b+g)/lo**2
    Z=mag(c.M2*c.L+c.M3*c.S*4)[ix]+delta
    X=mag(s['px'])[ix]+x
    T=mag(s['pt'])[ix]+y
    E=(2*A*x+B*a)/lo**2
    Ex=(2*A*b+3*B*x+C*a)/lo**2+2*E
    Et=(2*A*h+B*y)/lo**2
    terms=[(A*q,0),(.25*L*delta*x,.25*L*delta*y),
           (L*Z*A*a,0),(L*E*(X+A*a),L*E*T),(Et,Ex+A*delta)]
    def ratio(u,v): return np.maximum((cs*u+sn*v)/den[0],(sn*u+cs*v)/den[1])
    u,v=np.sum(np.array([np.broadcast_arrays(*z) for z in terms]),axis=0)
    # The uniform stream contributes r(sin theta, cos theta) before
    # rotating to Cartesian components, hence exactly (0,r) afterwards.
    m=np.maximum((cs*u+sn*v)/den[0],(sn*u+cs*v+L*E*hi)/den[1])*(1+1e-9)
    # Extra interpolated velocity and gradient, scaled by r and r².
    # Every class allowance in those units is above .0006 for this r.
    de=np.maximum(A*a,np.sqrt(2*(A*y)**2+(2*A*x+(A+B)*a)**2+(A*a)**2))/.0006
    k=m.argmax()
    if details:
        pieces=[ratio(*z) for z in terms]+[L*E*hi/den[1]]
        print('extra %.4e at cell %d angle %.6g v %.5g, terms'%(m[k],ix[k],c.th[ix[k]],float(c.th[ix[k]])*2.4*np.sqrt(lo)),
              np.array([z[k] for z in pieces]),'jet differences',np.array([w[k] for w in d.values()]),flush=True)
        print('max by term',np.array([z.max() for z in pieces]),'extra envelope %.4g'%de.max(),flush=True)
    return (m if per_cell else m.max()),de.max()*(1+1e-9)

def run(f,file,start,end,els,center=False,control=False,sample=None):
    S=Stored(f)
    p=Profiles(file,8,6,9)
    if not center:
        import wakestore
        gl,lc,_,src=wakestore.read(file)
        assert np.array_equal(gl,S.C[:,-5:]) and lc==S.lc and src!='demo'
    worst=np.zeros(2)
    t=time.time()
    for e in els:
        c=Cell(S,e,0 if center else LD('.02500000001'))
        s,d,ix=mismatch(c,file,p,center,control,sample)
        r=blend(c,s,d,ix,S.bx[start],S.bx[end])
        worst=np.maximum(worst,r)
        print('e%d elapsed %.2fs'%(e,time.time()-t),flush=True)
    print('maximum extra m %.6g, envelope %.6g'%tuple(worst),flush=True)
    return worst

if __name__=='__main__':
    import argparse
    a=argparse.ArgumentParser()
    a.add_argument('stored')
    a.add_argument('profiles')
    a.add_argument('start',type=int)
    a.add_argument('end',type=int)
    a.add_argument('elements',type=int,nargs='*')
    a.add_argument('--center',action='store_true')
    a.add_argument('--control',action='store_true')
    a.add_argument('--sample',type=int,nargs='*')
    k=a.parse_args()
    run(k.stored,k.profiles,k.start,k.end,k.elements or range(k.start,k.end),k.center,k.control,k.sample)
