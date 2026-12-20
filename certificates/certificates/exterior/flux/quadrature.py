"""Spatial Gauss nodes for the whole rotating chart.
One-variable ellipse bounds use the actual coefficients of the witness.
"""
import numpy as np
from ball import B,stack
pad=1.00001
def cert_order(B,goal,rho):
    # Invert the geometric error test by comparison with checked powers.
    assert 2<=rho<=400 and np.all(goal>0)
    powers=np.multiply.accumulate(np.r_[1.,np.full(64,rho)])
    v=4.01*np.maximum(B,1.e-50)/goal
    r=np.searchsorted(powers,v.max(axis=1),side='left')
    assert np.all((r>64)|(powers[np.minimum(r,64)]>=v.max(axis=1)))
    return r
def ex(x):
    # Absolute x <= 130. Bound relative error by 5e-12, including squaring.
    assert np.max(np.abs(x),initial=0)<130
    h=x/512
    z=1.
    for j in range(16,0,-1):z=1.+h*(z/j)
    for j in range(9):z=z*z
    return z
def sincos(x,j):
    # Direct real Taylor series through degrees 30 and 31.
    assert np.max(np.abs(x),initial=0)<3.2
    v=x*x;z=1.
    for i in range(30+j,1,-2):z=1.-z*v/(i*(i-1))
    return z*x if j else z
def sin(x):return sincos(x,1)
def cos(x):return sincos(x,0)
def powers(rho,n):
    return np.multiply.accumulate(np.r_[1.,np.full(n-1,rho)])

def geometry(box,ids,cfg,axis,rho):
    a,h,d,sc=cfg[:4]
    x,z,y,t=box[:,8:,0].T
    inside=ids[:,2].astype(bool)
    ell=(rho+1/rho)*.25
    w=(z-x if axis==0 else t-y)*ell+1.e-10
    w0=np.minimum(w,.81)
    if len(cfg)==5:
        return w0,w<=.75,w*0+1,w*0,w*0
    r=ex(z);r0=ex(x)
    rc=ex((x+z)*.5) if axis==0 else r
    rm=rc if axis==0 else r0
    m=(t+y)*.5
    ang=np.maximum(0.,(np.maximum(y,-t) if axis==0 else np.abs(m))-1.e-11)
    gap=np.maximum(0.,1600+d-rc-2.e-8)
    chord=2*np.sqrt((1600+d)*rm)*np.maximum(sin(.5*ang)-1.e-12,0.)
    D=np.sqrt(gap*gap+chord*chord)*.999999
    delta=rc*w0*ex(w0)*pad
    # Y=(target-r cos theta) sin gamma - r sin theta cos gamma.
    ac=abs(a)+h+1.e-10
    sr=(np.minimum(abs(sin(y)),abs(sin(t))) if axis==0 else abs(sin(m)))
    cr=(np.minimum(cos(y),cos(t)) if axis==0 else cos(m))
    yr=rm*sr*(1-ac**2/2)-np.maximum(0.,1600+d-np.minimum(cr*rm,cr*rc))*ac-2.e-7
    srh=np.minimum(1.,ac+abs(sin(m))+.5*(t-y)+1.e-11)
    dy=delta if axis==1 else delta*srh
    good=(w<=.75)&((~inside)|(delta<=.39*D))
    lo=np.maximum(D,1.e-10)*np.sqrt(np.maximum(.21,1-2*delta/np.maximum(D,1.e-10)))*.999999
    high=np.where(yr>5*dy,0.,11.75*dy**2/lo)*inside
    good&=(high<35.)
    return w0,good,lo,np.minimum(high,35.),delta/lo
def refine(box,ids,cfg):
    saved=[];tags=[]
    for j in range(22):
        parts=[];tt=[]
        for axis in range(2):
            w,ok,lo,h,k=geometry(box,ids,cfg,axis,3.)
            sel=(~ok)|(h>7.)
            if not np.any(sel):continue
            left=box[sel];right=left.copy()
            a=8+2*axis
            m=(left[:,a,0]+left[:,a+1,0])*.5
            left[:,a+1,0]=right[:,a,0]=m
            left[:,a+1,1]=right[:,a,1]=0.
            parts.extend((left,right));tt.extend((ids[sel],ids[sel]))
            box=box[~sel];ids=ids[~sel]
        saved.append(box);tags.append(ids)
        if not parts:break
        box=np.concatenate(parts);ids=np.concatenate(tt)
    else:raise ValueError('insufficient splits')
    return np.concatenate(saved),np.concatenate(tags)
def trial_bounds(F,A):
    from cover_angle import yball,knot_ball
    X,Y=knot_ball(F['X']),yball(F['Y'])
    dx=X[1:]-X[:-1];dy=Y[1:]-Y[:-1]
    co=A['co']
    s=B(co[:,:,:16].reshape(len(dx.m),len(dy.m),4,4,-1))
    def herm(v,h):
        h=h/3
        return stack([v[:,:,0],v[:,:,0]+v[:,:,1]*h,v[:,:,2]-v[:,:,3]*h,v[:,:,2]],2)
    net=herm(herm(s,dx[:,None,None,None]).tr(0,1,3,2,4),dy[None,:,None,None]).tr(0,1,3,2,4)
    def ds(a):return (a[:,:,1:]-a[:,:,:-1])*(a.shape[2]-1)/dx[:,None,None,None,None]
    def dt(a):return (a[:,:,:,1:]-a[:,:,:,:-1])*(a.shape[3]-1)/dy[None,:,None,None,None]
    q,t=ds(net),dt(net)
    # Last axis combines powers and row components. Sum both into one bound.
    def price(v):return v.a().sum(-1).max((2,3)).ravel()*pad
    return np.stack([price(v) for v in (q,t,ds(q),dt(q),dt(t))])
def prepare(F,A,box,ids):
    j,k,inside,wall,fluid=ids.T
    z=trial_bounds(F,A)[:,j]
    f=abs(F['co']).reshape(-1,5,9,9)
    p=abs(A['p']).sum((-1,-2)).reshape(-1,2,8,8).max(1)
    fl=abs(A['co'][:,:,16:]).sum((-1,-2)).reshape(-1,2,9)[j]
    return z,f,p,fl
def mag(data,box,ids,cfg,axis,rho):
    j,k,inside,wall,fluid=ids.T
    z0,f,p,fl=data
    X,Z,Y,T,U,V,W,D,x,z,y,t=box[:,:,0].T
    dx,dy=Z-X-1.e-13,T-Y-1.e-13
    w,good,lo,high,rat=geometry(box,ids,cfg,axis,rho)
    b=(rho+1/rho)/2
    r=ex(z+w)
    e=ex(-x+w)
    cs=ex(w)
    
    if axis==0:
        t1=z0[0]*b**2+z0[1]*b**3
        t2=z0[2]*b+2*z0[3]*b**2+z0[4]*b**3
    else:
        t1=z0[0]*b**3+z0[1]*b**2
        t2=z0[2]*b**3+2*z0[3]*b**2+z0[4]*b
    Z=1.01*cs*e*t1
    grad=2.1*cs*e*(t1+t2)
    coeff=(f.sum(3-axis)@((powers(rho,9)+powers(1/rho,9))/2))[k]
    ww=coeff[:,:2].max(1)+cs*e*(2*(z+w)+1)
    dw=coeff[:,2:].max(1)+cs*e*(2*(z+w)+3)
    H=fl[:,:,:5].max((1,2))
    flux=(24*rho*rho*H*(1/dx+1/dy)+b*(fl[:,:,5:7].max((1,2))/dy+fl[:,:,7:].max((1,2))/dx))
    div=(p.sum(2-axis)@(powers(rho,8)))[j]
    flux+=div*(dx+dy)*rho
    div+=fl[:,:,5:].sum(2).max(1)/(dx*dy)
    # Kernel in the physical frame and rotation back into the chart.
    sc=1./cfg[3];n=3.1
    kk=.030*ex(high)/np.sqrt(lo)
    D=kk+.007*(1+ex(high))/lo
    phi=sc*2*(11.75*(1+n)**2*D+(1+3*n*n)*D/lo)*inside
    # On wall panels the complex source has norm < 5, target distance > 1590.
    # Bounds include both the stream and the differentiated cut-off.
    lift=wall*sc*1.e5
    dlift=wall*sc*1.e8
    if len(cfg)==5:
        degree=cfg[4]
        phi=1.001*inside*ex(degree*inside*np.maximum(0.,z-7.377758908227872+w+1.e-10))
        lift=wall*1.e6
        dlift=wall*1.e9
    Z=Z+lift
    P=24*(phi+Z)*fluid
    stress=grad+dlift+24*r*cs*Z+P*ww+flux
    out=np.stack([2*grad,6*cs*stress,2*(4*cs**2*P*(dw+ww)+div),2*P],1)
    return np.where(good[:,None],out*1.001,np.inf)
def choose(F,A,box,ids,cfg):
    data=prepare(F,A,box,ids)
    area=np.prod(box[:,[9,11],0]-box[:,[8,10],0]+1.e-13,axis=1)
    assert np.min(area)>0
    na=area*len(ids)
    goal=np.stack([.025/np.sqrt(na),.03/np.sqrt(na),.006/na,.001/np.sqrt(na)],1)
    best=np.zeros(len(ids))
    for axis in range(2):
        n=np.full(len(ids),1000.)
        for rho in (2.,3.,4.,6.,9.,14.,22.,35.,55.,90.,150.,250.,400.):
            B=mag(data,box,ids,cfg,axis,rho)
            # 4 in each direction pays for both squared Gauss errors.
            r=cert_order(B,goal,rho)
            n=np.minimum(n,r)
        best=np.maximum(best,n)
    n=np.maximum(8,np.ceil(best)).astype(int)
    print('adaptive',len(n),'orders',np.percentile(n,[0,50,90,99,100]),'nodes',np.sum(n*n),flush=True)
    assert n.max()<=64
    return n,area,goal
