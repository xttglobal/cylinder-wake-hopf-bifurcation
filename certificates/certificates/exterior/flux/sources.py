"""Positive source enclosures for the three incident observations.
From tools/flux, with assertions enabled and OPENBLAS_NUM_THREADS=1.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from base import Flow
from ball import B,LD,PI,fun,expb
from nets import grid,Nets
import numpy as np,sys,hashlib,time,resource,gmpy2
pad=1.00000001
def hyp(a,b):return np.sqrt(a*a+b*b)*pad
def hull(lo,hi):
    m=(lo+hi)*LD(.5)
    return B(m,np.maximum(m-lo,hi-m).astype(float)*pad+1e-17)
def interval(a):
    return hull(a.lo().min((0,2)),a.hi().max((0,2)))
def table(name,pin):
    assert hashlib.sha256(open(name,'rb').read()).hexdigest()==pin
    f=open(name);next(f);c=next(f).split();assert c[0]=='center'
    a=(np.array(c[1:],float).reshape(3,3)+1e-12)*pad
    z=np.array([l.split()[1:] for l in f if l[0] in 'tg' and float(l.split()[2])<=1600 and float(l.split()[1])<1600],float)
    assert np.isfinite(z).all() and (z>=0).all()
    rr=np.unique(z[:,0]);v=z.reshape(len(rr),-1,z.shape[-1])
    r=np.r_[rr,v[-1,0,1]];y=np.r_[v[0,:,2],v[0,-1,3]]
    assert (v[:,:,0]==r[:-1,None]).all() and (v[:,:,1]==r[1:,None]).all()
    assert (v[:,:,2]==y[:-1]).all() and (v[:,:,3]==y[1:]).all()
    assert r[0]==2 and r[-1]==1600 and y[0]==0 and y[-1]>PI.m+PI.r
    return a,r,y,v[:,:,4:]
def enclosure():
    P=table('source1800.txt','313f82c9c2fd79b0a995599749da4e5ac6a93d073d83547d973f325fa4354a4e')
    Z=table('source10.txt','2036038e7a16050a9521eced361658017093cbba81945ec6ba7f04332104eafe')
    G=table('grad1600.txt','05e6bb350cd7136dbbe2207a8104032555a0bc79c3fcefefa3d6895688f592c3')
    assert np.array_equal(Z[0],G[0])
    r=G[1];y=G[2]
    def prolong(data):
        a,rs,ys,v=data;assert np.array_equal(ys,y) and np.isin(rs,r).all()
        return v[np.searchsorted(rs[1:],r[1:])]
    p=prolong(P);z=prolong(Z);g=G[-1]
    data=np.stack([P[0][:,0],Z[0][:,1],Z[0][:,2]],axis=1)
    A=hyp(*data[:2])
    # Area sources. Use the sharper e derivative on the entire disc.
    d=np.stack([p[:,:,0]+p[:,:,3],z[:,:,1]+z[:,:,4],z[:,:,2]+z[:,:,5]],-1)
    v=A+(d+1e-12)*pad
    w=np.stack([p[:,:,6],g[:,:,1],0.*g[:,:,2]],-1)
    w=(w+1e-12)*pad;w[:,:,2]=5.1e-14
    wall=data[2].copy();wall[2]=5.1e-14
    return A,wall,r,y,v,w
def bound(filename):
    start=time.time()
    A,wall,rr,yy,vel,grad=enclosure()
    F=Flow()
    J=np.load('jet.npz',allow_pickle=False);jx,jt,D=[J[k] for k in ('x','t','limit')]
    assert D.shape==(len(jx)-1,len(jt)-1,5)
    # Use distances between dyadic patch boundaries and all coefficient
    # variations in each rectangle. Subdivide terminal radii after this step.
    ex=np.arange(0,7.4,.0625)
    et=np.rint(yy*F.nth/np.pi*2**18)/2**18
    x,t=grid([F],7.4375,np.r_[ex,jx],np.r_[jt,et])
    fp=Nets(F,x,t)
    ix=np.searchsorted(jx,x[:-1],side='right')-1
    it=np.searchsorted(jt,t[:-1],side='right')-1
    assert np.all(x[1:]<=jx[ix+1]) and np.all(t[1:]<=jt[it+1])
    T=B(t)*PI/LD(F.nth);H=hull(T.lo()[:-1],T.hi()[1:])
    C,S=fun(gmpy2.cos,H,1),fun(gmpy2.sin,H,1)
    R=expb(B(x));assert R.lo()[-1]>1600
    # Enclose the radial and angular ties by allowing both adjacent values.
    rp=np.unique(np.r_[rr, R.m.astype(float)])
    rp=rp[(rp>=2)&(rp<=1600)]
    # angular bins for integrations are the exact t*pi/11.
    iy0=np.maximum(0,np.searchsorted(yy,T.lo()[:-1],side='left')-1)
    iy1=np.minimum(len(yy)-2,np.searchsorted(yy,T.hi()[1:],side='right')-1)
    def widen(Y):
        return np.stack([Y[:,j:k+1].max(axis=1) for j,k in zip(iy0,iy1)],1)
    vel=widen(vel);grad=widen(grad)
    # Bound r*w and each row of r^2*grad w. Stored vector components
    # correspond to the upper half plane. Row norms reflect unchanged.
    val=np.zeros((len(rp)-1,len(t)-1,3))
    print('reference',F.hash,'mesh',len(x)-1,len(t)-1,'radial layers',len(rp)-1,flush=True)
    for i in range(len(x)-1):
        first=max(0,np.searchsorted(rp,R.lo()[i],side='left')-1)
        end=min(len(rp)-1,np.searchsorted(rp,R.hi()[i+1],side='right'))
        if first>=end:continue
        X=hull(LD(x[i]),LD(x[i+1]));E=expb(-X)
        H=fp.jet(i,2);errs=D[ix[i],it].T
        def box(j,k,l):return interval(H[j,k])+B(np.zeros_like(errs[l]),errs[l])
        P,Q,PP,PQ,QQ=[box(*v,j) for j,v in enumerate(((1,0),(0,1),(2,0),(1,1),(0,2)))]
        W=hyp((P+(2*X-1)*E*S).a(),(Q-(1+2*X)*E*C).a())
        B11=PQ-Q+4*X*E*C
        B12=QQ+P+4*X*E*S
        B21=P-PP+4*(X-1)*E*S
        firstrow=hyp((C*B11-S*B21).a(),(C*B12+S*B11).a())
        secondrow=hyp((S*B11+C*B21).a(),(S*B12-C*B11).a())
        v=np.stack([W,firstrow,secondrow],-1)
        val[first:end]=np.maximum(val[first:end],v)
    # The angular endpoints in the C++ table are widened by 1e-13 there.
    assert val.min()>0 and np.isfinite(val).all()
    j=np.searchsorted(rr[1:],rp[1:])
    v=vel[j];g=grad[j]
    w=val[:,:,0,None]/rp[:-1,None,None];dw=val[:,:,1:]/rp[:-1,None,None]**2
    D1,D0=.03,.9
    z=23.49*pad*(w[:,:,None]*g[:,:,None]+dw[:,:,:,None]*v[:,:,None,:])
    cost=np.array([D1,D0,D0*.0024])
    # Keep the individual classes. Their maxima can be at different places.
    z=z/cost*pad
    area=np.diff(rp)[:,None]*rp[1:,None]*((T[1:]-T[:-1]).a()[None,:])
    print('scaled total masses',2*np.sum(z*area[:,:,None,None],axis=(0,1)))
    print('last box',z[-1,0])
    print('wall |a|,g normalized',A/cost,wall/cost)
    with open(filename,'wb') as fh:
        def save(x):np.ascontiguousarray(x,dtype=np.float64).tofile(fh)
        save([len(rp)-1,len(t)-1]);save(rp);save(T.m)
        save(z);save(A/cost*pad);save(wall/cost*pad)
    print('seconds',time.time()-start,'peak KiB',resource.getrusage(0).ru_maxrss)
if __name__=='__main__':bound(sys.argv[1])
