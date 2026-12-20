"""Validate one angular bundle from the *same* pinned co,err and jet arrays
as chart_flow.py produces. Only accepts longitudinal derivative pairs."""
from cover_angle import grids,call
from quadrature import refine,choose
import numpy as np,ctypes as C,sys,os,time,resource,mpmath as mp
def input_checks(F,A):
    X,Y=A['X'],A['Y']
    for k in ('X','Y','gamma'):assert np.array_equal(A[k],F[k])
    assert X[0]==0 and 9<X[-1]<10 and Y[0]==-np.pi and Y[-1]==np.pi
    assert min(np.diff(X))>1.e-6 and min(np.diff(Y))>1.e-6 and 0 in Y
    x,y=F['x'],F['y'];a,h=F['gamma'];arcs=F['arcs']
    assert min(np.diff(x))>1.e-8 and min(np.diff(y))>1.e-8
    assert 0<h<=.005 and abs(a)+h<.05
    assert (arcs[:,0]<y[:-1]+a-h-1.e-11).all()
    assert (arcs[:,1]>y[1:]+a+h+1.e-11).all()
    assert np.array_equal(A['rows'],[2,3])
    d=float(A['d']);den=A['den']
    assert .18<d<1 and 0<min(den)<=max(den)<1
    iv=mp.iv;iv.prec=192
    r=1600+iv.mpf(d)
    hp=iv.mpf('4.5')*iv.mpf(d)**(iv.log(iv.mpf('4.5')/80)/iv.log(20))
    L=iv.mpf('23.49')*r*(iv.mpf(abs(a))+iv.mpf(h))**2/2
    lower=iv.mpf('1.1')*iv.mpf('5.2205')*hp/((1+r)*iv.sqrt((1+r)*(1+L)))
    assert lower.a>float(max(den))
    co,p=A['co'],A['p'];m,n=co.shape[:2]
    assert (m,n)==(len(X)-1,len(Y)-1)
    assert co.shape==(m,n,34,6,2) and p.shape==(m,n,2,8,8,6,2)
    assert np.max(abs(co))<1.e10 and np.max(abs(p))<1.e10
    eq=np.array_equal
    s=co[:,:,:16].reshape(m,n,4,4,-1)
    assert eq(s[1:,:,:2],s[:-1,:,2:]) and eq(s[:,1:,:,:2],s[:,:-1,:,2:])
    assert eq(s[:,0,:,:2],s[:,-1,:,2:])
    assert not (s[0,:,:2].any() or s[-1,:,2:].any())
    for k in (16,25):
        v=co[:,:,k:k+9]
        assert eq(v[1:,:,0],v[:-1,:,4]) and eq(v[1:,:,5],v[:-1,:,6])
        assert not (v[-1,:,4].any() or v[-1,:,6].any())
        for j,l in ((1,3),(7,8)):
            assert eq(v[:,1:,j],v[:,:-1,l]) and eq(v[:,0,j],v[:,-1,l])
    return co,p
def check(afile,bfile,kfile,so):
    t=time.time()
    F,A=np.load(afile,allow_pickle=False),np.load(bfile,allow_pickle=False)
    co,p=input_checks(F,A);K=np.load(kfile,allow_pickle=False)['bessel']
    fn=C.CDLL(so).angular
    fn.restype=None;fn.argtypes=[C.c_int]*2+[C.c_void_p]*2+[C.c_int]+[C.c_void_p]*7
    cfg=np.r_[A['gamma'],A['d'],min(A['den'])]
    print('chart center, half angle, d, min divisor',*(repr(float(v)) for v in cfg))
    box,ids=refine(*grids(F),cfg)
    order,area,goal=choose(F,A,box,ids,cfg)
    assert np.all(box[:,[9,11],0]-box[:,[8,10],0]>1.e-9)
    f=F['co'];E=(F['err']+F['jet'])*1.000001
    assert np.max(abs(f))<1.e6 and np.min(E)>=0 and np.max(E)<1.e4
    u,v,xx,xy,yy=(E.reshape(-1,5)[ids[:,1]]*ids[:,4,None]).T
    dm=np.hypot(u,v)*1.000001;df=np.sqrt(2*(xy+v)**2+(yy+u)**2+(xx+u)**2)*1.000001
    norm=lambda z:np.sqrt(area@(z*z))*1.000001
    gr=lambda z:(3*(area@z)+1.e-8*norm(z))*1.000001
    price=[]
    for j in (0,1):
        C0,P0=co[...,j].copy(),p[...,j].copy()
        cfg[-1]=A['den'][j]
        ans=np.zeros((len(box),5))
        for n in np.unique(order):
            sel=order==n
            ans[sel]=call(fn,K,C0,P0,f,cfg,j,box[sel],ids[sel],int(n))
        z,r,g,w=(np.sqrt(ans[:,:4])+goal).T
        tot=norm(z)+2.4*(norm(r+dm*w)+gr(g+df*w))
        price.append(tot)
        print('component',j,'gradient',norm(z),'stress',norm(r),'green',gr(g),'flow',norm(dm*w),gr(df*w),'total',tot,'elapsed',time.time()-t,flush=True)
    pair=np.linalg.norm(price)*1.000001
    print('pair',pair,'peak KiB',resource.getrusage(0).ru_maxrss,flush=True)
    assert pair>10
    print('CONTROL 10 rejected')
    assert pair<20
    print('END OK')
if __name__=='__main__':check(*sys.argv[1:])
