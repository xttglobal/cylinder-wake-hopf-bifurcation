"""A posteriori proof of each angular witness, prior to radial interpolation.
A positive divisor is part of the proposal. Bounds are returned in physical
units, with no beta or weight. --probe skips the spatial quadrature proof.
"""
from cover_angle import grids,rules
from quadrature import refine,prepare,mag,cert_order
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
    rows=A['rows']
    count=len(rows)
    assert 0<count<=5 and np.all(np.isin(rows,[0,1,2,3,4]))
    d=float(A['d']);den=A['den']
    assert .0001<=d<4.e5 and 1.e-10<min(den)<=max(den)<1
    co,p=A['co'],A['p'];m,n=co.shape[:2]
    assert (m,n)==(len(X)-1,len(Y)-1)
    assert co.shape==(m,n,34,6,count) and p.shape==(m,n,2,8,8,6,count)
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
def orders(F,A,box,ids,cfg,probe):
    area=np.prod(box[:,[9,11],0]-box[:,[8,10],0]+1.e-13,axis=1)
    assert np.min(area)>0
    na=area*len(ids)
    goal=np.stack([.025/np.sqrt(na),.03/np.sqrt(na),.006/na,.001/np.sqrt(na)],1)
    if probe:
        return np.full((len(ids),2),probe),area,goal*0
    data=prepare(F,A,box,ids)
    nn=[]
    for axis in range(2):
        n=np.full(len(ids),1000.)
        for rho in (2.,3.,4.,6.,9.,14.,22.,35.,55.,90.,150.,250.,400.):
            B=mag(data,box,ids,cfg,axis,rho)
            r=cert_order(B,goal,rho)
            n=np.minimum(n,r)
        nn.append(np.maximum(5,np.ceil(n)).astype(int))
    n=np.stack(nn,1)
    assert n.max()<=64
    print('panels',len(n),'orders',np.percentile(n,[0,50,90,99,100]),'nodes',np.prod(n,1).sum(),flush=True)
    return n,area,goal
def call(fn,K,c,p,f,cfg,idx,box,ids,n,m):
    q=np.r_[rules(n).ravel(),rules(m).ravel()]
    v=np.r_[cfg,rules(6).ravel(),float(m)]
    ans=np.zeros((len(ids),6,5))
    def ptr(z):
        assert z.flags.c_contiguous and (z.dtype==np.float64 or z is ids and z.dtype==np.int32)
        return z.ctypes.data
    fn(n,len(ids),ptr(K),ptr(q),int(idx),ptr(box),ptr(ids),ptr(c),ptr(p),ptr(f),ptr(ans),ptr(v))
    assert np.isfinite(ans).all() and ans.min()>=0
    return ans
def check(F,A,K,so,probe=0):
    t=time.time()
    co,p=input_checks(F,A)
    fn=C.CDLL(so).angular
    fn.restype=None;fn.argtypes=[C.c_int]*2+[C.c_void_p]*2+[C.c_int]+[C.c_void_p]*7
    cfg=np.r_[A['gamma'],A['d'],min(A['den'])]
    print('PROBE' if probe else 'CHECK',*(repr(float(v)) for v in cfg),flush=True)
    box,ids=grids(F)
    if not probe:box,ids=refine(box,ids,cfg)
    order,area,goal=orders(F,A,box,ids,cfg,probe)
    assert np.all(box[:,[9,11],0]-box[:,[8,10],0]>1.e-9)
    f=F['co'];E=(F['err']+F['jet'])*1.000001
    assert np.max(abs(f))<1.e6 and np.min(E)>=0 and np.max(E)<1.e4
    u,v,xx,xy,yy=(E.reshape(-1,5)[ids[:,1]]*ids[:,4,None]).T
    dm=np.sqrt(u*u+v*v)[:,None]*1.000001;df=np.sqrt(2*(xy+v)**2+(yy+u)**2+(xx+u)**2)[:,None]*1.000001
    assert len(area)<100000 and np.min(area)>0
    norm=lambda z:np.sqrt(area@(z*z))*1.000001
    gr=lambda z:np.minimum(3*(area@z)+1.e-8*norm(z),2.03*(area@z)+.00057*norm(z))*1.000001
    plan=[(int(n),int(m),np.flatnonzero((order[:,0]==n)&(order[:,1]==m))) for n,m in np.unique(order,axis=0)]
    price={};sharper={}
    for j,k in enumerate(A['rows']):
        C0,P0=co[...,j].copy(),p[...,j].copy()
        cfg[-1]=A['den'][j]
        ans=np.zeros((len(box),6,5))
        for n,m,sel in plan:
            ans[sel]=call(fn,K,C0,P0,f,cfg,k,box[sel],ids[sel],n,m)
        z,r,g,w,l=(np.sqrt(ans)+goal[:,None,[0,1,2,3,1]]).transpose(2,0,1)
        tot=norm(z)+2.4*(1.0011*(norm(r+dm*w)+gr(g+df*w))+.0011*norm(l))
        price[int(k)]=tot*cfg[-1]*1.000001
        sharper[int(k)]=(norm(z)+2.*(1.0011*(norm(r+dm*w)+gr(g+df*w))+.0011*norm(l)))*cfg[-1]*1.000001
        print('row',k,'price',tot.round(4),'terms',np.array([norm(z),norm(r),gr(g),norm(dm*w),gr(df*w),.0011*norm(l)]).max(1).round(4),'cpu',round(time.time()-t,2),flush=True)
    if 2 in price and 3 in price:
        if not probe:print('LONG',*cfg[:3],2,*price[3],flush=True)
        sharper[2]=np.sqrt(sharper[2]**2+sharper.pop(3)**2)*1.000001
        price[2]=np.sqrt(price[2]**2+price.pop(3)**2)*1.000001
    else:assert 2 not in price and 3 not in price
    if 4 in price:
        price[3]=price.pop(4)
        sharper[3]=sharper.pop(4)
    print('peak KiB',resource.getrusage(0).ru_maxrss,flush=True)
    if not probe:
        for k,v in price.items():print('BOUND',*cfg[:3],k,*v,flush=True)
        for k,v in sharper.items():print('TWO',*cfg[:3],k,*v,flush=True)
    return price
if __name__=='__main__':
    a,b,k,so=sys.argv[1:5]
    opt=sys.argv[5:];assert not opt or opt[0]=='--probe'
    check(np.load(a),np.load(b),np.load(k)['bessel'],so,int(opt[1]) if opt else 0)
