"""Bounds for polynomial observations from the fixed reference witness."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from cover_angle import grids,rules
from quadrature import choose
from certify import check_sol
from harmonics import simple,proposal,Family,Grid
import ctypes as C,numpy as np,time,sys,resource
def prepare(F,deg):
    X,Y=F['X'],F['Y'];x,y=F['x'],F['y']
    assert F['gamma'][0]==F['gamma'][1]==0.
    assert (F['arcs'][:,0]<y[:-1]-1.e-11).all() and (F['arcs'][:,1]>y[1:]+1.e-11).all()
    assert min(np.diff(x))>1.e-7 and min(np.diff(y))>1.e-7
    box,ids=grids(F)
    assert 0<=deg<=150
    assert np.max(abs(F['co']))<1.e6
    E=(F['err']+F['jet'])*1.000001
    assert np.min(E)>=0 and np.max(E)<1.e4
    u,v,xx,xy,yy=(E.reshape(-1,5)[ids[:,1]]*ids[:,4,None]).T
    dm=np.sqrt(u*u+v*v)*1.000001;df=np.sqrt(2*(xy+v)**2+(yy+u)**2+(xx+u)**2)*1.000001
    return box,ids,dm,df
def check(F,A,so):
    t=time.time();m=A[0]['m']
    assert np.array_equal(A[1]['m'],m)
    assert all(np.array_equal(a[k],F[k]) for a in A for k in ('X','Y'))
    assert np.issubdtype(m.dtype,np.integer) and min(m)>=0
    fn=C.CDLL(so).integrate
    fn.restype=None;fn.argtypes=[C.c_int]*2+[C.c_void_p]*2+[C.c_int]+[C.c_void_p]*6
    box,ids,dm,df=prepare(F,int(max(m)))
    # Combine the ellipse bounds over both parities and all powers.
    co=np.stack([a['co'] for a in A],-1);p=np.stack([a['p'] for a in A],-1)
    for j in range(2):
        for k in range(len(m)):
            check_sol(F['X'],F['Y'],co[...,k,j],p[...,k,j],j,1.e5)
    cfg=(0.,0.,1.,1.,int(max(m)))
    data=dict(co=co,p=p)
    order,area,goal=choose(F,data,box,ids,cfg)
    assert len(area)<100000 and np.min(area)>0
    norm=lambda z:np.sqrt(2*area@(z*z))*1.000001
    gr=lambda z:min(6*(area@z)+1.e-8*norm(z),4.06*(area@z)+.00057*norm(z))*1.000001
    f=F['co'];assert f.flags.c_contiguous
    def ptr(x):
        assert x.flags.c_contiguous
        return x.ctypes.data
    vals=[]
    for k,degree in enumerate(m):
        obs=[]
        for j in (0,1):
            a=co[...,k,j].copy();b=p[...,k,j].copy()
            ans=np.zeros((len(box),4))
            for n in np.unique(order):
                sel=order==n
                sub=box[sel];idx=ids[sel];r=rules(int(n))
                v=np.zeros((len(idx),4))
                fn(int(n),len(idx),None,ptr(r),2*int(degree)+j,ptr(sub),ptr(idx),ptr(a),ptr(b),ptr(f),ptr(v))
                ans[sel]=v
            z,r,g,w=(np.sqrt(ans)+goal).T
            # In this run w is P, the kernel minus (trial + lift), unscaled.
            grad=norm(z)
            dl=14.91 if degree==0 else .058
            err=1.0011*(norm(r+23.465*dm*w)+gr(g+23.465*df*w))+.0011*(grad+dl)
            obs.append([grad,err])
            print('mode',degree,'par',j,'terms',np.round([grad,norm(r),gr(g),norm(23.465*dm*w),gr(23.465*df*w),err],5),flush=True)
        q,r=np.max(obs,axis=0)
        upper=(q+2.*r)*1.000001
        vals.append(upper)
        print('harmonic',degree,'price',upper,'elapsed',time.time()-t,flush=True)
    return np.array(vals)
if __name__=='__main__':
    F=np.load(sys.argv[1]);A=[np.load(sys.argv[2]+str(j)+'.npz') for j in (0,1)]
    check(F,A,sys.argv[3])
    print('peak KiB',resource.getrusage(0).ru_maxrss)
