"""Evaluate the angular power bundle. Exploratory until the spatial error test."""
from flowcert import B,LD,b,knot_ball
from ktable import rules
from functools import lru_cache
import sys,time,os,ctypes as C,numpy as np,resource
rules=lru_cache(None)(rules)
def yball(y):
    if y[0]==0:return knot_ball(y,True)
    a=B(y);assert y[0]==-np.pi and y[-1]==np.pi
    a.put(0,-b.PI);a.put(-1,b.PI)
    return a
def grids(F):
    X,Y,x,y,arcs=[F[k] for k in ('X','Y','x','y','arcs')]
    assert np.isin(X[X<=np.log(6400)],x).all() and np.isin(Y,y).all()
    assert x[-1]==np.log(6400)
    for l in [2,1600,6400]:
        assert np.count_nonzero(x==np.log(l))==1
    assert np.pi.hex()=='0x1.921fb54442d18p+1'
    assert np.max(abs(arcs))<3.2 and np.all(np.diff(X)>1.e-6) and np.all(np.diff(Y)>1.e-6)
    def edges(v):
        m=v.m.astype(float)
        a=np.stack([m,1.00001*(np.abs(v.m-m).astype(float)+v.r)+1.e-30],-1)
        return np.stack([a[:-1],a[1:]],1)
    u=np.r_[x,X[X>np.log(6400)]]
    i,j=np.indices((len(u)-1,len(y)-1)).reshape(2,-1)
    a,c=np.searchsorted(X,u[i],side='right')-1,np.searchsorted(Y,y[j],side='right')-1
    inside=u[i]<np.log(1600);wall=u[i]<np.log(2);fluid=u[i]<np.log(6400)
    ids=np.stack([a*(len(Y)-1)+c,fluid*(i*(len(y)-1)+j),inside,wall,fluid],1).astype(np.int32)
    K,T=edges(knot_ball(X)),edges(yball(Y))
    U,V=edges(knot_ball(u)),edges(yball(y))
    W=np.stack([arcs,arcs*0.],-1)
    box=np.concatenate((K[a],T[c],U[i],W[j],U[i],V[j]),axis=1)
    assert np.max(box[:,:,1])<1.e-14 and np.min(box[:,:,1])>=0
    assert np.all(np.diff(u)>1.e-9) and np.all(np.diff(y)>1.e-9)
    assert any(y==0) and X[0]==x[0]==0
    assert x[0]==0 and np.array_equal(y[[0,-1]],Y[[0,-1]])
    assert np.all(ids[:,:2]>=0)
    return box,ids
def call(fn,K,c,p,f,cfg,idx,box,ids,n):
    q=rules(n);u=np.zeros((len(ids),5))
    def ptr(z):
        assert z.flags.c_contiguous
        return z.ctypes.data
    fn(n,len(ids),ptr(K),ptr(q),idx,ptr(box),ptr(ids),ptr(c),ptr(p),ptr(f),ptr(u),ptr(cfg))
    assert np.isfinite(u).all() and u.min()>=0
    return u
def test(afile,bfile,kfile,so,order=8,stride=1):
    t=time.time()
    F,A=np.load(afile,allow_pickle=False),np.load(bfile,allow_pickle=False)
    K=np.load(kfile,allow_pickle=False)['bessel']
    for k in ('X','Y','gamma'):assert np.array_equal(F[k],A[k])
    C0,P0,rows,den=[A[k] for k in ('co','p','rows','den')]
    f=F['co'];err=F['jet']+F['err']
    box,ids=grids(F)
    print('panels',len(box),'order',order,'stride',stride,flush=True)
    box,ids=box[::stride].copy(),ids[::stride].copy()
    area=stride*np.prod(box[:,[9,11],0]-box[:,[8,10],0]+1.e-13,axis=1)
    X,Y,XX,XY,YY=(err.reshape(-1,5)[ids[:,1]]*ids[:,4,None]).T
    dm=np.hypot(X,Y);df=np.sqrt((2*(XY+Y)**2+(YY+X)**2+(X+XX)**2))
    fn=C.CDLL(so).angular
    fn.restype=None;fn.argtypes=[C.c_int]*2+[C.c_void_p]*2+[C.c_int]+[C.c_void_p]*7
    out=[]
    for j,k in enumerate(rows):
        assert k in [2,3]
        c,p=C0[...,j].copy(),P0[...,j].copy()
        cfg=np.r_[A['gamma'],A['d'],den[j]]
        v=call(fn,K,c,p,f,cfg,k-2,box,ids,order)
        z,r,g,V,R=np.sqrt(v).T
        norm=lambda v:np.sqrt(area@(v*v))
        gr=lambda v:3*area@v+1.e-8*norm(v)
        print('grad, stress, green, error M,f, rad',*[round(a,6) for a in [norm(z),norm(r),gr(g),norm(dm*V),gr(df*V),gr(R)]])
        tot=norm(z)+2.4*(norm(r+dm*V)+gr(g+df*V))
        out.append(tot)
        print('row',k,'total',tot,'elapsed',time.time()-t,'peak KiB',resource.getrusage(0).ru_maxrss,flush=True)
        for l,u in [(0,2),(2,100),(100,1500),(1500,1600),(1600,6401),(6401,3e4)]:
            h=(np.exp(box[:,8,0])+np.exp(box[:,9,0]))*.5
            ok=(h>=l)&(h<u)
            print('  r to',u,np.round([norm(z*ok),norm(r*ok),gr(g*ok),gr(df*V*ok)],4))
    print('pointwise triangle pair',np.linalg.norm(out),'NUMERICAL')
if __name__=='__main__':test(*sys.argv[1:5],*map(int,sys.argv[5:]))
