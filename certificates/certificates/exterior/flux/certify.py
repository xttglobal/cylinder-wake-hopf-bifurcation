"""Sufficient test of the first derivative pair at d=3/10 on axis, lam=4693/200.
A pass on a prefix / strided subset is never a certificate."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import ctypes as C,os,time,sys,resource
import numpy as np
from flowcert import B,LD,knot_ball,b
def check_sol(x,y,a,p,row,limit=.99):
    assert a.shape==(len(x)-1,len(y)-1,34) and p.shape==a.shape[:-1]+(2,8,8)
    assert np.isfinite(a).all() and np.max(abs(a))<1.e8
    assert np.isfinite(p).all() and np.max(abs(p))<1.e7
    assert x[0]==0 and 9<x[-1]<10 and y[0]==0 and y[-1]==np.pi
    assert min(np.diff(x))>1.1e-6 and min(np.diff(y))>1.1e-6
    s=a[:,:,:16].reshape(*a.shape[:2],4,4)
    sc=s.copy()
    sc[:,:,1::2,:]*=np.diff(x)[:,None,None,None]
    sc[:,:,:,1::2]*=np.diff(y)[None,:,None,None]
    assert np.max(np.abs(sc))<limit
    eq=np.array_equal
    assert eq(s[1:,:,:2],s[:-1,:,2:]) and eq(s[:,1:,:,:2],s[:,:-1,:,2:])
    assert not (s[0,:,:2].any() or s[-1,:,2:].any())
    assert not (s[:,0,:,row].any() or s[:,-1,:,2+row].any())
    # H nonvertices are (0,1),(1,0),(1,1),(1,2),(2,1).
    for j in [0,1]:
        v=a[:,:,16+9*j:25+9*j]
        assert eq(v[1:,:,0],v[:-1,:,4]) and eq(v[:,1:,1],v[:,:-1,3])
        assert eq(v[1:,:,5],v[:-1,:,6]) and eq(v[:,1:,7],v[:,:-1,8])
        assert not (v[-1,:,4].any() or v[-1,:,6].any())
        if j==row:
            assert not (v[:,0,1].any() or v[:,-1,3].any() or v[:,0,7].any() or v[:,-1,8].any())
def split(x,y,X,Y):
    assert np.isin(x[x<=np.log(6400)],X).all() and np.isin(y,Y).all()
    assert X[-1]==np.log(6400)
    ax=np.r_[X,x[x>np.log(6400)]]
    axb=knot_ball(ax);ayb=knot_ball(Y,True)
    rx=b.expb(axb)
    box=[];idx=[]
    def pair(a):
        m=a.m.astype(float)
        return np.stack([m,1.00001*(np.abs(a.m-m).astype(float)+a.r)+1.e-30],-1)
    def ends(a):return np.stack([a[:-1],a[1:]],1)
    K,T=ends(pair(knot_ball(x))),ends(pair(knot_ball(y,True)))
    U,V=ends(pair(axb)),ends(pair(ayb))
    def bis(c):
        m=(c[0,0]+c[1,0])/2
        return np.array([c[0],[m,0]]),np.array([[m,0],c[1]])
    for i,A in enumerate(U):
        inner=ax[i]<np.log(1600);wall=ax[i]<np.log(2);fluid=ax[i]<np.log(6400)
        l=np.searchsorted(x,ax[i],side='right')-1
        r0,r1=rx.lo()[i],rx.hi()[i+1]
        for j,D in enumerate(V):
            h=np.searchsorted(y,Y[j],side='right')-1
            def go(a,d):
                sx=(a[1,0]-a[0,0])+1.e-13;sy=(d[1,0]-d[0,0])+1.e-13
                assert sx>=1.e-9 and sy>=1.e-9
                dx,dy=1.31*sx*r1,1.31*sy*r1
                lo=np.hypot(1600.3-r1,.63*max(0,d[0,0]-1.e-13)*np.sqrt(1600*r0))*.99999
                m=(d[0,0]+d[1,0])/2
                if sx>.18 or (inner and dx>.31*lo):
                    for part in bis(a):go(part,d)
                elif sy>.18 or (inner and (dy>.31*lo or
                    (.63*min(m,3.14159265358979-m)<5.25*sy and 20*dy*dy>5*lo))):
                    for part in bis(d):go(a,part)
                else:
                    box.append([K[l],T[h],A,D,a,d])
                    idx.append([l*(len(y)-1)+h,i*(len(Y)-1)+j if fluid else 0,inner,wall,fluid])
            go(A,D)
    return np.asarray(box).reshape(-1,12,2),np.asarray(idx,np.int32)
def check(seed,flow,table,row,stride):
    t=time.time()
    z=np.load(seed,allow_pickle=False);x,y,a,p=[z[k] for k in ('x','y','co','p')]
    F=np.load(flow,allow_pickle=False);X,Y,co,er=[F[k] for k in ('x','y','co','err')]
    assert co.shape==(len(X)-1,len(Y)-1,5,9,9) and er.shape==co.shape[:-2]
    assert np.max(np.sum(abs(co),axis=(-1,-2)))<5.e4 and (er>=0).all()
    check_sol(x,y,a,p,row)
    tab=np.load(table,allow_pickle=False);kt,q=tab['bessel'],tab['gauss'];n=q.shape[-1]
    assert n==64 and q.shape==(2,2,n) and kt.shape==(256,2,16)
    boxes,ids=split(x,y,X,Y)
    print('row',row,'panels',len(ids),'nodes',len(ids)*n*n,'stride',stride,'setup',time.time()-t,flush=True)
    boxes=boxes[::stride].copy();ids=ids[::stride].copy()
    m=len(ids);out=np.zeros((m,4))
    assert np.all(boxes[:,1,0]-boxes[:,0,0]>1.e-6) and np.all(boxes[:,3,0]-boxes[:,2,0]>1.e-6)
    fun=C.CDLL('./libwitness.so').integrate
    fun.restype=None;fun.argtypes=[C.c_int]*2+[C.c_void_p]*2+[C.c_int]+[C.c_void_p]*6
    def ptr(v):
        assert v.dtype==np.float64 and v.flags.c_contiguous
        return v.ctypes.data
    t0=time.time()
    fun(n,m,ptr(kt),ptr(q),row,ptr(boxes),ids.ctypes.data,ptr(a),ptr(p),ptr(co),ptr(out))
    assert np.isfinite(out).all() and (out>=0).all()
    print('quadrature seconds',time.time()-t0,'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    area=np.prod(boxes[:,[9,11],0]-boxes[:,[8,10],0]+1.e-13,axis=1)
    factor=2*(boxes[:,9,0]+1.e-13)
    # Norms at the nodes + the approximation price of a full component vector.
    val=np.sqrt(out)+2.e-8
    err=er.reshape(-1,5)[ids[:,1]]*ids[:,4:5]
    a,d,aa,ad,dd=err.T
    em=23.47*np.hypot(a,d)
    ef=23.47*np.sqrt(2*(ad+d)**2+(dd+a)**2+(a+aa)**2)
    norm=lambda v: float(np.sqrt(2*np.sum(area*v*v))*1.000001)
    vals=[norm(val[:,0]),norm(val[:,1]),norm(val[:,2]*factor),norm(val[:,3]*em),norm(val[:,3]*ef*factor)]
    print('norms',*['%.9g'%v for v in vals],flush=True)
    return vals[0],sum(vals[1:])*1.000001
if __name__=='__main__':
    prefix,flow,table=sys.argv[1:4]
    step=int(os.getenv('STRIDE','1'));assert step>0
    vals=np.array([check(prefix+v+'.npz',flow,table,r,step) for r,v in enumerate('sa')])
    if step!=1:
        print('PARTIAL ONLY');sys.exit(0)
    # Different parities at q=0 give diagonal Grams.
    bd=(max(vals[:,0])+2.4*max(vals[:,1]))*1.000001
    print('D pair <= %.8f'%(bd+1.e-7))
    assert bd>8., "control with goal 8 unexpectedly passed"
    print("CONTROL goal 8 NOT-OK")
    ok=bd<9.
    print('END OK' if ok else 'END NOT-OK')
    sys.exit(0 if ok else 1)
