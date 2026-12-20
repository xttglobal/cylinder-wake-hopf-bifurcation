"""Source bounds |w| and gradient for the remaining Oseen observables."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from sources import Flow,grid,Nets,hyp,B,LD,PI,pad,hull,interval,fun,expb,np,gmpy2,time,resource,sys
def density(filename):
    start=time.time()
    F=Flow()
    J=np.load('jet.npz',allow_pickle=False);jx,jt,D=[J[k] for k in ('x','t','limit')]
    assert D.shape==(len(jx)-1,len(jt)-1,5)
    ex=np.r_[np.arange(0,7.43,.0625),np.arange(7.30,7.39,.01)]
    et=np.r_[np.arange(0,1,.001953125),np.arange(1.,11.,.0625)]
    x,t=grid([F],7.4375,np.r_[ex,jx],np.r_[jt,et])
    fp=Nets(F,x,t)
    ix=np.searchsorted(jx,x[:-1],side='right')-1
    it=np.searchsorted(jt,t[:-1],side='right')-1
    assert np.all(x[1:]<=jx[ix+1]) and np.all(t[1:]<=jt[it+1])
    T=B(t)*PI/LD(F.nth);H=hull(T.lo()[:-1],T.hi()[1:])
    C,S=fun(gmpy2.cos,H,1),fun(gmpy2.sin,H,1)
    R=expb(B(x));assert R.lo()[-1]>1600
    rp=np.r_[R.m[R.m<1600].astype(float),1600.]
    assert R.hi()[len(rp)-2]<1600<R.lo()[len(rp)-1]
    val=np.zeros((len(rp)-1,len(t)-1,4))
    print('mesh',len(x)-1,len(t)-1,'radial layers',len(rp)-1,flush=True)
    for i in range(len(x)-1):
        # Save the prices on the exact corresponding log-radius cells.
        if i>=len(rp)-1:break
        X=hull(LD(x[i]),LD(x[i+1]));E=expb(-X)
        H=fp.jet(i,2);errs=D[ix[i],it].T
        def box(j,k,l):return interval(H[j,k])+B(np.zeros_like(errs[l]),errs[l])
        P,Q,PP,PQ,QQ=[box(*v,j) for j,v in enumerate(((1,0),(0,1),(2,0),(1,1),(0,2)))]
        W=hyp((P+(2*X-1)*E*S).a(),(Q-(1+2*X)*E*C).a())
        A=PQ-Q+4*X*E*C
        V=QQ+P+4*X*E*S
        U=P-PP+4*(X-1)*E*S
        first=hyp((C*A-S*U).a(),(C*V+S*A).a())
        second=hyp((S*A+C*U).a(),(S*V-C*A).a())
        op=hyp(A.a(),((V+U)*.5).a())+((V-U)*.5).a()
        val[i]=np.stack([W,op,first,second],-1)
    assert np.min(val)>0 and np.isfinite(val).all()
    v=val*1.000001
    print('max',v.max((0,1)),'last',v[-1].max(0),flush=True)
    for q in (0,1,2,3,4,5,6,7,10,20,50,100):
        j=np.where(T.lo()[1:]>q/137)[0][0]
        print('upper beyond',q,'r>=800',v[rp[1:]>=800,j:].max((0,1)),flush=True)
    with open(filename,'wb') as fh:
        def save(x):np.ascontiguousarray(x,dtype=np.float64).tofile(fh)
        save([len(rp)-1,len(t)-1]);save(rp);save(T.m);save(v)
    print('seconds',time.time()-start,'peak KiB',resource.getrusage(0).ru_maxrss)
if __name__=='__main__':density(sys.argv[1])
