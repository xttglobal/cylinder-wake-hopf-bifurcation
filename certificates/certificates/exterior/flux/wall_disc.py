"""The wall velocity used by the lift estimates, with the source jet tube."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from sources import Flow,grid,Nets,hyp,B,LD,PI,hull,interval,fun,expb,np,gmpy2
F=Flow()
with np.load('jet.npz',allow_pickle=False) as J:
    jx,jt,D=[J[k] for k in ('x','t','limit')]
x,t=grid([F],.703125,np.r_[jx,np.arange(0,.7,1/256)],
                    np.r_[jt,np.arange(0,11,1/64)])
ix=np.searchsorted(jx,x[:-1],side='right')-1
it=np.searchsorted(jt,t[:-1],side='right')-1
assert x[0]==0 and expb(B(x[-1])).lo()>2 and t[0]==0 and t[-1]==11
assert np.all(x[1:]<=jx[ix+1]) and np.all(t[1:]<=jt[it+1])
fp=Nets(F,x,t)
T=B(t)*PI/LD(F.nth);H=hull(T.lo()[:-1],T.hi()[1:])
C,S=fun(gmpy2.cos,H,1),fun(gmpy2.sin,H,1)
peak=0.
for i in range(len(x)-1):
    X=hull(LD(x[i]),LD(x[i+1]));E=expb(-X)
    H=fp.jet(i,1);errs=D[ix[i],it].T
    def box(j,k,l):return interval(H[j,k])+B(np.zeros_like(errs[l]),errs[l])
    P,Q=box(1,0,0),box(0,1,1)
    v=hyp((P+(2*X-1)*E*S).a(),(Q-(1+2*X)*E*C).a())*E.a()
    assert np.isfinite(v).all()
    peak=max(peak,float(v.max())*1.000001)
print('reference',F.hash,'mesh',len(x)-1,len(t)-1,'peak',peak)
assert 1<peak<1.11
print('CONTROL 1 rejected')
print('END OK')
