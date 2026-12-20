"""Full polynomial test on the jet boxes, both reflection parities."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from harmonic_check import *
from chart_flow import make,derivative_cache
import math
def run(sup,so,n,count,cap=10):
    start=time.time()
    x,y=simple(n)
    F=make(sup,x,y,0.,0.,5e-5)
    g=Grid(x,y,6);g.flow()
    g9=Grid(x,y,9);g9.flow()
    families=[Family(g,1-2*j,25.) for j in (0,1)]
    costs=[]
    for a in range(0,count,cap):
        m=np.arange(a,min(count,a+cap))
        D=[]
        for j,fam in enumerate(families):
            c,p=proposal(g,g9,fam,j,m)
            D.append(dict(X=x,Y=y,m=m,co=c,p=p))
        v=check(F,D,so)
        assert np.isfinite(v).all() and min(v)>0
        costs.extend(v)
        print('prefix',len(costs),'seconds',time.time()-start,'peak KiB',resource.getrusage(0).ru_maxrss,flush=True)
    u=np.ceil(np.array(costs)*10).astype(int)
    assert all(float(v).as_integer_ratio()[0]*10<=int(k)*float(v).as_integer_ratio()[1] for v,k in zip(costs,u))
    print('prices tenths',*u)
    print('sums',sum(u),sum(u*np.arange(1,count+1)))
    assert u[0]>100
    print('CONTROL 10 rejected for constant mode')
    assert u.max()<2000 and len(u)==count
    prices=np.fromstring(open('prices.txt').read(),sep=' ',dtype=int)
    assert prices.shape==(120,) and (u<=prices[:count]).all()
    print('max fraction of allowance',max(u/prices[:count]))
    print('END OK')
if __name__=='__main__':run(*sys.argv[1:3],*map(int,sys.argv[3:]))
