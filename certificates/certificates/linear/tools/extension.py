"""Extend any successful sym=1 tube certificate by absorbing a local excess.
The original proof uses al=.5 and t=1/16. See Section 11.
Run with b of the counts and desired b of the result, e.g. 2 2.09.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import gmpy2 as gp, numpy as np, sys
import ball as bl, tube
from ball import B,LD,ld,PI
def decimal(s):return ld(gp.mpfr(s))
def bound(H,dy,L):
    # H is an upper bound on the angular density after radial integration.
    h=B(LD(np.max(H.hi())))
    M=(H*dy).sum(0)*LD(2)
    assert h.lo()>0 and M.lo()>0 and M.hi()<2*PI.lo()*h.lo()
    v=PI*LD(4)*h/M
    c=bl.fun(gp.log,v,1/v.lo()*1.01)
    return (M*(L+LD(1)+c)/(PI*LD(2))).hi()
def compute(old,new,control=False):
    D=tube.Tube();E=tube.Tube(True)
    print('tube',D.pin,'extended',E.pin)
    assert np.array_equal(D.x,E.x) and np.array_equal(D.y,E.y) and np.all(E.d>=D.d)
    L=ld(gp.log(gp.mpfr(6400)))
    j=int(np.searchsorted(D.x,L.lo())-1)
    assert 0<=j and L.hi()<D.x[j+1]
    dy=B(D.y[1:])-B(D.y[:-1]); dx=B(D.x[1:j+2])-B(D.x[:j+1])
    assert D.x[0]<0 and D.y[0]<0 and D.y[-1]>PI.hi()
    X=B(D.d[:j+1]);Y=B(E.d[:j+1])
    if control:Y=Y*LD(2)
    EC=bound((Y[-1]-X[-1])*LD(2),dy,L)
    alpha=B(LD(.5));beta=B(LD(old)).inv();beta=beta*beta
    b=decimal(new);fac=B(LD(23.465))/decimal('23.49')
    print('circle',EC,'old b',old,'goal',new,'control',control)
    results=[]
    for k in range(32,57):
        tp=LD(k)/LD(512)
        loss=Y*Y/tp-X*X*LD(16)
        EV=bound((B(np.maximum(loss.hi(),0.))*dx[:,None]).sum(0),dy,L)
        A=np.floor(float((alpha-(B(LD(EC))+tp-LD(1/16))/fac).lo())*1024)/1024
        if A<=0:continue
        a=B(LD(A)); hgap=fac*(alpha-a)-tp+LD(1/16)-LD(EC)
        V=beta/alpha-(B(LD(EV))+LD(EC))/fac
        if V.lo()<=0:continue
        need=(V*a).sqrt().inv().hi()
        vgap=fac*(beta/alpha-(a*b*b).inv())-LD(EV)-LD(EC)
        results.append(tuple(map(float,[need,tp,EV,A,hgap.lo(),vgap.lo()])))
    if results:
        out=min(results)
        print('sufficient b, t, volume, alpha, h gap, v gap',out)
        if out[-1]>0 and out[-2]>0:
            assert not control
            print('PASS')
            return
    raise SystemExit('REJECTED')
if __name__=='__main__':compute(float(sys.argv[1]),sys.argv[2],'control' in sys.argv[3:])
