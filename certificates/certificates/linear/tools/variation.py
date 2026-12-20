"""Near operator variation on I for a shared series. See Section 5."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
import resource
import time
import gmpy2 as gp
import numpy as np
import branch
import patches
import source
from ball import B, LD, PI, ld
from extension import bound, decimal

def derivative(G, control):
    levels = {R: ld(gp.log(gp.mpfr(R))) for R in [1600,1800,6400]}
    extra = []
    for L in levels.values():
        k = int(L.lo()*1024)
        extra.extend([k/1024,(k+1)/1024])
    x,t = patches.grid([G],8.8125,extra)
    assert x[0]==t[0]==0 and x[-1]==8.8125 and t[-1]==G.nth
    print('grid',len(x)-1,len(t)-1,'slope x2',control, flush=True)
    nets = [patches.Nets(G,x,t,k) for k in range(1,len(G.u))]
    w = B(LD(1))
    weights = []
    for k in range(1,len(G.u)):
        weights.append(w * LD(k) * decimal('23.49'))
        w = w * LD(.02500000000001)
    if control:
        weights[0] = weights[0] * LD(2)
    Q = []
    for i in range(len(x)-1):
        row = B.z(len(t)-1)
        for n,w in zip(nets,weights):
            jet = n.jet(i)
            a,b = [B(jet[idx].a().max((0,2))) for idx in [(1,0),(0,1)]]
            row = row + w * (a*a + b*b + LD(1.e-200)).sqrt()
        Q.append(row.hi())
    Q = B(np.array(Q))
    dy = (B(t[1:])-B(t[:-1]))*PI/LD(G.nth)
    result = {}
    for R,L in levels.items():
        j = np.searchsorted(x,L.lo())-1
        assert x[j]<L.lo() and x[j+1]>L.hi()
        dx = B(x[1:j+2])-B(x[:j+1])
        H = Q[:j+1]
        H2 = (H*H*dx[:,None]).sum(0)
        V = B(bound(H2,dy,L)).sqrt()
        T = B(bound(H[-1],dy,L))
        K = V + LD(2)*T
        local = K * B(LD(2)).sqrt()
        result[R] = (V.hi(),T.hi(),K.hi(),local.hi())
        print('R',R,'volume, circle, global, local',*result[R],flush=True)
    return result

def incident():
    # The first two tables of replay_source.py, with the corresponding cuts.
    # Here y stays fixed as lambda varies. See Section 5.
    orig = source.CUT
    try:
        for R,name,cols in [(1600,'runs/source10.txt',[1,2]),
                            (1800,'runs/source1800.txt',[0])]:
            source.CUT = R
            center,tiles,_ = source.read(name)
            x,y = center[:2,cols]
            a = np.sqrt(x*x+y*y+1e-280)
            g = center[2,cols]
            change = np.maximum.reduce([tile[3][:,cols].max(0) for tile in tiles])
            sup = np.maximum(4.75*(a+2*g),a+change)*source.SL
            lift = (14.905*a+25*np.sqrt(3*PI.hi())*g)*source.SL
            price = ({1600:13.18,1800:14}[R]*sup+lift/23.44)*source.SL
            print('R',R,'classes',cols,'sup y-L',sup,'lift gradient',lift,
                  'price',price,flush=True)
            assert np.all(price < np.array({1600:[.0101,.0000071],1800:[.00114]}[R]))
    finally:
        source.CUT = orig

def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    start = time.monotonic()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('file')
    p.add_argument('sha256')
    p.add_argument('--control',action='store_true')
    a = p.parse_args()
    G = branch.structure(a.file,a.sha256)
    result = derivative(G,a.control)
    if not a.control:
        assert all(x<y for x,y in zip(result[6400],(11.603,3.112,17.825,25.24)))
    incident()
    print('elapsed %.1f s, peak %d MiB'%(time.monotonic()-start,
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024))
    limits = {1600:(7.77, 2.71, 13.18, 18.64),1800:(8.3, 2.85, 14, 20),
              6400:(11.62, 3.12, 17.85, 25.24)}
    if not all(x < y-1e-10 for R in limits for x,y in zip(result[R],limits[R])):
        raise SystemExit('REJECTED')
    assert not a.control
    print('PASS')

if __name__=='__main__':
    main()
