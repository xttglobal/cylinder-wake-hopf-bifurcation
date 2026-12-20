"""Validate the complete gradient profile and bound the integral by tile."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys
import numpy as np
from lift_grad import SL,read,bound
from positive import sum_up

def profile(path):
    head,A,_=read(path)
    assert head.startswith('# gradient layers ') and head.strip().endswith('cut 1600')
    with open(path) as f:
        tab=np.array([z.split()[1:] for z in f if z.startswith('grad ')],float)
    assert tab.shape[1]==10 and np.isfinite(tab).all() and len(tab)<10000
    p,q,a,b=tab[:,:4].T
    assert p[0]==2 and p[-1]==q[-1]==1600 and (p<=q).all() and ((p==1600)|(p<q)).all()
    hi=np.nextafter(np.pi,np.inf)
    assert a[0]==0 and b[-1]>=hi and (a<b).all()
    same=(p[1:]==p[:-1])&(q[1:]==q[:-1])&(a[1:]==b[:-1])
    new=(p[1:]==q[:-1])&(a[1:]==0)&(b[:-1]>=hi)
    assert (new|same).all() and (tab[:,4:]>0).all()
    G=(tab[:,4:7]+1e-12)*SL;X=(tab[:,7:]+1e-12)*SL
    assert (X<=G).all()
    val=np.sqrt(sum_up(((q-p)*(q+p)*(b-a))[:,None]*(G*G+X*X)))*SL
    np.set_printoptions(precision=15)
    print('G',G.max(0),'axial',X.max(0),'L2',val)
    print('with lift',bound(A,val))
    return bound(A,val)[:2]
if __name__=='__main__':
    z=profile(sys.argv[1])
    target=np.array([.00373,.02842])
    if 'control' in sys.argv[2:]:target/=2
    print('target',target)
    if not (z<target).all(): raise SystemExit('REJECTED')
    print('PASS')
