"""L2 gradient including the lift for the three original classes and
for the restricted P. Uses the gradient integrals in Section 12 §10
for P,0 only. See Section 11 §7."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import math,sys
from fractions import Fraction as F
import numpy as np
from source import SL,pin
from positive import norm,sum_up

def lift():
    # chi'(1+s) and 2 chi'(1+s)+(1+s)chi''(1+s)
    p=[0,0,-30,60,-30]
    q=[(i+2)*a+(i+1)*b for i,(a,b) in enumerate(zip(p,p[1:]+[0]))]
    def square(v):
        return sum(a*b*(F(1,i+j+1)+F(1,i+j+2))
                   for i,a in enumerate(v) for j,b in enumerate(v))
    assert 3*square(p)+square(q)==F(495,7)
    assert np.sqrt(math.pi*495/7)*SL<14.905

def read(name):
    pin(name)
    with open(name) as f:
        head=next(f); col=next(f).split()
        assert col[0]=='center'
        A=(np.array(col[1:],float).reshape(3,3)+1e-12)*SL
        assert A.min()>0
        return head,A,[s.split() for s in f if s.startswith('tile ')]
def bound(a,g):
    lift=14.905*norm(a[0],a[1])+25*np.sqrt(3*np.pi)*a[2]
    return norm(g,lift+np.sqrt(6*np.pi)*a[2])*SL
def restricted():
    head,A,rows=read('runs/source1800.txt')
    assert head.strip().endswith('cut 1800')
    v=np.array([t[1:] for t in rows if float(t[2])<=1600],float)
    assert v.shape[1]==11 and len(v)<10000
    p,q,a,b=v[:,:4].T
    assert p[0]==2 and q[-1]==1600 and (p<q).all()
    assert a[0]==0 and b[-1]>=np.nextafter(np.pi,np.inf) and (a<b).all()
    same=(p[1:]==p[:-1])&(q[1:]==q[:-1])&(a[1:]==b[:-1])
    new=(p[1:]==q[:-1])&(a[1:]==0)&(b[:-1]>=np.nextafter(np.pi,np.inf))
    assert (new|same).all() and (v[:,-1]>0).all()
    G=(v[:,-1]+1e-12)*SL
    norm=np.sqrt(2*sum_up((q-p)*(q+p)*(b-a)*(G*G)))*SL
    print('restricted P, L2 on 2<r<1600',norm)
    a=A[:,0]
    return bound(a,norm),bound(a*np.array([1,0,1]),norm)
def main():
    lift()
    head,A,_=read('runs/source10.txt')
    assert 'cut' not in head or head.strip().endswith('cut 1600')
    g=5.1e-14*1600*np.sqrt(2*math.pi)*SL
    values=np.r_[bound(A[:,2],g),restricted()]
    np.set_printoptions(precision=15)
    print('e restricted restricted_s',values)
    target=np.array([1.64e-6,.00085,.00084])
    if 'control' in sys.argv[1:]:target*=.5
    print('target',target)
    if not (values<target).all():raise SystemExit('REJECTED')
    print('PASS')
if __name__=='__main__':main()
