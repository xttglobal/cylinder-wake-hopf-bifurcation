"""From the folder that holds verified/: python3 verified/disc.py | tee verified/disc.log"""
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from hashlib import sha256
from math import factorial

if not __debug__:
    raise RuntimeError("assertions must be enabled")
path=Path(__file__).resolve().parents[1]/'certificates/oscillation/runs/base_spline.npz'
digest=sha256(path.read_bytes()).hexdigest()
assert digest=='262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'
print(path.name,digest)
def q(a):
    return Q(*map(int,a.as_integer_ratio()))
def width(b):
    return min(y-x for x,y in zip(b,b[1:]))
def pol(c,r):
    return sum(abs(q(x))*r**j for j,x in enumerate(c))
def up(x):
    return -((-x*10**12)//1)/Q(10**12)
def show(x):
    n=int(up(x)*10**12)
    return '%d.%012d'%divmod(n,10**12)
z=np.load(path,allow_pickle=False)
assert z['nth']==11 and z['p']==12
C=z['C']
assert C.shape==(6,47313) and np.finfo(C.dtype).nmant==63
assert np.array_equal(C[:,-5:],z['globals'])
lc=q(z['lc'][()]); assert lc==q(z['lam'][()])==Q(23.465)
assert max(abs(lc-Q(x)) for x in ['23.44','23.49'])<Q('.02500000001')
bx=list(map(q,z['bx'])); lev=list(map(int,z['lev']))
assert len(lev)==len(bx)+11==186 and bx[0]==0
assert bx[112]>Q('7.4') and sum(Q('7.4')**j/factorial(j) for j in range(23))>1600
dx=width(bx); assert dx>Q('.04') and width(bx)>0
dt=1
o=0
a=0
for i,l in enumerate(lev):
    t=list(map(q,z['m%d'%l]))
    n=len(t)-1
    assert n>=12 and t[0]==0 and t[-1]==11 and width(t)>0
    if i<=123:
        dt=min(dt,width(t)*3/11)
    if i>=2:
        if i<=123:
            a=max(a,max(pol(c,13) for c in C[:,o:o+n].T))
        o+=n
    o+=n
assert o==C.shape[1]-5 and a<Q('1.353') and a>1 and dt>Q('.0005')
print('consumed',o,'+ 5, widths > .04 and .0005, stream sum at 13 <=',show(a))
# Use the dyadic H, not the decimal used to specify its rounding.
H=q(np.longdouble('.02500000001'))
assert Q('.025000000009')<H<Q('.025000000011')
assert max(abs(lc-Q(x)) for x in ['23.44','23.49'])<H
F=pol(C[:,-5],2*H)
data=z['data']
assert data.shape==(7,2295)
A=max(pol(c,2) for c in data[:,1:15].T)
s=pol(data[:,0],2)
assert F<Q('33.1') and s<1 and A<10**6
print('H =',H,'F(2H), slope(2), A(2) sums <=',show(F),show(s),show(A))
print('inner transport and observation majorants')
for U,V,target in [(Q('4.2e-9'),Q('6e-5'),30),(2,6500,37)]:
    cost=36*10**20*(10**11*(U+V)+U)+U*10**20
    if target==30: cost+=10**20*(Q('4.26e-9')+36*Q('1e-6')*U)
    assert cost<10**target
    print('  below 10^%d, fraction <='%target,show(cost/10**target))
positive=2*10**4*10**6*36*8*10**6*3*10**7/Q('.0025')
outer=2*10**4*10**6*10**10/Q('.02')
assert positive<10**30 and outer<10**23
print('positive and frozen outer fractions',show(positive/10**30),show(outer/10**23))
