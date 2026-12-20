"""Stream spline coefficients and basis tables. The verifier consumes the full stream."""
from pathlib import Path
import numpy as np, hashlib, sys, struct, functools
from gmpy2 import mpq as Q
if not __debug__: raise RuntimeError('enable assertions')
path=Path(__file__).resolve().parents[2]/'certificates/oscillation/runs/base_spline.npz'
digest=hashlib.sha256(path.read_bytes()).hexdigest()
assert digest=='262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'
z=np.load(path,allow_pickle=False)
def q(x): return Q(*map(int,x.as_integer_ratio()))
out=sys.stdout.buffer.write
def integer(v):out(struct.pack('<i',v))
def real(v):out(struct.pack('<d',v))
def fixed(x):
    assert abs(x)<1024
    return int((x*(1<<116))//1).to_bytes(16,'little',signed=True)
p=12
assert z['p']==p and z['nth']==11 and z['blend']==167
lc=q(z['lc'][()])
H=Q(2500000001,100000000000)
assert lc==q(z['lam'][()])==q(23.465) and max(abs(lc-Q(x)) for x in ('23.44','23.49'))<H
assert np.finfo(z['C'].dtype).nmant==63 and z['C'].shape==(6,47313)
assert z['C'].dtype.str=='<f16'
bx=z['bx']
assert len(bx)==175 and bx.dtype.str=='<f8' and bx[0]==0 and all(x<y for x,y in zip(bx,bx[1:]))
assert len(z['lev'])==186
assert 0<=len(sys.argv)-1<=2
start,stop=map(int,sys.argv[1:] or [0,174])
assert 0<=start<stop<=174
integer(start); integer(stop)
real(float(lc));out(fixed(2*H))
out(bx.tobytes())
C=z['C']
scale=[(2*H)**k for k in range(6)]
def coeffs(j):
    return b''.join(fixed(q(x)*h) for x,h in zip(C[:,j],scale))
out(coeffs(-5))
rows=[];o=0
for i,l in enumerate(z['lev']):
    t=z['m%d'%l]
    assert t.dtype.str=='<f8' and t[0]==0 and t[-1]==11 and all(t[1:]>t[:-1])
    assert all(int(x*65536)==x*65536 for x in t)
    t=list(map(float,t))
    n=len(t)-1
    assert n>=12
    K=[-x for x in t[p:0:-1]]+t+[22-x for x in t[-2:-p-2:-1]]
    N=n+p
    integer(n)
    out(struct.pack('<%dd'%len(t),*t))
    for mode in range(2):
        if i<2 and not mode: continue
        out(b''.join(coeffs(j) for j in range(o,o+n)))
        o+=n
    rows.append((t,K))
assert o==47308
if __import__("os").getenv("WAKE"):
    import packet
    if __import__("os").getenv("ONLY_PACKET"):sys.exit(0)
@functools.lru_cache(None)
def basis_power(knots):
    # Power coefficients by the Cox-de Boor recursion from a single span.
    z=list(map(Q,knots))
    b=[[Q(1)]]
    for d in range(1,p+1):
        a=[[Q(0)]*(d+1) for _ in range(d+1)]
        for k,row in enumerate(b):
            lo,hi=z[p-d+1+k],z[p+1+k]
            assert lo<hi
            for m,x in enumerate(row):
                u=x/(hi-lo)
                a[k][m]+=hi*u
                a[k][m+1]-=u
                a[k+1][m]-=lo*u
                a[k+1][m+1]+=u
        b=a
    assert [sum(r) for r in zip(*b)]==[1]+[0]*p
    return b''.join(fixed(x) for r in zip(*b) for x in r)
from bisect import bisect_right
seen={}
def matrix(K,j,a,b,ang):
    assert K[j]<=a<b<=K[j+1]
    if ang:
        # All 11 theta/pi nodes are multiples of 2^-16. Normalise in integers.
        u,v=int(a*65536),int(b*65536)
        key=tuple(int(x*131072)-u-v for x in K[j-p:j+p+2])+(v-u,)
        ix=seen.get(key)
        if ix is not None:
            integer(ix)
            return
        integer(-1)
        seen[key]=len(seen)
        knots=tuple(Q(x,v-u) for x in key[:-1])
    else:
        u,v=q(a),q(b)
        knots=tuple((2*q(x)-u-v)/(v-u) for x in K[j-p:j+p+2])
    out(basis_power(knots))
tx=[0.]*p+list(bx)+[bx[-1]]*p
for e in range(start,stop):
    matrix(tx,e+p,bx[e],bx[e+1],False)
    active=rows[e:e+p+1]
    knots=sorted(set.union(*(set(t) for t,K in active)))
    integer(len(knots)-1)
    out(struct.pack('<%dd'%len(knots),*knots))
    for a,b in zip(knots,knots[1:]):
        for t,K in active:
            j=bisect_right(K,a)-1
            integer(j-p)
            matrix(K,j,a,b,True)
integer(174123)
