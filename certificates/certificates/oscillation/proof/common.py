"""Common verified inputs. Each float obtained from a rational is checked."""
import ctypes as ct
from functools import lru_cache
from math import nextafter,inf
from pathlib import Path
import numpy as np
import gmpy2 as mp
from gmpy2 import mpq as Q
from quad import rule
import cert2

if not __debug__:
    raise RuntimeError('enable assertions')
def rat(a):
    return Q(float(a))
def up(x):
    a=float(x)
    if Q(a)<x:
        a=nextafter(a,inf)
    assert Q(a)>=x
    return a
def box(a,b=None):
    if b is None: b=a
    assert a<=b
    return up(-a),up(b)
def bpair(a,b):
    assert a<=b
    m=float(a)
    return m,up(max(Q(m)-a,b-Q(m)))
def trans(fn,arg=None):
    def one(r):
        with mp.context(precision=150,round=r):
            if arg is None:
                return Q(fn())
            x=mp.mpfr(arg)
            assert Q(x)==arg
            return Q(fn(x))
    return one(mp.RoundDown),one(mp.RoundUp)
PI=trans(mp.const_pi)
ANGLE=tuple(x/rat(np.pi) for x in PI)
def widths(b,angular=False):
    if angular:
        assert b[0]==0 and b[-1]==np.pi
    lo,hi=ANGLE if angular else (1,1)
    dx=[rat(y)-rat(x) for x,y in zip(b,b[1:])]
    assert min(dx)>0
    return np.asarray([box(a*lo,a*hi) for a in dx])
@lru_cache(None)
def raw(p,n,stress,t,h):
    z=rule(n)[0]
    values=[t+h*rat(x) for x in z]
    rows=[]
    for c in cert2.shapes(p)[int(stress)]:
        col=[]
        for d in range(3):
            def val(y):
                v=Q(0)
                for k in reversed(c): v=v*y+int(k)
                return v
            col.append([val(y) for y in values])
            c=[k*a for k,a in enumerate(c) if k]
        rows.append(col)
    return rows

def tabs(b,n,*,angular=False,p=7,stress=False,split=None):
    if angular:
        assert b[-1]==np.pi
    assert b[0]==0 and min(np.diff(b))>0
    c=b if split is None else split
    assert c[0]==0 and min(np.diff(c))>0
    z=np.searchsorted(b,c[:-1],side='right')-1
    m=p+1-int(stress)
    table=np.zeros((len(z),3,m,2,n))
    a0,a1=ANGLE if angular else (1,1)
    for k,i in enumerate(z):
        if i==len(b)-1:
            assert c[k]>=b[-1]
            z[k]=0
            continue
        assert b[i]<=c[k]<c[k+1]<=b[i+1]
        h=rat(b[i+1])-rat(b[i])
        t=(rat(c[k])-rat(b[i]))/h
        h0=(rat(c[k+1])-rat(c[k]))/h
        for j,col in enumerate(raw(p,n,stress,t,h0)):
            herm=int(not stress and j in (1,3))
            for d,v in enumerate(col):
                s=(h*a0)**(herm-d)
                u=(h*a1)**(herm-d)
                a,g=min(s,u),max(s,u)
                table[k,d,j]=np.array([bpair(y*a,y*g) if y>=0 else bpair(y*g,y*a) for y in v]).T
    return z,table
def api(name,ni,nargs,lib='modes'):
    f=getattr(ct.CDLL(str(Path('runs',lib+'.so').resolve())),name)
    f.argtypes=[ct.c_int]*ni+[ct.c_void_p]*nargs
    f.restype=ct.c_int
    def call(*args):
        buf=[np.ascontiguousarray(x) for x in args[ni:]]
        assert all(x.dtype in (np.float64,np.complex128,np.int64) for x in buf)
        assert all(x.flags.c_contiguous for x in args[ni:])
        return f(*args[:ni],*[ct.c_void_p(x.ctypes.data) for x in buf])
    return call
@lru_cache(None)
def leg(n,d=11):
    z,w,p=rule(n)
    assert d<=n
    return np.asarray([[bpair(x,x) for x in r] for r in p[:d]]).transpose(0,2,1).copy()
@lru_cache(None)
def legnorm(n,d=8):
    _,_,p=rule(n)
    assert d<=n
    result=[]
    for j,r in enumerate(p[:d]):
        a,b=trans(mp.sqrt,Q(2*j+1))
        result.append([box(min(x*a,x*b),max(x*a,x*b)) for x in r])
    return np.asarray(result)
