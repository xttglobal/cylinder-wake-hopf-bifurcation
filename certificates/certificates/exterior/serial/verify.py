"""Exact lift comparisons. No hash or maximum substitutes for the leaf checks."""
import sys,hashlib,gzip
from pathlib import Path
from fractions import Fraction as F
from math import factorial,comb,lcm
from collections import defaultdict
sys.path.insert(0,'../far3')
from table_exact import circle,P
assert __debug__
PI=F(circle()[1],P)
assert PI<F(3.1415926535897936)
def loglo(a,n):
    x=(F(a)-1)/(F(a)+1)
    return 2*sum(x**(2*j+1)/(2*j+1) for j in range(n))
def constants():
    g=sum(F(1,k) for k in range(1,65))-6*loglo(2,32)-F(1,128)
    for k,b in enumerate([F(1,6),-F(1,30),F(1,42),-F(1,30),F(5,66)],1):
        g+=b/(2*k*64**(2*k))
    err=F(691,2730*12*64**12)+F(18,3**65)
    assert F(.5772156649015318)<g-err<g+err<F(.5772156649015339)
    print('Euler constant bracket OK')
    beta=lambda p,q:F(factorial(p)*factorial(q),factorial(p+q+1))
    J=2*PI*30**4*sum(comb(5,i)*beta(8+i,8) for i in range(6))
    assert J<F(3.6983)**4
    # t=r-1. Primitive of (1+t)t^4(1-t)^4, common denominator L*N^10.
    N=1<<15
    L=lcm(*range(1,12))
    def primitive(x):
        return sum((-1)**k*comb(4,k)*(L//(j+5+k))*x**(j+5+k)*N**(5-j-k) for k in range(5) for j in [0,1])
    # log(1+x/N) >= 2 sum (x/(2N+x))^(2k+1)/(2k+1).
    Z=1<<56
    A=0
    p0=0
    for x in range(N):
        h=2*N+x
        v=Z+2*sum((Z*x**(2*k+1))//((2*k+1)*h**(2*k+1)) for k in range(6))
        p1=primitive(x+1)
        assert p1>=p0
        A+=(p1-p0)*((Z**3+v*v-1)//(v*v))
        p0=p1
    U=PI*450*A/(L*N**10*Z)
    assert U<F(1.3111)**2
    print('chi norms bounded, fourth and second powers',float(J),float(U))
    print('constants PASS')
def check(log,omit=False):
    lines=log.splitlines()
    for f in ('d4_enclosed.cpp','d4c.cpp','../far3/enclosed.h','d4c_head.inc','d4c_body.inc','d4_enclosed.py'):
        assert hashlib.sha256(Path(f).read_bytes()).hexdigest()+' '+f in lines
    assert any(s.startswith('LINK OK ') for s in lines)
    assert 'serial B PASS' in lines and 'END OK' in lines and 'arithmetic flags 0' in lines
    assert 'END NOT-OK' in lines and not any(s.startswith('FAIL ') for s in lines)
    M=[F(0),F(0)]
    caps=[F('805.6'),F('.18')]
    def accept(w):
        assert len(w)==10
        for j,z in enumerate(w):
            x=F(float.fromhex(z));k=j%2
            assert 0<=x<caps[k]
            M[k]=max(M[k],x)
    tail,=[s for s in lines if s.startswith('T ')]
    accept(tail.split()[1:])
    cuts=defaultdict(list);n=0
    for s in lines:
        if not s.startswith('V '):continue
        if omit:
            omit=False;continue
        w=s.split()
        assert 0<=int(w[1])<=9
        d,D,a,b=map(float.fromhex,w[2:6])
        r,R=1600+d,1600+D
        assert 1600<=r<R<=10**7 and 0<=a<b<=3.1415926535897936
        cuts[r].append((1,a,b));cuts[R].append((-1,a,b))
        accept(w[6:]);n+=1
    assert min(cuts)==1600 and max(cuts)==10**7
    active=set()
    for r,events in sorted(cuts.items()):
        for action,a,b in sorted(events):
            if action<0:
                assert (a,b) in active
                active.remove((a,b))
            else:
                assert (a,b) not in active
                active.add((a,b))
        if r==10**7:
            assert not active
        else:
            v=0
            for a,b in sorted(active):
                assert a==v
                v=b
            assert v==3.1415926535897936
    print(n,'target leaves,',len(cuts)-1,'radial slices plus analytic tail')
    print('exact maxima',*M)
    print('D4, DR (nearest)',*map(float,M))
if __name__=='__main__':
    constants()
    if len(sys.argv)>1:
        p=Path(sys.argv[1]);data=p.read_bytes()
        if p.suffix=='.gz':data=gzip.decompress(data)
        else:Path(str(p)+'.gz').write_bytes(gzip.compress(data,mtime=0))
        print('uncompressed SHA256',hashlib.sha256(data).hexdigest())
        log=data.decode()
        check(log)
        try:check(log,True)
        except AssertionError:print('missing first leaf rejected')
        else:raise ValueError('omitted cell accepted')
        print('serial PASS')
