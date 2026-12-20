"""Full-row estimate in 1600 < |x| < fl(1600.005). See Section 12."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import hashlib
import sys
from fractions import Fraction as Q
from pathlib import Path
import numpy as np

sys.dont_write_bytecode=True
FAR=Path('../exterior')
sys.path.insert(0,str(FAR/'far3'))
from cover import covered,merge

def ring():
    limit=list(map(Q,['.170','.238','.161','.010','.088']))
    for file,digest in [
            ('a_ring','d7d7c993b63df0d58bdae17ccc98baaa206fe50d88f4d7dbfd079b8c1c70ef14'),
            ('b_chk_ring','8cfd4ea15a2ad9590adbbbec71228bd47bee2f74a462933b55406322aa4a35a4')]:
        p=FAR/'far3/runs'/(file+'.txt')
        assert hashlib.sha256(p.read_bytes()).hexdigest()==digest
        iv,bad,n=covered([str(p)],Q('.28'),Q('.28'))
        assert not bad and any(x<=Q(1600.005) and Q(1600.00501)<=y for x,y in merge(iv))
        rows=[s.split() for s in p.read_text().splitlines() if s.startswith('C ')]
        assert len(rows)==n and all(w[10]=='|' for w in rows)
        caps=[max(Q(w[i]) for w in rows)+Q('.00006') for i in range(11,16)]
        assert all(0<c<=b for c,b in zip(caps,limit))
        print(file,n,'cells, full rows',*map(float,caps))
    return limit

class I:
    def __init__(self,a,b):
        self.lo=a-1e-13*(1+abs(a))
        self.hi=b+1e-13*(1+abs(b))
    def __add__(self,o):
        if isinstance(o,I):return I(self.lo+o.lo,self.hi+o.hi)
        return I(self.lo+o,self.hi+o)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,o):return self+-o
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        if not isinstance(o,I):o=I(o,o)
        v=[x*y for x in (self.lo,self.hi) for y in (o.lo,o.hi)]
        return I(np.minimum.reduce(v),np.maximum.reduce(v))
    __rmul__=__mul__
    def mag(self):return np.maximum(abs(self.lo),abs(self.hi))

def series(t):
    L=np.log(t/2)+.57721566490153286
    w,H,u,v=1.,0.,-L,1.
    for k in range(1,21):
        H+=1/k
        w=w*(t/2)**2/k**2
        u=u+w*(H-L)
        v=v+w*(1-2*k*(H-L))
    return u,v

def columns():
    # Axial derivative only, in the reflected wake convention of Section 11.
    g=np.linspace(-1,1,201)
    c=I(g[:-1],g[1:])
    b=np.sqrt(np.maximum(0,(1-c*c).hi))+1e-12
    f=1/(4*np.pi)
    def bound(qU,J,Z):
        A=(1+c)*qU+(1-2*c*c)*Z
        B=b*(qU+J-2*c*Z).mag()
        D=2*(qU-c*J)-A
        return np.max(np.hypot(B,np.maximum(A.mag(),D.mag())))+1e-9
    small=bound(I(0,.0002),I(f-.0002,f+.0002),f*c+I(-.0002,.0002))
    t=np.geomspace(1e-4,1,1001)[:,None]
    t[0,0],t[-1,0]=.0001,1.
    u,v=series(t)
    r=I(t[:-1],t[1:])
    tc=r*c
    e=I(f*np.exp(tc.lo),f*np.exp(tc.hi))
    U=e*I(u[1:]-1e-10,u[:-1]+1e-10)
    tV=e*I(v[1:]-1e-10,v[:-1]+1e-10)
    Z=(tV-f)*I(1/r.hi,1/r.lo)
    large=bound(r*(1-c)*U,tV-r*U,Z)
    print('scaled axial columns, tiny and remaining t',small,large)
    assert .06<max(small,large)<.20
    # At c=0, b=1, differentiate bZ directly at t=1.
    u,v=series(1.)
    assert f*(v-u)>.01
    print('omitting J in the off-diagonal at c=0 rejected')
    return max(small,large)

def strip_grid(axial=None,wide=False):
    # Reuse the original partition, source enclosures, outer kernel and weights.
    p=FAR/'strip.py'
    data=p.read_bytes()
    assert hashlib.sha256(data).hexdigest()=='7e7e6821cd2090480f81ef0613a5bf27e1322eb56515125a59ff5047b4699e28'
    code=data.decode()
    old,=[line for line in code.splitlines() if line.startswith('    sg = CT[-1]')]
    if wide:
        assert code.count('L0, L1 = 23.44, 23.49;')==1
        code=code.replace('L0, L1 = 23.44, 23.49;', 'L0, L1 = 23.43999999, 23.49000001;')
    if axial is not None:
        new=f'    sg = {axial}*((P1+P2)*J1(4*ell)+(Q1+Q2)*J2(4*ell))'
        code=code.replace(old,new)
    code=code.split("print('c_grad")[0]
    env={}
    exec(compile(code,str(p),'exec'),env)
    if axial is not None:
        # Only the axial row is valid with this replacement.
        return env['worst'][2],env['parts'][2]
    return env['worst']

def strip():
    w,parts=strip_grid(.20)
    print('row k=2, strip sources',w,'inner and outer',*parts)
    assert .10<w<.12

def main():
    assert __debug__ and len(sys.argv)==1
    r=ring()
    columns()
    strip()
    d=Q(1600.005)-1600
    assert Q('.005')<=d<=Q('.005000000001')
    assert Q('3.982')**5>10**3
    radial=d/Q('.4')*Q('1.1')*80*Q('3.982')*Q('5.2205')/(Q('.5085')*40*Q('7.2'))*40/30
    assert radial<Q('.21')
    out=[Q('1.517')*r[0]+Q('.0245'), r[1]+Q('.34')*Q('.21'),
         Q('1.12')*r[2]+Q('.12'), Q('1.517')*r[3]+Q('.0062')]
    out.append(out[2]*Q('5.2205')/Q('5.8808'))
    print('radial integral',float(radial),'full rows',*map(float,out))
    assert Q('.25')<max(out)<Q('.34')
    print('PASS .34, reduced .25 comparison and .06 column control rejected')

if __name__=='__main__':main()
