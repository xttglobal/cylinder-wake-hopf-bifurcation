"""Products of the fixed modes and the mean trial before the join."""
from common import *
from math import factorial
import time,hashlib,importlib.util
from rotate import root
from jet import report
from pairing import s0
_spec=importlib.util.spec_from_file_location("directed_modes","proof/modes.py")
modes=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(modes)

class I:
    def __init__(self,a,b=None):
        self.l=Q(a)
        self.h=Q(a if b is None else b)
        assert self.l<=self.h
    def __neg__(self):
        return I(-self.h,-self.l)
    def __add__(self,x):
        if not isinstance(x,I):x=I(x)
        return I(self.l+x.l,self.h+x.h)
    __radd__=__add__
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return (-self)+x
    def __mul__(self,x):
        if not isinstance(x,I):x=I(x)
        a=[v*u for v in (self.l,self.h) for u in (x.l,x.h)]
        return I(min(a),max(a))
    __rmul__=__mul__
    def trig(self,fn):
        m=rat((self.l+self.h)/2)
        r=max(m-self.l,self.h-m)
        a,b=trans(fn,m)
        return I(a-r,b+r)
    def mono(self,fn,dec=False):
        a=-rat(up(-self.l))
        b=rat(up(self.h))
        if dec:a,b=b,a
        return I(trans(fn,a)[0],trans(fn,b)[1])
    def pair(self):
        return bpair(self.l,self.h)
    def box(self):
        return box(self.l,self.h)
R=1280
PI0=I(*PI)
join=I(*trans(mp.log,Q(R)))
lam=I('23.463916','23.464021')
B=(R*lam).mono(mp.sqrt)
rt=PI0.mono(mp.sqrt)
def traces(coef,a,b):
    v=rat(coef[0])
    c=rat(coef[2])/R
    T=I(rat(a)*ANGLE[0],rat(b)*ANGLE[1])
    # Angular cells touching the wake lie wholly in the constant part of chi.
    y=B*(T*Q(1,2)).trig(mp.sin)
    if y.l>9:
        # This bound includes both cut and uncut wake functions.
        f=[I('-1e-18','1e-18')]*3
        g=f
    else:
        assert T.h<PI[0]/2
        d=B*(T*Q(1,2)).trig(mp.cos)*Q(1,2)
        h=-y*Q(1,4)
        z=y*y; w=(-z).mono(mp.exp)
        def lift(s0,s1,s2):
            return [s0,s1*d,s1*h+s2*d*d]
        f=lift(v*PI0*y.mono(mp.erfc,True)+c*y*w,
               w*(-2*v*rt+c*(1-2*z)),
               w*(4*v*rt*y+c*y*(4*z-6)))
        # D_y = [-A(1-2z) + c(-.5-2z+2z^2)] exp(-z).
        g=lift(-y*w*(v*rt+c*(Q(1,2)+z)),
               w*(-v*rt*(1-2*z)+c*(-Q(1,2)-2*z+2*z*z)),
               w*y*(v*rt*(6-4*z)+c*(-3+12*z-4*z*z)))
    f[0]+=v*(T-PI0)
    f[1]+=v
    for k in range(1,5):
        t=k*T
        u=rat(coef[k+(k>1)])/R
        s=u*t.trig(mp.sin)
        for j,q in enumerate((s,k*u*t.trig(mp.cos),-k*k*s)):
            f[j]+=q;g[j]-=k*q
    return [[v.pair() for v in y] for y in (f,g)]

def spline(g,s,ang,n):
    a=I(*ANGLE) if ang else I(1)
    k=[rat(x)*a for x in g]
    if not ang:k[-1]=join
    vals=np.array([(rat(x)*a).box() for x in s])
    K=[k[0]]*7+k+[k[-1]]*7
    idx=np.searchsorted(g,s[:-1],side='right')-1
    assert np.all(g[idx]<=s[:-1]) and np.all(g[idx+1]>=s[1:])
    z,w,_=rule(n)
    tab=np.empty((len(idx),3,8,2,n))
    assert api('spline',1,5,'output')(len(idx),np.array([x.box() for x in K]),vals,idx,z,tab)==len(idx)
    ix=idx[:,None]+np.arange(8)
    if ang:return ix,tab
    H=[]
    for i in range(len(K)-8):
        t=sum(K[i+1:i+8])*Q(1,7)-join
        if i>=len(K)-10:v=I(1)
        elif t.h<-1:v=I(0)
        else:
            assert t.l>-1
            v=(1+t)*(1+t)*(1-2*t)
        H.append([v.box(),(t*v).box()])
    return ix,tab,np.array(H)[ix].transpose(0,2,1,3).copy()

def exterior(coef):
    v,b,c,*other=map(lambda x:abs(rat(x)),coef)
    u=c/R
    s=sum((i+1)*z for i,z in enumerate([b]+other))/R
    assert v<Q('.002') and u<Q('.002')
    P=PI[1];q=rt.h
    tx=v+3*(P*v+u)+(2*v*q+u)*B.h/2+s
    rx=q*v+Q(3,2)*u+s
    bound=root(tx*tx+rx*rx)[1]/R
    assert bound<Q('.001')
    print('velocity exterior supremum',up(bound))
    assert B.l*trans(mp.sin,Q(1,16))[0]>9
    assert 2*81*trans(mp.exp,Q(-81))[1]<Q('1e-20')
    other=root((v+s+Q('1e-20'))**2+(s+Q('1e-20'))**2)[1]/R
    return (1600**2-R**2)*(bound**4/8+P*other**4)

def run():
    start=time.monotonic()
    h='d5f1f3da9894ff26fd1d07f651ec8a3f4b99d5953c4d98eaee4f4f9635ca9125'
    assert hashlib.sha256(Path('runs/mean.npz').read_bytes()).hexdigest()==h
    with np.load('runs/mean.npz') as z:
        assert z['p']==7 and not z['adj']
        X,Y,coef=[z[v].copy() for v in ('bx','bt','coef')]
    assert X[0]==Y[0]==0 and Y[-1]==np.pi and join.l>rat(X[-2])
    X[-1]=up(join.h)
    data=coef[:-6].reshape(len(X)+6,3,len(Y)+6)
    assert not np.any(data[[0,1,-1,-2],0])
    assert not np.any(data[:,:2,[0,-1]])
    bx,bt,fixed=modes.fixed()
    n=20
    x=np.union1d(X,bx[bx<=X[-1]])
    y=np.union1d(Y,bt)
    assert bx[-1]>X[-1]
    ix,t=tabs(bx,n,split=x)
    iy,r=tabs(bt,n,split=y,angular=True)
    u,p,H=spline(X,x,False,n)
    v,q=spline(Y,y,True,n)
    S=np.array(box(Q(s0)))
    f=np.array([traces(coef[-6:],a,b) for a,b in zip(y,y[1:])])
    z,w,_=rule(n)
    ht=widths(y,True)
    result=np.zeros((len(ix),4))
    calc=api('output',1,14,'output')
    report(start,0)
    assert Q('1.00000002')>(1+2*Q('.114')**6/factorial(6))**2
    for i,l in enumerate(ix):
        a,b=map(rat,x[i:i+2])
        assert 0<b-a<Q('.057')
        ir=np.array([up(trans(mp.exp,-a-(b-a)*rat(o))[1]) for o in z])
        area=np.array([box(-(b-a)*rat(g),(b-a)*rat(h)) for g,h in ht])
        mean=np.ascontiguousarray(data[u[i,None,:,None],0,v[:,None,:]])
        F=fixed[:,l][:,iy].copy()
        assert calc(len(iy),t[i],r,p[i],q,w,ir,S,area,F[0],F[1],mean,H[i],f,result[i])==len(iy)
    report(start,len(ix))
    caps=list(map(Q,(".0113400177",".00023143135",".00025471970")))
    costs=[root(sum(map(rat,row)))[1] for row in result.T[:3]]
    inside=sum(map(rat,result[:,3]))
    collar=exterior(coef[-6:])
    print('fourth power before join, collar, total norm',up(inside),up(collar),up(root(root(inside+collar)[1])[1]))
    assert inside+collar<Q('.04793')**4
    print('mean trial, source hash',h)
    print('velocity × primal, velocity × dual, curl × dual',*map(up,costs))
    assert all(x<y for x,y in zip(costs,caps,strict=True))
    print('certified caps',*map(str,caps))
    print('COMPLETE',len(ix),len(iy),len(ix)*len(iy))
if __name__=='__main__':run()
