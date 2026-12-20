"""Second harmonic. Retain archived scalar inputs only after direct comparison."""
from common import *
from jet import proj,sq,sizes,norm2,paircost,report
from rotate import root
import importlib.util
_spec=importlib.util.spec_from_file_location("directed_modes","proof/modes.py")
modes=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(modes)
import doublecheck as double,base,sys,time,hashlib,fem
from types import SimpleNamespace
from math import factorial
from pairing import s0,lam,H0

def expm(bx,n):
    z,w,P=rule(n)
    def row(a,b):
        h=rat(b)-rat(a)
        assert 0<h<Q('.11')
        g,r=trans(mp.exp,-rat(a)-rat(b))
        for y in z:
            x=h*(1-2*rat(y))
            u=sum(x**j/factorial(j) for j in range(11))
            assert u>0
            yield box(g*u,r*u)
        yield box(2*r*h**11/factorial(11))
    return np.array([list(row(a,b)) for a,b in zip(bx,bx[1:])])
def run(stop=0):
    t0=time.monotonic()
    with np.load('runs/doubleC_data.npz') as z:d=dict(z)
    bx,bt,fixed=modes.fixed()
    nx,nt=len(bx)-1,len(bt)-1
    edge=300
    assert bx[edge]<7
    F=SimpleNamespace(nx=edge,nt=nt,par='o',p=7)
    fem.Fem.number(F)
    def get(k,name,key):
        with np.load('runs/'+name+'.npz') as z:
            assert np.array_equal(z['bx'],bx[:edge+1]) and np.array_equal(z['bt'],bt)
            assert z['p']==7 and z['adj']==k and z['kap']==double.KAP
            v=z['x']
            assert v.dtype==np.complex128 and v.shape==(F.N+1,) and not v[-1]
            assert hashlib.sha256(v.tobytes()).hexdigest()==d[key]
            return v
    x,y=get(0,'h2C','ph'),get(1,'d2C','dh')
    if stop and not Path('runs/v-jet-0.npz').exists():
        A=np.ones((stop,nt,12,11,11)); T=np.zeros((stop,nt,12))
        print('SAMPLE synthetic flow')
    else:
        _,_,A,T=base.read('jet',bx,bt)
        assert A.shape==(nx,nt,12,11,11) and T.shape==A.shape[:3] and T.min()>=0
    n=25
    l=leg(n)
    p=proj(n)
    w=rule(n)[1]
    s=expm(bx,n)
    ax,ay,sx,sy=[tabs(b,n,stress=q,angular=k)[1] for q in (0,1) for k,b in enumerate((bx,bt))]
    angles=widths(bt,True)
    cost=np.zeros((nx,10,3))
    pair=np.zeros((nx,8,2,2))
    metrics=np.zeros((nx,nt,2,1,3))
    k=rat(double.KAP)
    params=np.array([sq(k),sq(1/k),box(2*Q(double.omega)),box(Q(lam)),sq(Q(1,2)),sq(1/(2*k)),
                     box(Q(s0)),box(Q(s0+lam/H0)),box(1/Q(H0))])
    calc=api('harmonic',2,19,'double')
    report(t0,0)
    for i in range(nx):
        a=rat(bx[i+1])-rat(bx[i])
        area=np.array([box(-a*rat(l),a*rat(h)) for l,h in angles])
        ids=F.gm[i*nt:(i+1)*nt]
        assert calc(nt,int(i<edge),ax[i],ay,sx[i],sy,l,p,w,area,A[i],T[i],params,s[i],fixed[0,i],fixed[1,i],
                    x[ids],y[ids],cost[i],metrics[i],pair[i])==nt
        if i+1==stop:
            report(t0,stop)
            print('SAMPLE',stop)
            return
    assert not stop
    report(t0,nx)
    from jet import weights
    inn=weights(bx[:edge+1],metrics[:edge],None)[:3]
    assert all(u<rat(v) for u,v in zip(inn,d['inn'],strict=True))
    print('inner',*map(up,inn))
    sz=[sizes(cost[:,i]) for i in range(10)]
    for i,(_,b,c,e) in enumerate(sz):
        tr=rat(d['n'][i])+rat(d['e'][i])
        print('norm',i,'upper',up(b),'tail and nodes',up(e),'allowance',up(tr))
        assert b<=tr
    for i in range(2):
        m=norm2(map(rat,metrics[:,:,i,0,2].flat))
        print('mass',i,up(m))
        assert m*root(k)[1]<rat(d['mass'][i])+rat(d['e'][i])
    frac=Q(0)
    for i,(j,h) in enumerate(d['pairs']):
        z=np.array([[sum(map(rat,pair[:,i,r,s])) for s in range(2)] for r in range(2)],object)
        fee=paircost(z,sz[j],sz[h],d['J'][i])
        g,a=map(rat,d['n'][[j,h]])
        x,y=map(rat,d['e'][[j,h]])
        frac=max(frac,fee/(g*y+x*(a+y)+Q('1e-8')*g*a))
    print('max fraction of pairing allowance',up(frac))
    assert frac<1
    double.bounds(d)
    double.bounds(d,True)
    report(t0,nx)
    print('COMPLETE double',nx,nt,nx*nt)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
