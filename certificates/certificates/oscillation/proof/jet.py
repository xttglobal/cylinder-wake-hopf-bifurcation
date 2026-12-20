"""Directed primal/dual trials. Every stored allowance is tested in the norm used."""
from common import *
from rotate import root
import base,sys,time,resource,hashlib
import twomesh,jetcheck,closing,patchcheck,patchmode
from pairing import S,t
from math import factorial

def proj(n):
    z,w,p=rule(n)
    return np.asarray([[bpair(x,x) for x in (rat(v)*a*(2*j+1) for v,a in zip(w,r))]
                       for j,r in enumerate(p[:15])]).transpose(0,2,1).copy()

def sq(x):
    return box(*root(x))

def inputs(kap):
    r=1/kap
    h,l=map(rat,(closing.H,closing.LC))
    nu,d=closing.NU,closing.SLOPE
    return np.array([box(l),sq(kap),sq(r),box(-h/l),sq(r*rat(closing.T)**2),
                     box(rat(nu.real)),box(rat(nu.imag)),box(h*rat(d.real)),box(h*rat(d.imag))])

def norm2(x):
    m=sum(v*v for v in x)
    return root(m)[1] if m else Q(0)

def sizes(cost):
    assert np.isfinite(cost).all()
    lo,hi,err=[sum(map(rat,v)) for v in cost.T]
    assert lo<=0<=hi and -lo<=hi and err>=0
    a=root(-lo)[0] if lo else Q(0)
    b=root(hi)[1] if hi else Q(0)
    e=root(err)[1] if err else Q(0)
    z=Q('6e-13')
    assert (1-z)**2<1-Q('1e-12')<1+Q('1e-12')<(1+z)**2
    return a*(1-z)-e,b*(1+z)+e,b,e

def paircost(p,c,d,y):
    a,b,r,s=map(Q,p.ravel())
    u,v=rat(y.real),rat(y.imag)
    price=norm2((max(abs(-a-u),abs(b-u)),max(abs(-r-v),abs(s-v))))
    _,_,m,h=c
    _,_,n,k=d
    return price+Q('2e-12')*m*n+Q('1.00000000001')*(h*(n+k)+k*m)

def compare(d,sz,pairs,weights):
    fee=Q(0)
    for j,row in enumerate(sz):
        for n,(a,b,c,e) in enumerate(row):
            i,k=('r',n) if n<13 else ('v',n-13)
            g,h=[rat(np.atleast_2d(d[key])[j,k]) for key in (i+i,'d'+i)]
            if b>g+h:print('norm failure',j,i,k,float(b),float(g+h),float(c-g),float(h),float(e))
            assert b<=g+h
            if n==13: assert a>=g-h
            fee=max(fee,(b-g)/h)
    print('max fraction of norm allowance',up(fee))
    relative=[x/rat(y) for x,y in zip(weights,d['weights'],strict=True)]
    print('weights',list(map(up,weights)),'max ratio',up(max(relative)))
    assert max(relative)<=1
    if pairs is None:return
    for k,P in enumerate(('P','B')):
        frac,where=0,None
        for i in range(13):
            for j in range(6):
                cost=paircost(pairs[k,i,j],sz[k][i],sz[1-k][13+j],d[P][i,j].conjugate() if k else d[P][i,j])
                g,h=[rat(d[v][k,i]) for v in ('rr','dr')]
                a,b=[rat(d[v][1-k,j]) for v in ('vv','dv')]
                allowed=g*b+h*(a+b)+Q('1e-8')*g*a
                if cost/allowed>frac:frac,where=cost/allowed,(i,j)
        print('max fraction of pairing allowance',P,up(frac),'at',where)
        assert frac<1
def weights(bx,vals,edge):
    joint=vals.shape[2]==2
    W=[Q(0)]*9
    L,U=trans(mp.log,Q(1600))
    for i,strip in enumerate(vals):
        x,y=rat(bx[i]),rat(bx[i+1])
        c=(y-x)*y/2
        def side(k,adj):
            sc=trans(mp.exp,-x)[1] if adj else Q(1)
            coeff=[Q(1) if joint else Q(S)**a*Q(t)**b for a,b in jetcheck.orders[:strip.shape[2]]]
            def stack(u):
                return [sc*sum(a*rat(b) for a,b in zip(coeff,p,strict=True)) for p in u]
            return stack(strip[:,k,:,0]),stack(strip[:,k,:,1])
        def velocity(k):
            w=[Q(1) if joint else Q(S)**a*Q(t)**b for a,b in jetcheck.orders[:strip.shape[2]]]
            return sum(a*norm2(map(rat,strip[:,k,j,2])) for j,a in enumerate(w))
        def mul(a,b):
            return sum(x*y for x,y in zip(a,b))
        if joint:
            u,m=side(0,False)
            z,n=side(1,True)
            W[3]+=mul(m,n)
            W[4]+=mul(m,m)
            W[5]+=velocity(1)**2
            if x<=U:
                W[0]+=c*max(u)**2
                W[1]+=c*max(z)**2
                W[2]+=root(c)[1]*norm2(min(a*b,g*h) for a,b,g,h in zip(u,n,z,m))
            if y>=L:
                W[6]+=mul(m,m)
                W[7]+=mul(n,n)
                W[8]+=mul(m,n)
        else:
            z,m=side(0,edge[1])
            if x<=U:W[0]+=c*max(z)**2
            if y>=L:W[1]+=mul(m,m)
            if i>=edge[0]:W[2]+=mul(m,m)
            if i==edge[0]:W[3]=velocity(0)
    if joint:return [root(u)[1] if u and i in (0,1,4,5,6,7) else u for i,u in enumerate(W)]
    return [root(u)[1] for u in W[:3]]+[W[3]]
def report(t0,i):
    print('strips',i,'seconds %.2f rss %.3f GiB'%(time.monotonic()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20),flush=True)

def patchinput(nm,adj,d):
    path='runs/sharp'+nm
    F,w,_,sha,grid=patchcheck.load(path,'runs/patch'+nm,adj)
    assert sha==d['sha'] and grid==d['grid'] and d['adj']==adj and d['corrected']==patchcheck.digest(w)
    bx,bt=F.bx,F.bt
    assert np.array_equal(bx,d['bx'])
    f=twomesh.number(bx,bt)
    with np.load(path+'_00.npz') as u:
        v=np.zeros_like(w)
        ids=F.gm[:,patchmode.extend(9)]
        v[ids]=u['x'][f.gm]
        assert np.array_equal(v[ids],u['x'][f.gm])
    return F,w,v

def run(name,stop=0):
    t0=time.monotonic()
    patch=name.startswith('patch')
    nm=name[-1] if patch else name
    joint=nm=='jet'
    adj=nm=='Z'
    assert nm in ('jet','U','Z') and not (joint and patch)
    path='runs/'+(name if patch else 'jetC' if joint else 'sharp'+nm)
    with np.load(path+'_data.npz') as z:d=dict(z)
    with np.load('runs/jetC_data.npz') as z:kap=rat(z['kap'])
    if joint:
        F,X,Y=jetcheck.read(base.base,path+'u',path+'z')
        assert d['lam']==closing.LC==F.lam and rat(F.kap)==kap
        assert np.array_equal(F.trial_sha,d['trials'])
        bx,bt=F.bx,F.bt
    elif patch:
        F,X,Y=patchinput(nm,adj,d)
        bx,bt=F.bx,F.bt
    else:
        bx,bt,F,X,sha=twomesh.trial(path,adj)
        grid=hashlib.sha256(bx.tobytes()+bt.tobytes()).hexdigest()
        assert sha==d['sha'] and grid==d['grid'] and adj==d['adj']
    nx,nt=F.nx,F.nt
    edge=None
    if not joint:
        e,=np.flatnonzero(bx==base.stored().bx[165])
        assert Q(154000)<trans(mp.exp,rat(bx[e]))[0]<trans(mp.exp,rat(bx[e]))[1]<155000
        assert rat(bx[e+1])-rat(bx[e])>Q('.15')
        edge=e,adj
        if patch:
            assert np.array_equal(X[F.gm[e*nt:]],Y[F.gm[e*nt:]]) and not d['exterior']
    if stop and not Path('runs/v-'+nm+'-0.npz').exists():
        A=np.ones((stop,nt,12,11,11))
        T=np.zeros((stop,nt,12))
        print('SAMPLE synthetic flow')
    else:
        _,_,A,T=base.read(nm,bx,bt)
        assert A.shape==(nx,nt,12,11,11) and T.shape==A.shape[:3] and T.min()>=0
    n,p=(20,9) if patch else (18,7)
    angles=widths(bt,True)
    z,w,_=rule(n)
    lg,L=leg(n),proj(n)
    dx,dt=[tabs(b,n,p=p,angular=k)[1] for k,b in enumerate((bx,bt))]
    sx,st=[tabs(b,n,p=p,stress=True,angular=k)[1] for k,b in enumerate((bx,bt))]
    nc=1 if patch else 6
    ns=2 if patch or joint else 1
    metrics=np.zeros((nx,nt,ns,nc,3))
    costs=np.zeros((nx,ns,19,3))
    pairs=np.zeros((nx,2,13,6,2,2))
    test=api('patch' if patch else 'columns',2,16,'jet')
    params=inputs(kap)
    report(t0,0)
    for i in range(nx):
        ids=F.gm[i*nt:(i+1)*nt]
        a=rat(bx[i+1])-rat(bx[i])
        area=np.array([box(-a*rat(l),a*rat(h)) for l,h in angles])
        def data(X):
            return np.ascontiguousarray(X[ids] if patch else X[ids].transpose(0,2,1))
        assert test(nt,-1 if joint else int(adj),dx[i],dt,sx[i],st,lg,L,w,area,A[i],T[i],
                    params,data(X),data(Y) if ns==2 else w,costs[i],metrics[i],pairs[i])==nt
        if i+1==stop:
            report(t0,stop)
            print('SAMPLE',stop)
            return
        if (i+1)%100==0:report(t0,i+1)
    assert not stop and np.isfinite(metrics).all()
    report(t0,nx)
    sz=[[sizes(costs[:,k,j]) for j in range(19)] for k in range(ns)]
    np.savez('runs/v-cells-'+name+'.npz',bx=bx,metrics=metrics,costs=costs,pairs=pairs)
    if patch:
        for k in range(2):
            a,b,c,e=sz[k][k]
            u,v,g,h=sz[k][13]
            m=norm2(map(rat,metrics[:,:,k,0,2].flat))
            row=list(map(rat,d['acc'][k]))
            print('patch',name,k,'stress',up(b),'V',up(v),'velocity',up(m))
            assert b<=row[0]+row[1] and v<=row[2]+row[3] and m<=row[4]
        m=[norm2(map(rat,row)) for row in metrics[:,:,0,0,2]]
        F=max(u/rat(v) for u,v in zip(m,d['mass'],strict=True))
        print('max mass ratio',up(F))
        assert F<=1
    else:
        P=None
        if joint:
            assert np.isfinite(pairs).all()
            P=np.empty(pairs.shape[1:],object)
            for ix in np.ndindex(P.shape):
                P[ix]=sum(map(rat,pairs[(slice(None),*ix)]))
        compare(d,sz,P,weights(bx,metrics,edge))
    report(t0,nx)
    print('COMPLETE',name,nx,nt,nx*nt)
if __name__=='__main__':run(sys.argv[1],*map(int,sys.argv[2:]))
