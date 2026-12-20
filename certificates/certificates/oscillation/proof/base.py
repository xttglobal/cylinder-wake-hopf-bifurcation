"""Enclose the fixed flow in trial cell coordinates."""
import sys,time,math,hashlib,resource
from common import *
import shared,fem,flow,shards
base='runs/base_spline.npz'
def stored():
    assert hashlib.sha256(open(base,'rb').read()).hexdigest()=='262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'
    S=shared.check(base)
    assert S.nth==11 and S.p==12
    for t,K in zip(S.ms,S.K):
        assert all(rat(a)+rat(b)==22 for a,b in zip(t[-13:-1][::-1],K[-12:]))
    return S
def grid(name):
    if name in ('sep1','sep2'):
        kw=dict(hx=.0375,ht=.15,hT=.35,gx=.4,hr=5,rmax=1100,gw=.05,rw=3000,wall=(1.6,.0125,.45,3.1416,.075)) if name=='sep1' else dict(gx=.4,hT=.35,hr=4,rmax=150,hx=.075,ht=.15)
        return fem.grid(flow.Base(base),**kw)
    if name=='U':
        with np.load('proof/gridU.npz') as z:return z['bx'],z['bt']
    with np.load('runs/'+dict(jet='jetCu',U='sharpU',Z='sharpZ')[name]+'_00.npz') as v:
        return v['bx'],v['bt']
@lru_cache(None)
def basis(z):
    p=12
    assert z[p]<=-1 and z[p+1]>=1
    b=[[Q(1)]]
    for d in range(1,p+1):
        c=[[Q(0)]*(d+1) for _ in range(d+1)]
        for k,row in enumerate(b):
            lo,hi=z[p-d+1+k],z[p+1+k]
            for m,x in enumerate(row):
                u=x/(hi-lo)
                c[k][m]+=hi*u
                c[k][m+1]-=u
                c[k+1][m]-=lo*u
                c[k+1][m+1]+=u
        b=c
    return np.array([[box(v) for v in row] for row in b])
def transfer(K,j,a,b):
    return basis(tuple((2*k-a-b)/(b-a) for k in K[j-12:j+14]))
def exponential(a,b):
    c,h=(a+b)/2,(b-a)/2
    assert 0<h<Q(1,4)
    out=np.zeros((4,15,2))
    for i,k in enumerate((1,-1,-2)):
        e,f=trans(mp.exp,k*c)
        for j in range(14):
            u=(k*h)**j/math.factorial(j)
            out[i,j]=box(min(u*e,u*f),max(u*e,u*f))
        out[i,14]=box(2*f*(k*h)**14/math.factorial(14))
    out[3,0]=box(c)
    out[3,1]=box(h)
    return out
@lru_cache(None)
def trig(a,b):
    assert 0<=a<b<=11
    out=[]
    for k in (1,2):
        p,q=[k*(a+b)*z/22 for z in PI]
        h,H=[k*(b-a)*z/22 for z in PI]
        mid=rat(p)
        r=max(abs(q-mid),abs(p-mid))
        def one(fn):
            a,b=trans(fn,mid)
            return a-r,b+r
        s,c=one(mp.sin),one(mp.cos)
        cycle=(s,c,(-s[1],-s[0]),(-c[1],-c[0]))
        for u in (0,1):
            def coeff(j):
                v=[x*y**j/math.factorial(j) for x in cycle[(u+j)%4] for y in (h,H)]
                return box(min(v),max(v))
            out.append([coeff(j) for j in range(14)]+[box(H**14/math.factorial(14))])
    return np.array(out)
def radial(S,e,mode):
    nodes=S.bx[e:e+2]
    a,b=map(rat,nodes)
    X=transfer(list(map(rat,S.tx)),e+12,a,b)
    lev=S.lev[e:e+13]
    knots=np.unique(np.concatenate([S.ms[i] for i in set(lev)]))
    m=len(knots)-1
    z=list(map(rat,knots))
    ht=np.array([box(22/((v-u)*PI[1]),22/((v-u)*PI[0])) for u,v in zip(z,z[1:])])
    st=np.array([trig(u,v) for u,v in zip(z,z[1:])])
    T,maps,idx,lookup=[],[],[],{}
    rows={}
    for i in lev:
        if i not in rows:
            K=S.K[i]
            js=np.searchsorted(K,knots[:-1],side='right')-1
            assert np.all(K[js]<=knots[:-1]) and np.all(knots[1:]<=K[js+1])
            J=list(map(rat,K))
            col=[]
            for j,u,v in zip(js,z,z[1:]):
                B=transfer(J,j,u,v)
                if id(B) not in lookup:
                    lookup[id(B)]=len(T)
                    T.append(B)
                col.append(lookup[id(B)])
            rows[i]=col,js[:,None]-12+np.arange(13)
        col,ix=rows[i]
        maps.append(col)
        idx.append(ix)
    u=np.empty((m,1+mode,13,13),np.longdouble)
    for k in range(mode+1):
        for l,ix in enumerate(idx):
            u[:,k,l]=S.u[k][e+l][0][ix]
    assert u.dtype.itemsize==16 and np.finfo(u.dtype).nmant==63
    B=np.empty((m,12 if mode else 14,197))
    assert api('power',2,10,'base')(m,int(mode),X,np.stack(T),np.array(maps,np.int64).T.copy(),
        u.view(float),np.array(box(2/(b-a))),ht,exponential(a,b),st,np.array(box(rat(.04))),B)==m
    return z,B
@lru_cache(None)
def restrict(u,h,n,poly):
    # Legendre expansion of successive powers or Legendre polynomials at u+h*t.
    assert 0<h<=1 and abs(u)+h<=1
    A=np.full((14,n),Q(0),object)
    A[0,0]=Q(1)
    for i in range(n-1):
        for k in range(i+1):
            a=A[k,i]
            A[k,i+1]+=u*a
            t=h*a/(2*k+1)
            if k: A[k-1,i+1]+=k*t
            A[k+1,i+1]+=(k+1)*t
        if not poly and i:
            for k in range(i+2):
                A[k,i+1]=((2*i+1)*A[k,i+1]-i*A[k,i-1])/(i+1)
    return np.array([[bpair(c,c) for c in col] for col in A.T]).transpose(0,2,1).copy()
@lru_cache(None)
def maps(l,r,a,b):
    x,y=max(l,a),min(r,b)
    assert x<y
    P=restrict((x+y-l-r)/(r-l),(y-x)/(r-l),14,True)
    T=restrict((x+y-a-b)/(b-a),(y-x)/(b-a),11,False)
    w=2*np.arange(11)+1
    U=(float((y-x)/(b-a))*w[:,None]*T[:,0,:11])@(P[:,0,:11].T/w[:,None])
    return np.concatenate((P,T)),U
def angular(z,t):
    assert z[0]==t[0]==0 and z[-1]==t[-1]==11
    i=j=0
    ids=[]
    while i+1<len(z) and j+1<len(t):
        a,b=z[i+1],t[j+1]
        M,U=maps(z[i],a,t[j],b)
        ids.append((i,j,M,U))
        if a<=b:i+=1
        if b<=a:j+=1
    assert i==len(z)-1 and j==len(t)-1
    return tuple(map(np.array,zip(*ids)))
def digest(*args):
    h=hashlib.sha256()
    for a in args:
        assert a.dtype==np.float64 and a.flags.c_contiguous and np.isfinite(a).all()
        h.update(repr(a.shape).encode())
        h.update(a)
    return h.hexdigest()
def read(name,bx=None,bt=None):
    a,b,A,R=shards.read(name)
    if bx is not None:
        assert np.array_equal(a,bx) and np.array_equal(b,bt)
    token='COMPLETE '+name+' '+digest(a,b,A,R)
    assert token in Path('proof/base-'+name+'.txt').read_text().splitlines()
    return a,b,A,R
def run(name,stop=0,cached=False):
    S=stored()
    bx,bt=grid(name)
    mode=not name.startswith('sep')
    if cached:
        import source
        assert mode
        ids=source.read_all()
        print('cached 165 source strips')
    nx,nt=len(bx)-1,len(bt)-1
    assert bx[0]==bt[0]==0 and bt[-1]==np.pi and min(np.diff(bx))>0 and min(np.diff(bt))>0
    print('mesh',name,nx,nt,'mode',mode)
    x=list(map(rat,bx))
    t=[rat(v)*11/rat(np.pi) for v in bt]
    f=12 if mode else 14
    A=np.zeros((nx,nt,f,11,11))
    R=np.zeros((nx,nt,f))
    t0=time.monotonic()
    e=-1
    verify=api('verify',2,5,'base')
    def report(i):
        print('strips',i,'seconds %.2f rss %.3f GiB'%(time.monotonic()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20),flush=True)
    for i in range(nx):
        if i==stop and stop:
            report(i)
            return
        if x[i]<rat(S.bx[165]):
            k=np.searchsorted(S.bx,bx[i],side='right')-1
            l,r=map(rat,S.bx[k:k+2])
            assert 0<=k<165 and l<=x[i]<x[i+1]<=r
            if e!=k:
                e=k
                z,B=source.get(e,ids) if cached else radial(S,e,mode)
                cells,js,T,U=angular(z,t)
                F=B[cells]
            X,V=maps(l,r,x[i],x[i+1])
        else:
            assert name in ('U','Z') and x[i]>=rat(S.bx[165])
            if e!=-2:
                e=-2
                _,js,T,U=angular(t,t)
                st=np.array([trig(u,v) for u,v in zip(t,t[1:])])
            F=np.zeros((nt,f,197))
            assert api('uniform',2,3,'base')(1,nt,exponential(x[i],x[i+1]),st,F)==nt
            X,V=maps(x[i],x[i+1],x[i],x[i+1])
        n=len(js)
        assert len(set(js))==nt
        body=F[:,:,:196].reshape(n,f,14,14)
        np.add.at(A[i],js,V@body@U[:,None].swapaxes(-1,-2))
        err=np.empty((n,f))
        assert verify(n,f,X,T,F,A[i,js],err)==n
        np.maximum.at(R[i],js,err)
        if (i+1)%150==0: report(i+1)
    report(nx)
    assert not stop
    print('maxima',R.max((0,1)))
    shards.save(name,bx,bt,A,R)
    print('COMPLETE',name,digest(bx,bt,A,R))
if __name__=='__main__': run(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 0,sys.argv[3:]==['cached'])
