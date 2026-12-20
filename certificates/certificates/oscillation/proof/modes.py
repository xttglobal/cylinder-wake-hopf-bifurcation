"""Verified mode differences, masses, trace, multipliers and overlaps."""
from math import floor,ceil
from functools import lru_cache
from fractions import Fraction as F
import hashlib,json,sys,time,resource
from pathlib import Path
from types import SimpleNamespace
import gmpy2 as mp
import numpy as np
from common import api,box,widths,trans,rat,up,Q,rule,tabs
import fem,portable,patchcheck,twomesh,meanchange,overlap
from patchbound import sqrt
from localize import modulus
from pairing import s0,S,t

assert rat(.035)>Q(35,1000)
sc=np.array(box(Q(s0)))
def f(x):
    return F(float(x))
def sqsum(x):
    return sum(map(f,x))
def inv(b):
    return np.array([up(trans(mp.exp,-rat(x))[1]) for x in b[:-1]])
def blocks(nx,nt,process):
    count=0
    for a in range(0,nx,16):
        b=min(nx,a+16)
        assert count==a*nt
        result=process(a,b)
        assert result==(b-a)*nt
        count+=result
    assert count==nx*nt
    print('COMPLETE',nx,nt,count,'cells',flush=True)

@lru_cache(None)
def fixed():
    bx,bt,data,power=portable.read()
    ix,it=[6*np.arange(len(b)-1)[:,None]+portable.LOCAL for b in (bx,bt)]
    a=np.ldexp(data[:,:,0].astype(float),power)+1j*np.ldexp(data[:,:,1].astype(float),power)
    v=a[:,:,ix[:,None,:,None],it[None,:,None,:]]
    return bx,bt,np.ascontiguousarray(v.transpose(0,2,3,1,4,5)).reshape(2,len(ix),len(it),3,64)

@lru_cache(None)
def table():
    y=[0.]
    for j in range(1,2*1476+1):
        with mp.context(precision=150,round=mp.RoundUp):
            x=mp.exp(mp.mpfr(-j)/200)
        with mp.context(precision=150,round=mp.RoundDown):
            y.append(up(-Q(mp.log(1-x))))
    return np.array(y)

# m holds upper bounds on squared strip masses or L1 costs.
def schur(bx,m,deg):
    assert len(m)+1==len(bx)
    l,h=trans(mp.log,Q(1600))
    assert Q(1475,200)<l<h<Q(1476,200)
    r=[]; d=[]
    for a,b in zip(bx,bx[1:]):
        if rat(a)>h: break
        assert rat(a)<l
        lo=floor(200*rat(a))
        hi=min(1476,ceil(200*rat(b)))
        r.append((lo,hi))
        with mp.context(precision=150,round=mp.RoundUp):
            z=Q(1)+2*(deg+1)**2/(rat(b)-rat(a))
            d.append(up(1+Q(mp.log(mp.mpfr(z)))))
    out=np.zeros(1476)
    n=len(d)
    assert api('schur',1,5)(n,np.ascontiguousarray(m[:n]),table(),np.array(d),np.array(r),out)==n
    return sqrt(f(out.max())/F('6.28'))

def trace(bx,data,adj):
    A=schur(bx,data[:,4],7)
    tr=None
    out=[]
    for R in (1280,1600):
        l,h=trans(mp.log,Q(R))
        i,=np.flatnonzero([rat(a)<l<h<rat(b) for a,b in zip(bx,bx[1:])])
        if R==1600:
            tr=8*sqrt(f(data[i,4])/R/(f(bx[i+1])-f(bx[i])))
        out.extend([sqrt(sqsum(data[i:,j])) for j in (4,3)])
    print('fixed Schur, trace, outer mass and strain',*map(float,[A,tr,*out]))
    if adj:
        assert A<F('.470') and tr<F('.00003157')
        assert out[0]<F('.000230') and out[3]<F('.00000580')
    else:
        assert A<F('1.729') and out[0]<F('.000018') and out[2]<F('.00000351')

def compression():
    bx,bt,d=fixed()
    x,y=tabs(bx,8)[1],tabs(bt,8,angular=True)[1]
    hx,ht,ir=widths(bx),widths(bt,True),inv(bx)
    rec=json.loads(Path(portable.RECORD).read_text())
    for k,name in enumerate(('jetCu','jetCz')):
        a,b,g,q,digest=twomesh.trial('runs/'+name,bool(k))
        assert np.array_equal(a,bx) and np.array_equal(b,bt) and rec['trials'][k]==digest
        ids=g.gm[:,:64].reshape(g.nx,g.nt,64)
        src=np.ascontiguousarray(q[ids][:,:,:,[0,1,3]].swapaxes(2,3))
        del q
        out=np.zeros((g.nx,8))
        run=api('compression',2,10)
        def process(a,b):
            return run(b-a,g.nt,x[a:b],y,hx[a:b],ht,ir[a:b],rule(8)[1],sc,d[k,a:b],src[a:b],out[a:b])
        blocks(g.nx,g.nt,process)
        for j,cap in enumerate(rec['nano'][k]):
            err=sqrt(sqsum(out[:,j]))
            print('compression',k,j,float(err),'<',cap,'nano')
            assert err<F(cap,10**9)
        lo,hi=[('1.803','1.804'),('.666','.667')][k]
        a=-sqsum(out[:,5])*(1-F('1e-12'))
        b=sqsum(out[:,6])*(1+F('1e-12'))
        print('mass squared',k,float(a),float(b))
        assert F(lo)**2<a<=b<F(hi)**2
        trace(bx,out,k)

def products():
    bx,bt,d=fixed()
    edge=300
    g=SimpleNamespace(nx=edge,nt=len(bt)-1,par='o',p=7)
    fem.Fem.number(g)
    def other(name,key):
        with np.load('runs/'+name+'.npz') as z, np.load('runs/doubleC_data.npz') as a:
            assert np.array_equal(z['bx'],bx[:edge+1]) and np.array_equal(z['bt'],bt)
            v=z['x']
            assert v.dtype==np.complex128 and v.shape==(g.N+1,) and not v[-1]
            assert hashlib.sha256(v.tobytes()).hexdigest()==a[key]
        out=np.zeros((len(bx)-1,g.nt,64),complex)
        out[:edge]=v[g.gm[:,:64]].reshape(edge,g.nt,64)
        return out
    h,r=other('h2C','ph'),other('d2C','dh')
    x,y=tabs(bx,15)[1],tabs(bt,15,angular=True)[1]
    hx,ht,ir=widths(bx),widths(bt,True),inv(bx)
    out=np.zeros(8)
    run=api('moments',2,12)
    def process(a,b):
        return run(b-a,g.nt,x[a:b],y,hx[a:b],ht,ir[a:b],rule(15)[1],sc,d[0,a:b],d[1,a:b],h[a:b],r[a:b],out)
    blocks(len(x),g.nt,process)
    m=[up(Q(sqrt(f(a)))) for a in out]
    print('pp zz hh hp hz curl(h)z pd curl(p)d',*m)
    assert f(m[1])<F('.1982')**2
    for a,b,cap in [('.00006261','.00003437','2.275e-7'),('.00003467','.00002262','1.16097e-7')]:
        radius=overlap.bound(m,F(a),F(b))
        assert radius<F(cap)
        print('verified radius using 3.922e-9 and mode caps',a,b,'<',cap)

def union(side,diff):
    adj=int(side=='Z')
    ax,at,d=fixed()
    path='runs/sharp'+side
    pat='runs/patch'+side
    with np.load(path+'_data.npz') as z:
        info=dict(z)
    scale=complex(info['scale'])
    if diff:
        bx,bt,g,q,sha=twomesh.trial(path,bool(adj))
        assert sha==str(info['sha']) and hashlib.sha256(bx.tobytes()+bt.tobytes()).hexdigest()==info['grid']
        y=q[g.gm[:,:64]][:,:,[0,1,3]].transpose(0,2,1).reshape(g.nx,g.nt,3,64)
        del q
    else:
        point,q,inc,sha,grid=patchcheck.load(path,pat,bool(adj))
        with np.load(pat+'_data.npz') as z:
            assert z['sha']==sha and z['grid']==grid and z['corrected']==patchcheck.digest(q)
        bx,bt=point.bx,point.bt
        u=q[point.gm[:,:100]].reshape(point.nx,point.nt,100)
        del q,inc,point
        g=twomesh.number(bx,bt)
        y=np.empty((g.nx,g.nt,3,64),complex)
        for i,k in enumerate(('10','01','20')):
            with np.load(path+'_'+k+'.npz') as z:
                y[:,:,i]=z['x'][g.gm[:,:64]].reshape(g.nx,g.nt,64)
    x,tg=np.union1d(ax,bx),np.union1d(at,bt)
    if not diff:
        x=x[:2+np.searchsorted(x,7.38)]
        assert rat(x[-1])>trans(mp.log,Q(1600))[1]
        assert (len(x)-1,len(tg)-1)==[(927,99),(594,102)][adj]
    n=8 if diff else 17
    ia,rx=tabs(ax,n,split=x)
    ja,rt=tabs(at,n,angular=True,split=tg)
    ib,sx=tabs(bx,n,p=7 if diff else 9,split=x)
    jb,st=tabs(bt,n,p=7 if diff else 9,angular=True,split=tg)
    nx,nt=len(rx),len(rt)
    hx,ht,ir=widths(x),widths(tg,True),inv(x)
    out=np.zeros(1 if diff else (nx,6))
    run=api('distance',2,13) if diff else api('changes',3,15)
    def process(a,b):
        cast=lambda v,i,j: np.ascontiguousarray(v[i[a:b,None],j[None,:]])
        args=[rx[a:b],rt,sx[a:b],st,hx[a:b],ht,ir[a:b],rule(n)[1],sc,np.array([scale]),cast(d[adj],ia,ja)]
        if diff:
            return run(b-a,nt,*args,cast(y,ib,jb),out)
        return run(b-a,nt,adj,*args,cast(d[1-adj],ia,ja),cast(u,ib,jb),cast(y,ib,jb),out[a:b])
    blocks(nx,nt,process)
    if diff:
        result=sqrt(f(out[0]))
        print('distance',side,float(result),'<',float(info['distance']))
        assert result<f(info['distance'])
        return
    prices=out[:,:3].T
    squares=out[:,3:].T
    a=[schur(x,v,9)*sqrt(sqsum(v)) for v in prices]
    h=[sqrt(sqsum(v)*sqrt(sqsum(z))) for v,z in zip(prices,squares,strict=True)]
    ds=meanchange.ds
    def total(m): return m[0]+modulus(scale)*(ds*m[1]+t*m[2])
    print('central and combined energy',*map(float,[a[0],total(a)]))
    print('central and combined Holder',*map(float,[h[0],total(h)]))
    limits=[('2.169e-7','1.195e-7','9.643e-7','6.038e-7'),
            ('6.297e-7','2.342e-7','9.311e-7','3.470e-7')][adj]
    assert all(r<F(cap) for r,cap in zip([a[0],h[0],total(a),total(h)],limits,strict=True))

if __name__=='__main__':
    for name in sys.argv[1:]:
        start=time.monotonic()
        if name=='compression':compression()
        elif name=='products': products()
        else:
            action,side=name.split('-')
            assert action in ('distance','changes') and side in ('U','Z')
            union(side,action=='distance')
        print('PASS',name,'seconds',round(time.monotonic()-start,2),
              'peak KiB',resource.getrusage(0).ru_maxrss,flush=True)
