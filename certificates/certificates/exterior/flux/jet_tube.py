"""Enclose the first and second spline derivatives on the pinned mesh.
The generating series is a proposal. Verification redoes the extraction
using the candidate's own mesh and checks the fixed table.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys,time,resource
import numpy as np
from base import Flow
from nets import grid,Nets,jet
from ball import LD
tmax=LD(.02500000000001)
keys=((1,0),(0,1),(2,0),(1,1),(0,2))
def price(D):
    return np.stack([D[k].a().max((0,2)) for k in keys],axis=-1)
def tube(file,out,mode='check',cap=None):
    start=time.time()
    F=Flow();G=Flow(file)
    assert F.nth==G.nth==11 and G.lam==F.lam==23.465 and G.p==F.p==12
    assert 1<=len(G.u)<=10
    design=mode=='design';L=8.8125
    if design:
        xx,tt=grid([F],L)
        x,t=grid([F,G],L)
        need=np.zeros((len(xx)-1,len(tt)-1,5))
    else:
        a=np.load(out,allow_pickle=False);xx,tt,limit=a['x'],a['t'],a['limit']
        assert xx[0]==tt[0]==0 and xx[-1]==L and tt[-1]==11
        assert (np.diff(xx)>0).all() and (np.diff(tt)>0).all()
        assert limit.shape==(len(xx)-1,len(tt)-1,5) and (limit>0).all() and np.isfinite(limit).all()
        x,t=grid([F,G],L,xx,tt)
        need=np.zeros_like(limit)
    ix,it=np.searchsorted(xx,x[:-1],side='right')-1,np.searchsorted(tt,t[:-1],side='right')-1
    assert np.all(x[1:]<=xx[ix+1]) and np.all(t[1:]<=tt[it+1])
    ref=Nets(F,x,t);cand=[Nets(G,x,t,k) for k in range(len(G.u))]
    print('reference',F.hash,'candidate',G.hash,flush=True)
    print('shape',need.shape,'grid',len(x)-1,len(t)-1,'orders',len(cand),'mode',mode,flush=True)
    for e,(a,b) in enumerate(zip(x[:-1],x[1:])):
        if cap is not None and e>=cap:break
        diff=cand[0].pieces(e)-ref.pieces(e)
        v=price(jet(diff,a,b,t,G.nth,2))
        tpow=LD(1)
        for k in range(1,len(cand)):
            tpow*=tmax
            v+=float(tpow)*price(cand[k].jet(e,2))
        np.maximum.at(need[ix[e]],it,v*1.00000001+1e-40)
        if (e+1)%40==0:print(e+1,'elapsed',round(time.time()-start,2),flush=True)
    print('seconds',time.time()-start,'peak KiB',resource.getrusage(0).ru_maxrss,'max',need.max((0,1)))
    if cap is not None:print('PARTIAL');return
    if design:
        limit=np.ceil(need*1.1*2**20+1)/2**20
        np.savez_compressed(out,x=xx,t=tt,limit=limit)
    ratio=(need/limit).max()
    print('sup ratio',ratio,'slot',np.unravel_index(np.argmax(need/limit),need.shape))
    assert (need<=limit).all()
    print('END OK')
    assert (need*2>limit).any()
    print('CONTROL half table NOT-OK')
if __name__=='__main__':
    tube(*sys.argv[1:4],cap=int(sys.argv[4]) if len(sys.argv)>4 else None)
