"""One exact coefficient file for the spline, overlap and wake.
    python3 tools/shared.py pack SERIES OUT [--start 167] [--spline-only]
    python3 tools/shared.py check OUT
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse, hashlib, io, os
import numpy as np
import ser, resid, wakestore

def normalize(v):
    a=np.array(v,order='C',copy=True)
    if a.dtype==np.longdouble:
        assert a.dtype.str=='<f16' and np.finfo(a.dtype).nmant==63
        a.reshape(-1).view('u1').reshape(-1,16)[:,10:]=0
    else: assert a.dtype.kind in 'fiU'
    return a

def digest(d):
# Fixed versioned byte prefix of the shared coefficient hash.
    h=hashlib.sha256(b'karmanhopf base 1')
    for k in sorted(d):
        if k=='flow_sha256': continue
        a=normalize(d[k])
        h.update(repr((k,a.dtype.str,a.shape)).encode())
        h.update(a.tobytes())
    return h.hexdigest()

def check(f,allow_provisional=False):
    with np.load(f,allow_pickle=False) as z:
        d={k:z[k] for k in z}
    h=digest(d)
    assert h==str(d['flow_sha256']), 'file content hash'
    p=eval(str(d['par']),{'np':np})
    S=resid.Stored(f)
    assert S.lc==ser.LAMC and S.glob==5 and S.p==12
    assert np.isfinite(S.C).all() and np.all(np.diff(S.bx)>0)
    assert len(S.C)>1 and np.array_equal(S.C[:,-5:],d['globals'])
    assert ser.digest(S.C,S.lc,p)==str(d['source'])
    assert p['cut']==len(S.bx)-1
    assert np.array_equal(S.lev,d['lev']) and len(S.lev)==S.nx
    if 'data' in d:
        g,lc,_,src=wakestore.read(f)
        assert lc==S.lc and src==str(d['source'])
        assert np.array_equal(g,S.C[:,-5:])
        start=int(d['blend'])
        assert 0<start<p['cut'] and S.bx[start]>np.log(160001) and S.bx[-1]<np.log(499999)
    else: assert allow_provisional
    print('source',d['source'],'orders',len(S.C),'mesh',S.nx,'end',p['cut'])
    print('shared',h,'blend',d.get('blend','provisional spline only'))
    with open(f,'rb') as r: print('file',hashlib.sha256(r.read()).hexdigest())
    return S

def pack(src,out,start=167,spline_only=False,n=94,m=7):
    mem=io.BytesIO()
    resid.store(src,mem)
    mem.seek(0)
    with np.load(mem,allow_pickle=False) as vals: d=dict(vals)
    C,lc,sha=wakestore.source(src)
    d.update(par=np.load(src)['par'],globals=C,source=sha)
    if not spline_only:
        data=wakestore.generate(C,lc,n,m)
        d.update(data=data,lc=lc,blend=start,sha256=wakestore.digest(data,sha,C,lc))
    d.update(flow_sha256=digest(d))
    tmp=out+'.part.npz'
    np.savez(tmp,**{k:normalize(v) for k,v in d.items()})
    check(tmp,allow_provisional=spline_only)
    os.replace(tmp,out)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    s=p.add_subparsers(dest='cmd',required=True)
    a=s.add_parser('pack')
    a.add_argument('src')
    a.add_argument('out')
    a.add_argument('--start',type=int,default=167)
    a.add_argument('--spline-only',action='store_true')
    b=s.add_parser('check')
    b.add_argument('out')
    b.add_argument('--spline-only',action='store_true')
    k=p.parse_args()
    if k.cmd=='pack': pack(k.src,k.out,k.start,k.spline_only)
    else: check(k.out,k.spline_only)
