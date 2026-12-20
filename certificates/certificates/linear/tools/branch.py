"""Bind the near certificate to the exact shared file used by Section 9.
python3 tools/branch.py FILE FILE_SHA256 [--spline-only] [--control]
Use the file hash from the residual run, distinct from the source and
shared-content hashes. This test proves no residual or exterior assertion.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
import numpy as np
import flowb,patches,strip

def structure(f,expected,provisional=False):
    G=flowb.Flow(f)
    if G.hash!=expected:raise SystemExit('REJECTED file hash')
    with np.load(f,allow_pickle=False) as z:
        for k in ('p','nth','nm'):
            assert z[k].ndim==0 and z[k].dtype.kind in 'iu'
        assert z['lam'].dtype==np.dtype(float) and G.lam==23.465
        assert G.p==12 and G.nth==11 and np.isfinite(G.bx).all()
        assert G.bx[-1]>8.8125 and z['bx'].dtype==np.dtype(float)
        assert z['lev'].dtype.kind in 'iu' and np.array_equal(z['lev'],G.lev)
        for k,t in enumerate(G.ms):
            assert z['m%d'%k].dtype==np.dtype(float) and len(t)>G.p+1
            # Exact angular reflection in the packed representation.
            assert (G.K[k][G.p:-G.p]==t).all() and G.N[k]>=2*G.p
        counts=np.array(G.N)[G.lev]-G.p
        size=int(counts.sum()+counts[2:].sum())
        c=z['C']
        assert 2<=len(G.u)<=10 and c.shape==(len(G.u),size+5)
        assert np.array_equal(c[:,size:],z['globals'])
        for row in G.u:
            assert not row[0].any() and not row[1].any()
            for a in row[2:]:
                assert np.array_equal(a[:G.p],-a[:G.p][::-1])
                assert np.array_equal(a[-G.p:],-a[-G.p:][::-1])
        if not provisional:
            assert 'data' in z and 'blend' in z and z['blend'].dtype.kind in 'iu'
            start=int(z['blend'])
            assert 0<start<len(G.bx)-1 and G.bx[start]>8.8125
        print('file',G.hash,'source',z['source'],'shared',z['flow_sha256'],flush=True)
        print('orders',len(G.u),'spline slots',size,'blend',
              'PROVISIONAL' if provisional else start,flush=True)
    # Nonnegative clamped B-spline basis, parameter radius 13.
    assert patches.active(G,7.4)<=124
    sup=max(np.max(sum(abs(t[i])*13**k for k,t in enumerate(G.u))) for i in range(124))
    assert sup*(1+1.e-12)<1.353
    print('active rows 0-123 on radius 13',float(sup))
    return G

def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file');p.add_argument('sha256')
    p.add_argument('--control',action='store_true')
    p.add_argument('--spline-only',action='store_true')
    a=p.parse_args()
    G=structure(a.file,a.sha256,a.spline_only)
    patches.match(G,extended=True,control=a.control)
    strip.run(a.file)
    assert flowb.Flow(a.file).hash==a.sha256
    print('PASS near hypotheses on I', 'PROVISIONAL' if a.spline_only else 'shared file')
if __name__=='__main__':run()
