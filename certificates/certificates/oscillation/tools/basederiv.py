"""Bound the steady residual derivative with respect to lambda.

The four denominators are those of the real evaluation point in I.
The doubled disc is for the numerator alone. See Section 9.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse, json, math, resource, time
import numpy as np
import gmpy2 as gp
from basecert import Cell, Poly, LD, H, shared, Profiles, wakeres, wakejoin, R, guard
from polyres import l1, UL


def scaled_derivative(f):
    # H d/dlambda of the represented polynomial, rescaled from 2H to H.
    # Error function analytic on |h|<=2H, so the same radius serves.
    n=f.m.shape[1]
    assert 2<=n<=12
    k=np.arange(1,n)
    m=f.m[:,1:] * np.ldexp(k.astype(LD),-k)[None,:,None,None]
    return Poly(m,(f.r+2*UL*l1(m))*(1+1e-12))


def transport(c):
    # Angular means for the inner transport term of Section 5.
    def sup(f):
        a=scaled_derivative(f)
        return 40*(l1(a.m)+a.r)
    v2=sup(c.px)**2+sup(c.pt)**2
    weights=np.array([2*float(t)/math.pi for t in c.ht])
    assert v2.shape==weights.shape and abs(weights.sum()-1)<1e-10
    x=float(c.x+c.hx)
    t4=math.sqrt(x*x+.83)
    t8=(x**(4/3)+3.18)**.75
    volume=2*float(c.hx)*min(t4*math.sqrt(weights@(v2*v2)),
                              t8*(weights@v2**(4/3))**.75)
    boundary=min(t4*math.sqrt(weights@v2),t8*(weights@v2**(2/3))**.75)
    return volume*guard,boundary*guard


def run(file,els,control):
    t=time.time()
    S=shared.check(file)
    with np.load(file) as f:
        start=int(f['blend'])
        sha=str(f['flow_sha256'])
    end=len(S.bx)-1
    assert (start,end)==(167,174) and S.bx[start]>12.096 and S.bx[-1]<13
    assert S.bx[start]>float(gp.log(R))+1e-12
    assert LD(S.lc)-H<LD('23.44') and LD(S.lc)+H>LD('23.49')
    assert len(S.C)==6 and S.lc==23.465 and LD('.025')<H<LD('.025001')
    assert np.diff(S.bx).max()<.106 and all(np.diff(t).max()*np.pi/S.nth<.32 for t in S.ms)
    if control:
        # Tilt, keeping the entire central slice fixed.
        assert not els
        S.C[1]+=S.C[0]*LD('.0001')
        S.u=[S.unfold(v) for v in S.C]
        c=Cell(S,0,hpar=2*H)
        a,b,d=c.near([scaled_derivative(f) for f in c.residual()])
        print('tilt e0 rho %.7g rho_w %.7g'%(40*np.hypot(a,b),40*d))
        assert 40*np.hypot(a,b)>3e-7 and 40*d>1e-5
        print('DERIV-CONTROL',sha,flush=True)
        return
    full=not els
    if full: els=range(end)
    p=Profiles(file,8,scale=2)
    m0=wakeres.check(p,R,7)+1e-10
    me=wakeres.check(p,5000000,7,False)+1e-10
    p=Profiles(file,8,6,9,scale=2) if max(els)>=start else None
    near=[]
    volume=[]
    boundary=[]
    far=[(m0,end)]
    for e in els:
        assert 0<=e<end
        c=Cell(S,e,hpar=2*H)
        q=[scaled_derivative(f) for f in c.residual()]
        lo,hi=[float(gp.exp(x)) for x in (c.x-c.hx,c.x+c.hx)]
        info='e%d r %.8g'%(e,lo)
        if lo<=6400*guard:
            a,b=transport(c)
            volume.append(a)
            if hi>=6400/guard: boundary.append(b)
        if lo<=1600*guard:
            v=c.near(q)
            near.append(v)
            info+=' mean %.6g g %.6g w %.6g'%tuple(40*v)
        if hi>=1600/guard:
            cells=c.far(q,per_cell=True)
            a=cells.max()
            info+=' spline %.7g'%(40*a)
            if e>=start:
                s,g,i=wakejoin.mismatch(c,file,p)
                dm,de=wakejoin.blend(c,s,g,i,S.bx[start],S.bx[end],per_cell=True)
                print("JOIN",e,float(40*de*guard),sha,flush=True)
                assert 40*de*guard<.000239<.1
                other=np.where(wakejoin.v_lower(c)>=9,1e-10,m0)
                a=(np.maximum(cells,other)+dm).max()*guard
                info+=' blended %.7g'%(40*a)
            far.append((a,e))
        print(info+' elapsed %.2fs'%(time.time()-t),flush=True)
    rho=rw=0.
    if near:
        a,b,d=zip(*near)
        rho=40*np.hypot(math.fsum(a),np.linalg.norm(b))*guard
        rw=40*np.linalg.norm(d)*guard
    assert np.isfinite(far).all()
    m,e=max(far)
    m*=40*guard
    me*=40*guard
    record=dict(flow=sha,rho=float(rho),rho_w=float(rw),m=float(m),me=float(me))
    if full:
        v=math.sqrt(math.fsum(volume))
        b=max(boundary)
        record['transport']=2*23.49*(v+b)*guard
        print('transport volume, trace',v,b)
    print('max e%d peak %d KiB'%(e,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    print('DERIV' if full else 'SAMPLE',json.dumps(record,sort_keys=True,allow_nan=False))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file')
    p.add_argument('els',nargs='*',type=int)
    p.add_argument('--control',action='store_true')
    run(**vars(p.parse_args()))
