"""Check the joint N1 assertions on one exact coefficient file.
bash runs/basecert.sh FILE [ELEMENT ...] [--control]
Omitting elements is the only full check.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse, json, math, resource, time
import numpy as np
import gmpy2 as gp
from polyres import Cell, Poly, mm, LD, H
from resid import mq
from polyenv import envelope
import shared, wakestore, wakejoin, wakeenv, wakeres
from wakepoly import Profiles

R=179000
guard=1+1e-9

def exterior_change(file):
    # Coefficient majorants on |lambda-lc|<=.04. See Section 9.
    C,lc,(s,A,W,_),_=wakestore.read(file)
    assert abs(C[:,0])@1.5**np.arange(len(C))<34.999
    def norm(x): return 1.625**np.arange(len(x))@np.asarray(abs(x),float)
    T=1/math.sqrt(R)
    l=math.log(R)
    z=l+math.pi
    # The leading velocity and stream function use Cauchy on radius 1.5.
    dv,dp=.006/(1.5-.04),3/(1.5-.04)
    ep={(1,0):1.3}
    u,v=0.,0.
    for (j,k),f in A.items():
        a=norm(f)
        w=a*T**j*z**k
        u+=w
        v+=T*T*2*(j/2+k)*w
        for i in range(k+1):
            key=j,i
            ep[key]=ep.get(key,0.)+math.comb(k,i)*a*math.pi**(k-i)
    for j in range(2,9):
        for k in range((j if j<=6 else j-2)//2+1):
            if (j,k)==(2,1):
                a=norm(s)
                m,d=2*a,6*a
            else:
                i=j-2
                e=lambda k:ep.get((i,k),0.)
                c=ep.get((j,k),0.)
                h=(i*i/4*e(k)+i*(k+1)*e(k+1)+(k+1)*(k+2)*e(k+2))/2.4**2
                x=norm(W[j,k]) if (j,k) in W else np.zeros(1)
                n=np.arange(len(x),dtype=float)
                b=c+h+x.sum()+x@(4/243*n**4)
                m=x.sum()+b
                d=x@(2/9*n**2)+3*b+m
            g=T**j*l**k
            u+=g*m
            v+=g*(T*T*((j/2+k+3)*m+4.5*d)+2.4*T*d)
    return lc*np.array([dv+v/.04,dp+u/.04])*guard

def variation(c,lc,width,outer):
    def change(*fields,start=0):
        assert all(f.m.shape[1]==6 for f in fields)
        a=np.linalg.norm([abs(f.m[:,1:]).astype(float).sum((2,3)) for f in fields],axis=0)
        return (a[:,start:]@1.6**np.arange(start,5)+8*sum(f.r for f in fields))*lc/.025
    r=float(gp.exp(c.x-c.hx))
    a=change(c.px,c.pt).max()/r
    if width:
        a=max(a,outer[0])+1.875*(change(c.p).max()+outer[1])/(r*width)
    return a*guard,.04*change(c.px,c.pt,start=1).max()/r*guard

def exterior(file,control):
    p=Profiles(file,8,control=control)
    m=wakeres.check(p,R,7)+1e-10
    me=wakeres.check(p,5000000,7,False)+1e-10
    if control:
        assert m>1e-8
        p.A[1,0]=p.A[1,0]*1.1
    z=max(wakeenv.inner(p,R),wakeenv.outer(p,R))
    if control: assert z>1
    print('exterior m %.9g me %.9g envelope %.9g'%(m,me,z),flush=True)
    return m,me,z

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
    width=S.bx[end]-S.bx[start]
    f=mm([mq(v[-5])*mq(H)**k for k,v in enumerate(S.C)])
    fmax=(abs(f.m).sum()+f.r.sum())*guard
    assert fmax<33.1
    outer=exterior_change(file)
    print('F max %.11g exterior change velocity %.6g stream %.6g'%(fmax,*outer),flush=True)
    if control:
        assert not els
        S.C[0]*=LD('1.000001')
        S.u=[S.unfold(v) for v in S.C]
        c=Cell(S,0)
        a,b,d=c.near(c.residual())
        print('control e0 rho %.6g rho_w %.6g'%(np.hypot(a,b),d))
        assert np.hypot(a,b)>3e-9 and d>1e-7
        S=shared.check(file)
        c=Cell(S,140)
        z=envelope(c,Poly(np.zeros((c.nc,1,1,1),LD))).max()
        print('control e140 envelope %.6g'%z)
        assert z>1
        c=Cell(S,start)
        s,g,i=wakejoin.mismatch(c,file,Profiles(file,8,6,9),control=True,sample=[c.nc-1])
        assert wakejoin.blend(c,s,g,i,S.bx[start],S.bx[end])[0]>1e-8
        exterior(file,True)
        print('CONTROLS FAIL AS REQUIRED')
        print('BASE-CONTROL',sha)
        return
    full=not els
    if full: els=range(end)
    m0,me,z0=exterior(file,False)
    print('exterior elapsed %.2fs'%(time.time()-t),flush=True)
    p=Profiles(file,8,6,9) if max(els)>=start else None
    near=[]
    far=[(m0,end)]
    env=[(z0,end)]
    change=[(outer[0],end)]
    tail=[]
    for e in els:
        assert 0<=e<end
        te=time.time()
        c=Cell(S,e)
        q=c.residual()
        lo,hi=[float(gp.exp(x)) for x in (c.x-c.hx,c.x+c.hx)]
        j,k=variation(c,S.lc,width if e>=start else None,outer)
        change.append((j,e))
        if e<start: tail.append((k,e))
        info='e%d r %.8g change %.7g'%(e,lo,j)
        if lo<=1600*guard:
            v=c.near(q)
            near.append(v)
            info+=' mean %.6g g %.6g w %.6g'%tuple(v)
        if hi>=1600/guard:
            cells=c.far(q,per_cell=True)
            a=cells.max()
            tr=time.time()
            F=Poly(np.broadcast_to(f.m[None,:,None,None],(c.nc,len(f.m),1,1)),f.r.sum()*guard)
            z=envelope(c,F).max()
            info+=' spline %.7g env %.7g res %.2fs env %.2fs'%(a,z,tr-te,time.time()-tr)
            if e>=start:
                s,g,i=wakejoin.mismatch(c,file,p)
                dm,dz=wakejoin.blend(c,s,g,i,S.bx[start],S.bx[end],per_cell=True)
                other=np.where(wakejoin.v_lower(c)>=9,1e-10,m0)
                a=(np.maximum(cells,other)+dm).max()*guard
                z=(max(z,z0)+dz)*guard
                info+=' blended %.7g env %.7g'%(a,z)
            far.append((a,e))
            env.append((z,e))
        print(info+' step %.2fs elapsed %.2fs'%(time.time()-te,time.time()-t),flush=True)
    rho=rw=0.
    if near:
        a,b,d=zip(*near)
        rho=np.hypot(math.fsum(a),np.linalg.norm(b))*guard
        rw=np.linalg.norm(d)*guard
    peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    for l in (far,env,change): assert np.isfinite(l).all()
    m,z,j=map(max,(far,env,change))
    print('FULL' if full else 'SAMPLE', 'rho %.10e rho_w %.10e m %.10e at %d m_e %.10e'%(rho,rw,*m,me))
    print('envelope %.10g at %d change %.10g at %d peak %d KiB'%(*z,*j,peak))
    if tail:
        assert np.isfinite(tail).all()
        print('spline nonlinear remainder %.9g at %d'%max(tail))
    if full:
        assert rho<=3e-9 and rw<=1e-7 and m[0]<=1e-8 and me<=2e-6 and z[0]<=1
        print('N1 PASS')
        assert j[0]<=.32 and max(tail)[0]<.000025
        print('VELOCITY CHANGE PASS')
        record=dict(flow=sha,rho=float(rho),rho_w=float(rw),m=float(m[0]),me=float(me),
                    env=float(z[0]),F=float(fmax),change=float(j[0]),tail=float(max(tail)[0]))
        print('BASE',json.dumps(record,sort_keys=True,allow_nan=False))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file')
    p.add_argument('elements',type=int,nargs='*')
    p.add_argument('--control',action='store_true')
    a=p.parse_args()
    run(a.file,a.elements,a.control)
