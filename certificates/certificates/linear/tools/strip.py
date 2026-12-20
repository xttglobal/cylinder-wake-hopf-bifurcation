"""Uniform strip bounds on 1590 <= r <= 1600. Give a resid.Stored file
for direct derivatives, or 'tube' to enclose the entire tube (values only).
python3 tools/strip.py FILE|tube|extended [control] [csv=PATH]
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys
import numpy as np
import gmpy2
import ball as bl
from ball import B,LD
import flowb,tube,patches

def hull(lo,hi):
    lo,hi=np.asarray(lo,LD),np.asarray(hi,LD)
    assert (hi>=lo).all()
    m=(lo+hi)*LD(.5)
    return B(m,np.maximum(hi-m,m-lo).astype(float)*(1+1e-12)+1e-300)
def enclose(F,whole):
    assert F.lam==23.465 and len(F.u)<=10
    a,b=7.3714,7.3778
    assert bl.expb(B(LD(a))).hi() < 1590 and bl.expb(B(LD(b))).lo() > 1600
    # Keep all angular and radial knots. Dyadic subdivisions in t also
    # make the signed bounds useful for arbitrary constant subtractions.
    extra=np.r_[np.arange(0,.25,1/2048),np.arange(.25,F.nth,1/64)]
    x,t=patches.grid([F],b,[a,(a+b)*.5],extra)
    x=x[x>=a];assert x[0]==a and x[-1]==b and t[0]==0 and t[-1]==F.nth
    Y=B(t)*bl.PI/LD(F.nth);y0,y1=Y.lo()[:-1],Y.hi()[1:]
    Y=hull(y0,y1)
    S,C=bl.fun(gmpy2.sin,Y,1.),bl.fun(gmpy2.cos,Y,1.)
    fields=[patches.Nets(F,x,t,k) for k in range(len(F.u))]
    T=tube.Tube(whole=='extended') if whole else None
    low=[];up=[];gr=[]
    for e,(l,r) in enumerate(zip(x[:-1],x[1:])):
        X=hull(l,r);E=bl.expb(-X)
        H=[f.jet(e,2) for f in fields]
        def deriv(key):
            A=H[0][key]
            R=sum(patches.power(.02500000000001,k)*h[key].a().max((0,2)) for k,h in enumerate(H) if k)
            return hull(A.lo().min((0,2)),A.hi().max((0,2)))+B(np.zeros(len(t)-1),R*(1+1e-12))
        f0=-(LD(1)+LD(2)*X)*E;f1=(LD(2)*X-LD(1))*E
        px=deriv((1,0))+f1*S;pt=deriv((0,1))+f0*C
        pxx=deriv((2,0))+(LD(3)-LD(2)*X)*E*S
        pxt=deriv((1,1))+f1*C;ptt=deriv((0,2))-f0*S
        w=bl.stack([(C*pt+S*px)*E,(S*pt-C*px)*E],1)
        if whole:
            d=T.bound(l,r,y0,y1)*E.hi()/F.lam*(1+1e-12)
            w=w+B(np.zeros(w.shape),d[:,None])
        low.append(w.lo());up.append(w.hi())
        q=bl.stack([pxt-pt,ptt+px,px-pxx,pt-pxt],1)*(E*E)
        gr.append(np.sqrt((q.a()**2).sum(1)+1e-280)*(1+1e-12))
    lo,hi=np.min(low,0),np.max(up,0)
    G=None if whole else np.max(gr,0)
    return t,lo,hi,G
def run(name,control=False,out=None):
    whole=name if name in ('tube','extended') else False;F=flowb.Flow() if whole else flowb.Flow(name)
    t,lo,hi,g=enclose(F,whole)
    print('hash',F.hash,'orders',len(F.u),'nth',F.nth,'angular cells',len(t)-1,
          'tube',tube.Tube(whole=='extended').pin if whole else 'direct')
    print('w1, w2 ranges',lo.min(0),hi.max(0))
    norm=lambda d: np.sqrt(np.maximum((lo+[d,0])**2,(hi+[d,0])**2).sum(1)+1e-280)*(1+1e-12)
    u,v=norm(0.),norm(1.)
    print('sup |w| <=',u.max(),'sup |e1+w| <=',v.max(),'sup |grad w|_F <=',None if whole else g.max())
    if out:
        cols=[t[:-1],t[1:],lo[:,0],hi[:,0],lo[:,1],hi[:,1]]
        if not whole:cols.append(g)
        np.savetxt(out,np.stack(cols,1),fmt='%.17g',delimiter=',',header='t0,t1,w1_lo,w1_hi,w2_lo,w2_hi'+('' if whole else ',grad_F_hi'))
    if v.max()> (1. if control else 1.00014) or u.max()>.0495 or (not whole and g.max()>.0026):
        raise SystemExit('REJECTED')
    print('PASS')
if __name__=='__main__':
    run(sys.argv[1],'control' in sys.argv[2:],next((s[4:] for s in sys.argv[2:] if s.startswith('csv=')),None))
