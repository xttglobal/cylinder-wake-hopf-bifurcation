"""Inner velocity pairing against the two fixed spectral trials, Section 15."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import json
from fractions import Fraction as Q
import numpy as np
import gmpy2 as mp
from scipy.sparse import diags,kron
from scipy.sparse.linalg import splu
import jetcheck as j

def lap(h,wall):
    x=2/(h[1:]+h[:-1])
    y=np.r_[0.,x]+np.r_[x,0.]
    if wall: y[0]+=2/h[0]
    return diags([-x,y,-x],[-1,0,1])

def flux(h,k,m):
    # The solve only proposes normal components. Recheck their divergence.
    area=h[:,None]*k
    L=kron(lap(h,True),diags(k))+kron(diags(h),lap(k,False))
    y=(m*area).reshape(2,-1).T
    lu=splu(L.tocsc())
    co=(lu.solve(y.real)+1j*lu.solve(y.imag)).T.reshape(m.shape)
    v=np.zeros((2,len(h)+1,len(k)),complex)
    w=np.zeros((2,len(h),len(k)+1),complex)
    v[:,0,:]=-2*co[:,0,:]/h[0]
    v[:,1:-1,:]=-2*np.diff(co,axis=1)/(h[:-1]+h[1:])[:,None]
    w[:,:,1:-1]=-2*np.diff(co,axis=2)/(k[:-1]+k[1:])
    v0,v1,w0,w1=v[:,:-1],v[:,1:],w[:,:,:-1],w[:,:,1:]
    sq=(abs(v0)**2+abs(v1)**2+abs(w0)**2+abs(w1)**2)/2
    residual=abs(np.diff(v,axis=1)/h[:,None]+np.diff(w,axis=2)/k-m)
    residual+=1e-10*((abs(v0)+abs(v1))/h[:,None]+(abs(w0)+abs(w1))/k+abs(m))
    size=lambda r: np.sqrt(.5*np.sum(r*area))
    return size(sq),7.4*size(residual**2),7.4*size(abs(m)**2)

class Pair:
    weights=j.Eval.weights
    def __init__(self,F):
        z,w,self.qerr=j.cert2.quad(18)
        assert self.qerr<1e-8
        self.w=w
        self.L=(j.major.legt(z,14)*w[:,None]*(2*np.arange(15)+1)).T
        b=j.major.shape(j.cert2.shapes(7)[0],z,3)
        def tab(h):
            a=b[None]/h[:,None,None,None]**np.arange(3)[None,:,None,None]
            a[:,:,[1,3]]*=h[:,None,None,None]
            return a
        self.x,self.t=tab(F.hx),tab(F.ht)
        self.F=F
    def strip(self,i):
        F=self.F
        self.i=i
        self.gm=F.gm[i*F.nt:(i+1)*F.nt,:64]
        self.area=np.sqrt(F.hx[i]*F.ht)
        self.W=self.area[None,:,None,None]*np.sqrt(self.w[:,None]*self.w)
        self.rmin=float(mp.exp(mp.mpfr(float(F.bx[i]))))*(1-1e-13)
    def side(self,X,adj):
        W=X[self.gm].transpose(2,0,1).reshape(6,-1,8,8)
        def norm(x):return np.linalg.norm(x*self.W,axis=(-1,-2))
        def d(i,jj):
            A,B=self.x[self.i,i].T,self.t[:,jj]
            v=A@W@B
            return v,norm(v),norm(j.eps*abs(A)@abs(W)@abs(B))
        dx,dt=d(1,0),d(0,1)
        if adj:
            xx,xt,tt=d(2,0),d(1,1),d(0,2)
            pair=[(2*(xt[0]-dt[0]),2*(xt[2]+dt[2]+j.eps*(xt[1]+dt[1]))),
                  (tt[0]-xx[0]+2*dx[0],tt[2]+xx[2]+2*dx[2]+j.eps*(tt[1]+xx[1]+2*dx[1]))]
        else:
            pair=[(dt[0],dt[2]),(-dx[0],dx[2])]
        sup,l2=self.weights(pair,adj)
        return sup,l2,pair[0][0][0],pair[1][0][0],pair[0][1][0]+pair[1][1][0]

def collect(F,X,Y):
    assert mp.get_context().precision>=53 and F.bt[0]==0 and F.bt[-1]==np.pi
    assert 7.37771<mp.log(1600)<7.377759
    assert F.bx[0]==0 and F.bx[-1]>7.4
    p=Pair(F)
    # Use full strips only. The next strips are charged directly.
    n=sum(F.bx[1:]<7.3777)
    assert F.bx[n]<7.3777 and F.bx[n+1]>7.37776
    mean=np.zeros((2,n,F.nt),complex)
    mid=(F.bt[:-1]+F.bt[1:])*.5
    c,s=(np.array([float(op(mp.mpfr(float(t)))) for t in mid]) for op in (mp.cos,mp.sin))
    mon=np.array([.626**i*.068**k for i,k in j.orders])
    positive=mon.copy()
    positive[0]=0.
    rot=high=moment=osc2=0.
    for i in range(n+1):
        h,k=F.hx[i],F.ht
        p.strip(i)
        U,u,a,b,eu=p.side(X,False)
        Z,z,d,e,ez=p.side(Y,True)
        def product(P,Q):
            return np.minimum((P@U)*(Q@z),(P@u)*(Q@Z))
        main=np.minimum(U[0]*z[0],u[0]*Z[0])
        trace=np.sqrt(h*F.bx[i+1]*.5)
        high+=trace*np.linalg.norm(product(positive,mon)+np.minimum(U[0]*(positive@z),u[0]*(positive@Z)))
        if i==n:
            rot+=trace*np.linalg.norm(main)
            continue
        rot+=trace*np.linalg.norm(main*(h+k*.5+1e-10))
        osc2+=np.sum((np.maximum(h,k)*main)**2)/3.14**2
        d,e=d.conj(),e.conj()
        scale=float(mp.exp(mp.mpfr(-float(F.bx[i]))))
        def avg(t):return ((t@p.w)@p.w)*scale
        g,f=avg(d*a+e*b),avg(e*a-d*b)
        mean[:,i]=[c*g-s*f,s*g+c*f]
        err=eu*z[0]+u[0]*ez/p.rmin+1e-7*u[0]*z[0]
        moment+=trace*np.linalg.norm(4*err/p.area)
    lift,defect,control=flux(F.hx[:n],F.ht,mean)
    values=[lift,defect,np.sqrt(osc2),rot,moment,high]
    print('flux defect oscillation rotation mean higher',*values)
    return sum(values)*1.00001+1e-100,control

def validate(row,sha,trials):
    assert row['flow']==sha and row['trials']==trials
    assert Q('.012')<Q(row['upper'])<Q('.0123')<Q(row['zero_flux'])

def check(d):
    # Use after the larger cutoff and the elementary hull checks.
    import bridge,endpoint,crossing
    from localize import lc,H0,T0,main,rootkap,restrict,bracket,x,y,u,v
    from refine import gap
    G=Q('1.437e-8')
    def bound(s,t):
        return restrict(d,s,t,G,gap=gap)
    for short in (False,True):
        if short:
            l,r=crossing.left,crossing.right
            s,zeta=Q('.106'),Q('.0006')
            z=endpoint.frozen_change(13,11,crossing.center,original=True)
            eps,dr,di=map(Q,('.0092','.0879','.3907'))
        else:
            l,r=Q('23.4401'),Q('23.4899')
            s,zeta=Q('.6251'),Q('.00485')
            z=endpoint.frozen_change(original=True)
            eps,dr,di=map(Q,('.0845','.0124','.3153'))
        assert z<zeta and max(lc-l,r-lc)<H0*s
        N,Y,_=bridge.bounds(zeta)
        p=bound(s,Q('.068'))[0]
        assert p<Q('.0261') and s<Q('.626')
        t,ru,rz=bound(s,p)
        assert t<p
        a,f=ru/gap,rz/gap
        inner=Q('.0123')+Q('1.27')*a/rootkap+Q('12.7')*f+92*a*f
        outer=Q('1.1e-12')+Q('9e-6')*a/rootkap+Q('3.2e-6')*f+a*f/rootkap
        loss=bound(s,Q(1))[0]/(1-p)
        assert loss<Q('.044')
        h=Q('.014')
        fixed=(1+Q('.03901')/lc)*T0*bound(s+h/H0,Q('.110'))[0]/h
        factor=Q('23.49')*T0/(main*(1-loss))
        error=fixed+factor*(inner*N+outer*Y)
        assert error<eps and u>0 and v>0
        assert (x+u*(2*l-lc))/lc>dr+eps and (y+v*(2*l-lc))/lc>di+eps
        if not short:
            assert error+factor*Q('.0217')*N>Q('.098')
        print('D=24.25 comparison', 'J' if short else 'I double prime',
              'frozen C Y ratio error',*map(float,(z,N,Y,p,error)))
    l,r,t0=map(Q,('23.463916','23.464021','.00402'))
    assert crossing.left<l<r<crossing.right and max(lc-l,r-lc)<H0*Q('.031')
    assert bound(Q('.031'),p)[0]<t0
    _,wl,wr=bracket(l,r,t0)
    assert Q('8.556028')<wl<wr<Q('8.556081')

def run():
    base='runs/base_spline.npz'
    j.shared.check(base)
    F,X,Y=j.read(base,'runs/jetCu','runs/jetCz')
    with np.load('runs/jetC_data.npz') as data:
        assert F.trial_sha==list(data['trials'])
        sha=str(data['flow_sha256'])
    with np.load(base) as data:
        assert sha==str(data['flow_sha256'])
    bound,control=collect(F,X,Y)
    row=dict(flow=sha,trials=F.trial_sha,upper=bound,zero_flux=control)
    validate(row,sha,F.trial_sha)
    print('RESPONSE',json.dumps(row,sort_keys=True))

if __name__=='__main__':
    run()
