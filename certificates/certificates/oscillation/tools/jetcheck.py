"""Stress, pairing and perturbation tests for the two-variable trial modes."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys,math,time,resource,hashlib
import numpy as np
import fem,flow,meshcert,cert2,major,shared
import closing
from closing import H,T,NU,SLOPE

idx=lambda k:[(i-j,j) for i in range(k+1) for j in range(i+1)]
orders=idx(2)
stresses=idx(3)+[(4,0),(3,1),(2,2)]
up=1+1e-8
eps=3e-13

def read(base,primal,dual):
    z=np.load(primal+'_00.npz')
    F=fem.Fem(flow.Base(base,R=160000),z['bx'],z['bt'],'e',float(z['kap']),p=7,chunk=64)
    assert F.kap==fem.rates(8.5561,F.lam,.35,.5)[1]
    assert F.nx<=1000 and F.nt<=100 and F.hx.min()>1e-6 and F.ht.min()>1e-6
    def one(path,adj):
        a=np.empty((F.N+1,len(orders)),complex)
        for i,(j,k) in enumerate(orders):
            file=path+'_%d%d.npz'%(j,k)
            with np.load(file) as z:
                assert int(z['p'])==F.p and z['adj']==adj and z['kap']==F.kap
                assert np.array_equal(z['bx'],F.bx) and np.array_equal(z['bt'],F.bt)
                a[:,i]=z['x']
        assert np.max(abs(a))<1e10 and not np.any(a[-1])
        sha=hashlib.sha256(a.tobytes()).hexdigest()
        print('trial',path,sha,flush=True)
        hashes.append(sha)
        return a
    hashes=[]
    X,Y=one(primal,False),one(dual,True)
    F.trial_sha=hashes
    return F,X,Y

class Eval:
    def __init__(self,F,A,R):
        self.F,self.A,self.R=F,A,R
        assert A.shape==(12,F.nx,F.nt,11,11) and R.shape==A.shape[:3]
        assert np.max(abs(A))<1e9 and np.max(R)<1e7 and np.min(R)>=0
        self.n=n=18
        z,w,rq=cert2.quad(n)
        self.qerr=rq
        assert rq<=1e-8
        self.w=np.sqrt(w[:,None]*w)
        self.P=major.legt(z,14)
        self.L=(self.P*w[:,None]*(2*np.arange(15)+1)).T
        p,q=cert2.shapes(7)
        self.b=major.shape(p,z,3)
        self.c=major.shape(q,z,2)
        self.k=F.kap**.5
        self.lam=F.lam
        print('quadrature error',rq)
    def strip(self,i):
        F=self.F
        self.i=i
        self.gm=F.gm[i*F.nt:(i+1)*F.nt]
        x,t=F.hx[i],F.ht
        self.area=np.sqrt(x*t)
        self.W=self.area[None,:,None,None]*self.w
        self.xmax=F.bx[i+1]
        self.rmin=np.exp(F.bx[i])*(1-1e-13)
        def tab(h):
            a=self.b[None]/h[:,None,None,None]**np.arange(3)[None,:,None,None]
            a[:,:,[1,3]]*=h[:,None,None,None]
            c=self.c[None]/h[:,None,None,None]**np.arange(2)[None,:,None,None]
            return a,c
        self.x=tab(np.array([x]))
        self.t=tab(t)
        P=self.P[:,:11]
        self.f=P@self.A[:,i]@P.T
        self.s=abs(self.A[:,i]).sum((-1,-2))
        self.tau=self.R[:,i]+eps*self.s+1e-160
        return self

    def cols(self,X,adj):
        # Axes are coefficient, angular element, radial node, angular node.
        nu,slope=(np.conj(NU),np.conj(SLOPE)) if adj else (NU,SLOPE)
        z=X[self.gm].transpose(2,0,1)
        def get(c,k):
            n=8-k
            w=c.reshape(*c.shape[:2],n,n)
            x,t=self.x[k],self.t[k]
            def derivative(i,j):
                b=x[:,i].swapaxes(-1,-2)
                a=t[:,j]
                v=b@w@a
                # Shape and evaluation errors in local weighted L2.
                err=eps*abs(b)@abs(w)@abs(a)
                def norm(u):return np.sqrt(np.sum(abs(self.W*u)**2,axis=(-1,-2)))
                return v,norm(v),norm(err)
            return derivative
        d,h,g=get(z[:,:,:64],0),get(z[:,:,64:113],1),get(z[:,:,113:],1)
        dx,dt,xx,xt,tt=d(1,0),d(0,1),d(2,0),d(1,1),d(0,2)
        lap=(xx[0]+tt[0],xx[1]+tt[1],xx[2]+tt[2])
        # Each term is (scalar, field index or None, derivative triple).
        def expression(*terms):
            a,b=0,0
            for w,k,(v,n,e) in terms:
                if k is None:
                    a=a+w*v
                    b=b+abs(w)*(e+eps*n)
                else:
                    a=a+w*self.f[k]*v
                    b=b+abs(w)*(self.tau[k]*(n+e)+self.s[k]*e)
            return a*self.W,np.linalg.norm(b,axis=1)
        V=[expression((1,0,lap)),expression((self.k,None,dx)),expression((self.k,None,dt))]
        B=[None,expression((1/self.k,None,dx)),expression((1/self.k,None,dt))]
        A=[[(1,0,lap),(1,1,h(0,0))],[(1/self.k,None,h(1,0)),(-1/self.k,None,g(0,1)),(nu/self.k,None,dx)],
           [(1/self.k,None,h(0,1)),(1/self.k,None,g(1,0)),(nu/self.k,None,dt)]]
        eta=-H/self.lam
        D=[[(eta,0,lap)],[(H*slope/self.k,None,dx)],[(H*slope/self.k,None,dt)]]
        c=self.lam/self.k
        for l,P in [(0,A),(5,D)]:
            if adj:
                P[0]+=[(self.lam,l+6,dx),(-self.lam,l+5,dt)]
                P[1]+=[(-c,l+4,dt)]
                P[2]+=[(c,l+4,dx)]
            else:
                P[1]+=[(c,l+3,lap),(c,l+4,dt)]
                P[2]+=[(-c,l+2,lap),(-c,l+4,dx)]
        # The pressure multipliers are part of the trial. The mass and
        # diffusion terms belong to the normalized pencil.
        R=np.zeros((len(stresses),3,self.F.nt,self.n,self.n),complex)
        E=np.zeros((len(stresses),3))
        for k in range(3):
            def add(j,l,y,scale=1):
                v,e=y
                ii=[stresses.index((a+j,b+l)) for a,b in orders]
                R[ii,k]+=scale*v
                E[ii,k]+=abs(scale)*e
            add(0,0,expression(*A[k]))
            add(1,0,expression(*D[k]))
            if k: add(0,1,B[k],T)
            else: add(2,0,V[0],eta**2)
        v=np.stack([p[0] for p in V],1)
        dv=np.linalg.norm(np.stack([p[1] for p in V]),axis=0)
        if adj:
            pair=[(2*(xt[0]-dt[0]),2*(xt[2]+dt[2]+eps*(xt[1]+dt[1]))),
                  (tt[0]-xx[0]+2*dx[0],tt[2]+xx[2]+2*dx[2]+eps*(tt[1]+xx[1]+2*dx[1]))]
        else:pair=[(d[0],d[2]) for d in (dx,dt)]
        sp,l2=self.weights(pair,adj)
        return (R.reshape(len(R),-1),np.linalg.norm(E,axis=1),
                v.reshape(len(v),-1),dv,sp,l2)
    def weights(self,pair,adj):
        # sup and L2 for each jet in each angular cell, in log coordinates.
        s=sum(abs(a)**2 for a,_ in pair)
        e=sum(u for _,u in pair)
        coef=self.L@s@self.L.T
        sup=np.sqrt(abs(coef).sum((-1,-2))+(self.qerr+1e-11)*500*s.max((-1,-2)))
        v=np.sqrt((s*self.W**2).sum((-1,-2)))
        f=(1/self.rmin if adj else 1.)*1.0000001
        return f*(sup+520*e/self.area),f*(v+e)

def collect(E,X,Y,ils=None):
    # All fields use the half domain. Physical trial functions are divided
    # by sqrt(2) on extension to the full domain.
    F=E.F
    r,v=len(stresses),len(orders)
    rr=np.zeros((2,r))
    dr=np.zeros_like(rr)
    vv=np.zeros((2,v))
    dv=np.zeros_like(vv)
    P=np.zeros((r,v),complex)
    B=np.zeros_like(P)
    mass=np.zeros((v,v),complex)
    weights=np.zeros(9)
    t0=time.time()
    for i in range(F.nx) if ils is None else ils:
        E.strip(i)
        a,b=E.cols(X,False),E.cols(Y,True)
        for j,(R,er,V,ev,_,_) in enumerate((a,b)):
            rr[j]+=np.sum(abs(R)**2,axis=1)
            dr[j]+=er**2
            vv[j]+=np.sum(abs(V)**2,axis=1)
            dv[j]+=ev**2
        P+=a[0]@b[2].conj().T
        ux,zx=[c[2].reshape(v,3,-1)[:,1:].reshape(v,-1) for c in (a,b)]
        mass+=ux@zx.conj().T/F.kap
        # Same pairing from the adjoint representation, used as a check.
        B+=b[0].conj()@a[2].T
        u,z=a[4].sum(0),b[4].sum(0)
        m,n=a[5].sum(0),b[5].sum(0)
        weights[3]+=m@n
        weights[4]+=m@m
        # For the dual use the two velocity rows in the V feature.
        V=b[2].reshape(v,3,-1)
        nw=(np.linalg.norm(V[:,1:].reshape(v,-1),axis=1)+b[3]).sum()/E.k
        weights[5]+=nw*nw
        if E.rmin<1600*up:
            c=F.hx[i]*E.xmax*.5
            weights[:2]+=c*np.array([u.max(),z.max()])**2
            weights[2]+=np.sqrt(c)*np.linalg.norm(np.minimum(u*n,z*m))
        if np.exp(E.xmax)*up>1600:
            weights[6:]+=np.array([m@m,n@n,m@n])
        if i%40==0: print('modes i%d elapsed %.2fs'%(i,time.time()-t0),flush=True)
    weights[:2]=np.sqrt(weights[:2])
    weights[4:8]=np.sqrt(weights[4:8])
    return dict(rr=np.sqrt(rr),dr=np.sqrt(dr),vv=np.sqrt(vv),dv=np.sqrt(dv),P=P,B=B,
                weights=weights,mass=mass,kap=F.kap,lam=F.lam)

def polynomial(A):
    # The coefficients of the second trial are in the conjugate variables.
    out=np.zeros((7,7),A.dtype)
    for i,(k,l) in enumerate(stresses):
        for j,(m,n) in enumerate(orders):
            out[k+m,l+n]+=A[i,j]
    return out

def assess(rr,dr,vv,dv,P,B,weights,mass,kap,lam,sigma=.04,rad=.014,nonlinear=.000025,record=False,local=False):
    # Upper estimates on the bidisc. For the exact constants see Section 14.
    for a in (rr,dr,vv,dv,P,B,weights): assert np.isfinite(a).all()
    assert 0<=rad<=.014 and 0<sigma<=.1 and lam==23.465
    assert abs(NU-(.00010026+8.55646741j))==0 and SLOPE==.0971924+.0353097j
    def price(i):
        s,u=rr[i],dr[i]
        v,w=vv[1-i],dv[1-i]
        return (np.outer(s,w)+np.outer(u,v+w)+1e-8*np.outer(s,v))*up+1e-140
    Err=polynomial(price(0))
    m=polynomial(P)
    assert np.all(abs(m-polynomial(B))<=Err+polynomial(price(1)))
    res=(rr+dr)*up
    norm=(vv+dv)*up
    low=(vv[:,0]-dv[:,0])/up-norm[:,[1,3]].sum(1)
    w=weights*up
    assert np.min(low)>.9 and np.all(norm[:,[2,4,5]].sum(1)<low*.99)
    ec=lam*(2e-7+rad*2e-5)
    ey=lam*(2e-6+rad*1e-4)+nonlinear
    # Omitted terms of lambda_c/lambda after degree two.
    kerr=5.1e-9
    v=norm.sum(1)
    du=ec*w[0]+ey*w[4]
    dz=(ec*w[1]+ey*v[1])/np.sqrt(kap)
    flow=ec*w[2]+ey*w[3]
    if local:
        # The analytic comparison holds g fixed on each parameter disc.
        # The gradient bound is on the entire inner field in this version.
        ec,eo=lam*1e-7,lam*2e-6
        du=ec*w[0]+eo*w[6]+nonlinear*w[4]
        dz=(ec*w[1]+eo*w[7]+nonlinear*v[1])/np.sqrt(kap)
        flow=ec*w[2]+eo*w[8]+nonlinear*w[3]
    perturb=(np.array([du,dz])+kerr*v)*up
    scalar=(flow+kerr*np.prod(v))*up
    # Bound L(h,t) applied to the two reference vectors at t=0.
    refs=res[:,[i for i,(a,b) in enumerate(stresses) if b==0]].sum(1)+perturb
    refs+=T*w[4:6]/np.sqrt(kap)
    refs=refs/low*up
    left=sigma**2-refs@refs
    print('V norms',vv,'\nshape errors',dv,'\nreference lower',low)
    print('residual norms',rr,'\nerrors',dr,'\nweights',w)
    print('scalar centre',m[0,0],'linear h',m[1,0],'linear t',m[0,1])
    print('scalar degrees',np.array([sum(abs(m[k-j,j]) for j in range(k+1)) for k in range(7)]))
    print('sigma',sigma,'ref residuals',refs,'gap squared',left)
    assert left>1e-5
    gap=np.sqrt(left-1e-12)/up
    total=(res.sum(1)+perturb)*up
    main=abs(m[0,1])/up
    # Wrong normalized centre shifted by .01. Even the constant
    # coefficient then exceeds the comparison linear coefficient.
    b0=mass[0,0]
    bt=mass[2,0]+mass[0,2]
    mbe=(np.outer(vv[0],dv[1])+np.outer(dv[0],vv[1]+dv[1])+1e-8*np.outer(vv[0],vv[1]))*up/kap
    lo=abs(m[0,0]+.01*b0)/up-Err[0,0]-.01*mbe[0,0]
    hi=abs(m[0,1]+.01*bt)*up+Err[0,1]+.01*(mbe[2,0]+mbe[0,2])
    print('wrong centre control',lo,hi)
    assert lo>hi+1e-8
    m[0,1]=0
    other=(abs(m).sum()+Err.sum())*up
    err=(other+scalar+np.prod(total)/gap)*up
    print('trial perturbation',perturb,'full residuals',total,'gap',gap)
    print('linear %.9g other %.9g incl rounding %.9g flow %.9g product %.9g ratio %.8g'%
          (main,other,Err.sum(),scalar,np.prod(total)/gap,err/main))
    print('sigma required',np.sqrt(refs@refs+(np.prod(total)/(main-other-scalar))**2))
    if record:
        assert sigma==closing.SIGMA and lam==closing.LC
        assert main>1.67e-5*up and other*up<3.7e-7 and np.min(low)>.98*up
        assert norm[0,[2,4,5]].sum()*up<.0036
        assert np.all(refs*up<[.0128,.0054]) and gap>.060*up
        if local:
            assert np.all(w[:3]*up<[12.7,1.27,.034]) and np.sqrt(kap)>.186*up
            assert np.all(w[6:]*up<[3.2e-6,9e-6,1.1e-12])
            if rad==.014:
                assert nonlinear==.000025 and np.all(total*up<[.000149,.000270]) and scalar*up<7.9e-7
            else:
                assert rad==0 and nonlinear==.000010
                assert np.all(total*up<[.000121,.000189]) and scalar*up<3.7e-7
        elif rad==.014:
            assert nonlinear==.000025 and np.all(total*up<[.000410,.000760]) and scalar*up<3.31e-6
        else:
            assert rad==0 and nonlinear==.000010
            assert np.all(total*up<[.000236,.000457]) and scalar*up<1.76e-6
    return err/main

def full(data):
    for rad,nonlinear in ((.014,.000025),(0,.000010)):
        ratio=assess(**data,sigma=closing.SIGMA,rad=rad,nonlinear=nonlinear,record=True)
        print('radius',rad,'ratio',ratio)
        assert ratio<1
    closing.check()
    for rad,nonlinear in ((.014,.000025),(0,.000010)):
        ratio=assess(**data,sigma=closing.SIGMA,rad=rad,nonlinear=nonlinear,record=True,local=True)
        print('frozen correction radius',rad,'ratio',ratio)
        assert ratio<1
    closing.local()

def run(base,primal,dual,save=None,ils=None,**kw):
    S=shared.check(base)
    F,X,Y=read(base,primal,dual)
    t0=time.time()
    A,R=meshcert.surrogates(S,F.bx,F.bt,els=ils,mode=True)
    print('surrogates',time.time()-t0,flush=True)
    E=Eval(F,A,R)
    data=collect(E,X,Y,ils)
    print('elapsed %.1fs peak %.4f GiB'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
    if ils is not None:
        print('SAMPLE',data['weights'])
        return
    with np.load(base) as f: sha=str(f['flow_sha256'])
    if save: np.savez(save,flow_sha256=sha,trials=F.trial_sha,**data)
    if kw:
        assert assess(**data,**kw)<1
    else:
        full(data)
        if save:
            with open(save,'rb') as f: digest=hashlib.sha256(f.read()).hexdigest()
            print('JET',sha,*F.trial_sha,digest,flush=True)

if __name__=='__main__':run(**eval('dict(%s)'%sys.argv[1]))
