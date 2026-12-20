"""NUMERICAL trial modes at a fixed centre on a mesh resolving both axes."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time, resource
import numpy as np
import fem,flow

def mesh(Fl,hx=.05,hr=3.,rmax=260,wall=.025,step=.08,lo=.008,ratio=1.25):
    bx,_=fem.grid(Fl,hx=hx,hr=hr if np.isscalar(hr) else 5.,rmax=rmax,gx=.2,ht=.15,hT=.35,
                  wall=(1.55,wall,0,0,1))
    if isinstance(hr,(tuple,list)):
        r=[Fl.bx[0]]
        for a,c in zip(Fl.bx,Fl.bx[1:]):
            u=next((k for R,k in hr if np.exp(a)<R),None)
            h=min(hx,wall if np.exp(a)<1.55 else hx,u*np.exp(-c)) if u else .2
            r.extend(np.linspace(a,c,int(np.ceil((c-a)/h-1e-9))+1)[1:])
        bx=np.array(r)
    t=[0.]
    while lo*ratio**(len(t)-1)<step:
        t.append(t[-1]+lo*ratio**(len(t)-1))
    bt=np.r_[t,np.linspace(t[-1],np.pi-t[-1],int(np.ceil((np.pi-2*t[-1])/step))+1)[1:-1],np.pi-np.array(t)[::-1]]
    return bx,bt

def Vgram(F):
    # Real velocity Gram blocks. They do not depend on the adjoint flag.
    n=F.n1**2
    out=np.empty((F.nx*F.nt,n,n))
    for a,b in F.els:
        V=F.tab(a,b)[2]
        out[a:b]=V.transpose(0,2,1)@V
    return out

def apply(F,M,X):
    def fun(a,b):
        y=np.zeros((b-a,F.nl,1),complex)
        y[:,:F.n1**2]=M[a:b]@X[a:b,:F.n1**2]
        return y
    return np.concatenate(F.solve(F.load(fun,1)))
def normalize(F,M,X):
    y=X[:,:F.n1**2]
    n=np.sqrt(np.vdot(y,M@y).real)
    assert n>0
    return X/n

def inspect(F,X,mu):
    n=F.n1**2
    D=np.zeros((len(X),3))
    B=np.zeros_like(D)
    for a,b in F.els:
        G,G1,V=F.tab(a,b)
        D[a:b]=np.sum(abs(((G+mu*G1)@X[a:b]).reshape(b-a,3,-1))**2,axis=2)
        B[a:b]=np.sum(abs((V@X[a:b,:n]).reshape(b-a,3,-1))**2,axis=2)
    print('residual',np.sqrt(D.sum()),'components',np.sqrt(D.sum(0)),
          'V',np.sqrt(B.sum()),'L2',np.sqrt(B[:,1:].sum()/F.kap))
    r=np.exp(F.bx[:-1])
    x=D.sum(1).reshape(F.nx,F.nt)
    for lo,hi in zip((1,1.55,3,8,20,60,160,350,1000,3000),(1.55,3,8,20,60,160,350,1000,3000,1e12)):
        v=x*((r>=lo)&(r<hi))[:,None]
        if v.max()==0: continue
        i,j=np.unravel_index(np.argmax(v),v.shape)
        print('  r %6g res %.4g peak r %.4g t %.5g'%(lo,np.sqrt(v.sum()),r[i],F.bt[j]))
    return np.sqrt(D.sum())

def inverse(F,M,mu,ridge,steps,seed=None):
    t=time.time()
    F.factor(mu,ridge=ridge)
    print('peak GiB %.4f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20),flush=True)
    if seed:
        z=np.load(seed)
        assert np.array_equal(z['bx'],F.bx) and np.array_equal(z['bt'],F.bt)
        X=z['x']
    else:
        # Smooth, local, even stream-function values. The first solve
        # extracts the low singular modes of the stress problem.
        R=np.zeros(F.N+1)
        for i,x in enumerate(F.bx[:-1]):
            val=x*x*np.exp(-((x-.85)/.53)**2)*np.cos(2*F.bt)
            R[F.gm[i*F.nt:(i+1)*F.nt,0]]=val[:-1]
            R[F.gm[(i+1)*F.nt-1,2]]=val[-1]
        R[-1]=0
        X=R[F.gm][:,:,None]+0j
    X=normalize(F,M,X)
    for it in range(steps):
        Y=normalize(F,M,apply(F,M,X))
        d=X-Y
        n=F.n1**2
        change=np.sqrt(abs(np.vdot(d[:,:n],M@d[:,:n])))
        X=Y
        print('iteration',it,'change %.5g elapsed %.1fs'%(change,time.time()-t),flush=True)
        if it>=2 and change<1e-7: break
    inspect(F,X,mu)
    return X

def run(base,out,adj=False,p=7,q=None,mu0=.00011+8.55655j,ridge=.002,steps=5,R=20000,seed=None,**kw):
    Fl=flow.Base(base,R=R)
    bx,bt=mesh(Fl,**kw)
    kap=fem.rates(Fl.mu.imag,Fl.lam,.35,.5)[1]
    F=fem.Fem(Fl,bx,bt,'e',kap,p=p,q=q,chunk=64,adj=adj)
    mu=np.conj(mu0) if adj else mu0
    print('mesh',F.nx,F.nt,'end',np.exp(bx[-1]),'dofs',F.N,'mu',mu,'adj',adj,'ridge',ridge,flush=True)
    M=Vgram(F)
    X=inverse(F,M,mu,ridge,steps,seed)
    np.savez(out,x=X,bx=bx,bt=bt,p=p,lam=Fl.lam,kap=kap,mu=mu,adj=adj,base=base)

if __name__=='__main__': run(**eval('dict(%s)'%sys.argv[1]))
