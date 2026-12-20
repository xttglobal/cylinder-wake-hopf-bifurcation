"""Streaming upper comparison for the joint positive matrix in Section 14."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time, ctypes as ct, numpy as np
import graph, cert2
from major import Table

I,P=ct.c_int,ct.c_void_p
lib=ct.CDLL('./runs/joint.so')
lib.gram.argtypes=[I,I,P,P]
lib.condense.argtypes=[I,I,P,P,P]
lib.assemble.argtypes=[I,I,P,P,I,P,P,P]
def ptr(a):
    assert a.flags.c_contiguous
    return a.ctypes.data
def check(a,n):
    assert a.shape==(n,n) and a.dtype==np.complex128
def gram(X):
    X=np.ascontiguousarray(X,dtype=complex)
    n,k=X.shape
    a=np.zeros((n,n),complex)
    status=lib.gram(n,k,ptr(X),ptr(a))
    assert status==0,status
    return a
def merge(n,x,a,y=None,b=None):
    x=np.ascontiguousarray(x,np.int32)
    check(a,len(x))
    if y is None: y=np.empty(0,np.int32); b=np.empty((0,0),complex)
    y=np.ascontiguousarray(y,np.int32)
    check(b,len(y))
    out=np.empty((n,n),complex)
    status=lib.assemble(n,len(x),ptr(x),ptr(a),len(y),ptr(y),ptr(b),ptr(out))
    assert status==0,status
    return out
def condense(a,k):
    n=len(a)
    check(a,n)
    if not k: return a,np.zeros(2)
    out=np.zeros((n-k,n-k),complex)
    report=np.zeros(2)
    status=lib.condense(n,k,ptr(a),ptr(out),ptr(report))
    assert status==0,(n,k,status)
    return out,report
def complete(A):
    return np.tril(A)+np.tril(A,-1).conj().T

def upper(a,q):
    """Bound eigenvalue q+1 in decreasing order. Restrict to the span
    of n-q numerical eigenvectors and bound the norm on this subspace."""
    U=complete(a)
    n=len(U)
    assert 0<=q<n<=8192
    l,W=np.linalg.eigh(U)
    Q=W[:,:n-q]
    v=l[:n-q]
    norm=lambda x: np.linalg.norm(x)*(1+1e-6)+1e-100
    gam=(n+5)*1e-15
    alpha=norm(Q.conj().T@Q-np.eye(n-q))+gam*(1+norm(Q)**2)
    assert alpha<.01
    rho=norm(U@Q-Q*v)+gam*(norm(U)+max(abs(v)))*norm(Q)
    s=(np.sqrt(1+alpha)*max(abs(v))+rho)/np.sqrt(1-alpha)
    print('spectrum',l[-6:][::-1],'orthogonality',alpha,'residual',rho,flush=True)
    return s*(1+1e-10)+1e-100

class Sweep:
    def __init__(self,F,C,mu,a,mass,coef=None,static=False):
        self.F,self.C,self.mu,self.a,self.mass=F,C,mu,a,mass
        self.tab=Table(F,C,mu,a,mass,coef) if coef else None
        self.static=static
        if static: assert self.tab is not None
        self.stats=np.zeros(2)
        self.n=0
    def element(self,e):
        F,C=self.F,self.C
        if self.tab:
            X,V,diag=self.tab.element(e)
            if self.static:
                m=gram(X[len(V):])
                diag=diag[len(V):]
            else:
                M=gram(X)
                v=gram(V)
                m=merge(len(M),np.arange(len(M)),M,np.arange(len(v)),v)
            ii=np.diag_indices(len(m))
            m[ii]=np.nextafter(m[ii].real+diag,np.inf)
            return m
        A,B,V=F.tab(e,e+1)
        _,f=C.F_(e,e+1)
        X=np.column_stack((A[0]+self.mu*B[0],-f[0,:,:len(C.el[e])]))
        M=gram(X.conj().T)
        V=V[0]
        V[:F.q**2]*=self.a
        V[F.q**2:]*=np.hypot(self.a,self.mass/np.sqrt(F.kap))
        v=gram(V.T)
        return merge(len(M),np.arange(len(M)),M,np.arange(len(v)),v)
    def reduce(self,A,k):
        a,info=condense(A,k)
        self.stats=np.maximum(self.stats,info)
        return a
    def leaf(self,e,n,k,z,ids,g):
        self.n+=1
        if self.n%1000==0:
            print('elements',self.n,'max pass/price',self.stats,'elapsed %.2f'%(time.time()-self.t0),flush=True)
        a=self.element(e)
        idx=np.full(len(z),-1,np.int32)
        idx[z]=ids
        return self.reduce(merge(n,idx,a),k)
    def combine(self,n,k,x,y,a,b,g):
        return self.reduce(merge(n,x,a,y,b),k)
    def run(self):
        self.t0=time.time()
        F=self.F
        if self.static:
            from copy import copy
            F=copy(F)
            u,g=np.unique(F.gm[:,F.n1**2:],return_inverse=True)
            assert u[0]==-1
            F.gm=g.reshape(len(F.gm),-1)-1
            F.N=len(u)-1
        a=graph.Tree(F,self.C).run(self.leaf,self.combine)
        print('max pass/price',self.stats,flush=True)
        return a

def run(args,a=.025,mass=0.,q=1,save=None,coef=None,target=None,control=False):
    F,C,om,_=cert2.build(args)
    mu=om*1j
    print('coefficient file',coef or 'NUMERICAL input','mesh',F.nx,F.nt,'bad',len(C.bad),'rows',len(C.rows),'a',a,'mass',mass,flush=True)
    sweep=Sweep(F,C,mu,a,mass,coef)
    u=sweep.run()
    if save: np.savez(save,U=u,mesh=args,coef=coef or '',a=a,mass=mass)
    bound=upper(u,q)*(Table.inflate if coef else 1.)
    print('eigenvalue',q+1,'upper',bound,flush=True)
    if target is not None:
        assert coef and not C.bad
        assert (bound<target)!=control
def test(n,k,reps=1):
    rng=np.random.default_rng(8847)
    m=n+90
    X=rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
    X[1]=X[0]+1e-3*X[1]
    X*=2.**np.linspace(-15,15,n)[:,None]
    t=time.time()
    for _ in range(reps):
        a=gram(X)
        s,info=condense(a,k)
    dt=(time.time()-t)/reps
    print('n,k',n,k,'elapsed %.5f s'%dt,'pass and price',info)
    if n>400: return
    Y=X/np.linalg.norm(X,axis=1)[:,None]
    def scaled(a,y):
        d=np.linalg.norm(y,axis=1)
        return complete(a)/np.outer(d,d)
    H=scaled(a,X)
    print('relative assembly defect',np.max(abs(H-Y@Y.conj().T)))
    # Project off the actual span using an independent orthogonal factor.
    Q=np.linalg.qr(Y[:k].conj().T)[0]
    U=Y[k:]-(Y[k:]@Q)@Q.conj().T
    rho=scaled(s,X[k:])-U@U.conj().T
    print('reduced defect eigs',np.linalg.eigvalsh(rho)[[0,-1]])
    assert np.linalg.eigvalsh(rho)[0]>-1e-13 and abs(rho).max()<1e-7
    for idx in (np.arange(n)[::-1],np.arange(n)//2):
        W=np.eye(idx.max()+1)[idx]
        v=complete(merge(W.shape[1],idx,a))
        d=np.sqrt(v.diagonal().real)
        err=(v-W.T@complete(a)@W)/np.outer(d,d)
        assert np.linalg.eigvalsh(err)[0]>-1e-14 and abs(err).max()<1e-9

if __name__=='__main__':
    if sys.argv[1]=='test':
        test(40,15,20)
        test(167,66,5)
        test(800,180)
        test(1650,550)
    else:
        run(sys.argv[1],**eval('dict(%s)'%(sys.argv[2] if len(sys.argv)>2 else '')))
