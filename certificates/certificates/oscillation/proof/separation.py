"""A-posteriori separation on the positive joint matrix."""
from common import *
import cells,joint,time,resource,sys
from joint import lib,ptr
lib.realgram.argtypes=lib.gram.argtypes
def rgram(X):
    n,k=X.shape
    G=np.zeros((n,n),complex)
    if n: assert lib.realgram(n,k,ptr(X),ptr(G))==0
    return G
class Sweep(joint.Sweep):
    def __init__(self,F,C,om,A,T,stat):
        super().__init__(F,C,om*1j,.2,.15)
        self.static=stat
        self.A,self.T=A,T
        p=F.p
        self.hx,self.ht,self.sx,self.st=[tabs(b,18,p=p,stress=stress,angular=ang)[1]
            for stress in (False,True) for b,ang in [(F.bx,False),(F.bt,True)]]
        self.visited=np.zeros((F.nx,F.nt),int)
        self.w=rule(18)[1]
        self.lg,self.norm=leg(18),legnorm(18)
        la,ka,omega,a,m=map(rat,(F.lam,F.kap,om,self.a,self.mass))
        def sq(x):
            l=Q(mp.isqrt(int(x*2**300)),2**150)
            h=l+Q(1,2**150)
            assert 0<l and l*l<=x<=h*h
            return box(l,h)
        self.param=np.array([sq(1/ka),sq(la**2/ka),sq(omega**2/ka),box(a),sq(a*a*ka+m*m),box(0)])
        self.dx=[rat(b)-rat(a) for a,b in zip(F.bx,F.bx[1:])]
        self.dt=[rat(b)-rat(a) for a,b in zip(F.bt,F.bt[1:])]
        self.prep=api('prepare',5,14,'element')
        self.ass=api('assemble_real',2,4,'element')
    def element(self,e):
        F,C=self.F,self.C
        i,j=divmod(e,F.nt)
        self.visited[i,j]+=1
        nr=len(C.el[e])
        mx,mt=0,0
        if e in C.pc:
            mx,mt=map(int,C.mxt[e])
            rows=np.array(C.pc[e][2:])
        else:
            rows=C.e[C.el[e]].T.reshape(2,1,nr).copy()
        assert rows.shape==(2,(mx+1)*(mt+1),nr)
        p=F.p
        m=0 if self.static else (p+1)**2
        n=m+2*p*p+nr
        X=np.zeros((n+m,3*18**2),complex)
        V=np.zeros((m,3*18**2),complex)
        d=np.empty(n)
        w=self.dx[i]*self.dt[j]
        self.param[5]=box(w*ANGLE[0],w*ANGLE[1])
        assert self.prep(p,self.static,mx,mt,nr,self.hx[i],self.ht[j],self.sx[i],self.st[j],
                         self.A[i,j],self.T[i,j],self.lg,self.norm,self.w,self.param,rows,X,V,d)==n
        out=np.zeros((n,n),complex)
        assert self.ass(n,m,rgram(X),rgram(V),d,out)==n
        return out
def upper(A,q):
    n=len(A)
    H=joint.complete(A)
    l,W=np.linalg.eigh(H)
    v=np.ascontiguousarray(W[:,-1]*np.sqrt(max(0.,l[-1])) if q else np.zeros(n,complex))
    u=l[-1-q]+1e-9
    L=np.linalg.cholesky(u*np.eye(n)+np.outer(v,v.conj())-H)
    top=np.empty(n)
    assert api('finish',1,4,'joint')(n,A,joint.gram(L),v,top)==n
    print('numerical eigenvalues',l[-5:][::-1],'verified',top.max())
    return rat(top.max())*Q('1.000201')
def run(k,par,p,test=0):
    t=time.monotonic()
    F,C,om,A,T=cells.get(k,p,par)
    q=int(k==1 and par=='e')
    w=Sweep(F,C,om,A,T,k==12)
    print('mesh',F.nx,F.nt,'p',F.p,'eta',C.eta,'c',C.c,'kap',F.kap,'delta',C.de,'om',om,flush=True)
    def stats():
        print('seconds %.3f peak %.3f GiB'%(time.monotonic()-t,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
    if test:
        t=time.monotonic()
        w.t0=time.time()
        joint.graph.Tree(F,C).walk(0,test,0,test,w.leaf,w.combine)
        print('SAMPLE',test**2)
        return stats()
    M=w.run()
    assert (w.visited==1).all()
    assert M.shape==(len(C.rows),len(C.rows))
    B=upper(M,q)
    print('COMPLETE',k,par,p,'q',q,'upper',repr(up(B)),'gamma',repr(C.gamma))
    stats()
if __name__=='__main__':
    run(int(sys.argv[1]),sys.argv[2],*map(int,sys.argv[3:]))
