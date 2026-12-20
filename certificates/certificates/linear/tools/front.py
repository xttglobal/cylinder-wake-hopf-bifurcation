"""Count or eliminate fronts on a binary partition of the moment cells."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np
import time

def incidence(s):
    nx,ny=s.nx,s.ny
    k=s.o['k']
    def active(knots,b):
        return np.searchsorted(knots,(b[1:]+b[:-1])*.5)[:,None]+np.arange(-1-k,0)
    i,j=active(s.tx,s.bx),active(s.ty,s.by)
    W=s.iw[i[:,None,:,None],j[None,:,None,:]]
    v=s.vx
    t=np.full((nx,ny,s.nt),-1)
    if s.nt:t[s.ncut:]=s.ne+s.nw+np.arange(s.nt)
    ids=[s.ex[:-1],s.ex[1:],s.ey[:,:-1],s.ey[:,1:],np.where(W<0,-1,s.ne+W),t,
         v[:-1,:-1],v[:-1,1:],v[1:,:-1],v[1:,1:]]
    # Local ordering in Rig is by component, then by edge.
    edges=np.concatenate(ids[:4],-1)
    return np.concatenate([a.reshape(nx,ny,-1) for a in [edges]+ids[4:]],-1).astype(np.int32)

def tree(nx,ny,ratio=1):
    """Cells arrive in lexicographic order. Each merge triggers on the
    last incident leaf; its children are disjoint rectangles."""
    plan=[[] for _ in range(nx*ny)]
    def rec(x,X,y,Y):
        if x+1==X and y+1==Y:return x*ny+y
        if X-x>1 and (Y-y==1 or X-x>=(Y-y)*ratio):
            m=(x+X)//2; a,b=rec(x,m,y,Y),rec(m,X,y,Y)
        else:
            m=(y+Y)//2; a,b=rec(x,X,y,m),rec(x,X,m,Y)
        plan[b].append(a)
        return b
    rec(0,nx,0,ny)
    return plan

def packed(n):return n*(n+1)//2

class Fronts:
    def __init__(self,s,ratio=1,W=False):
        self.g=incidence(s).reshape(s.nx*s.ny,-1)
        if W:self.g=np.where(self.g>=s.ne,self.g-s.ne,-1)
        self.need=np.bincount(self.g[self.g>=0])
        assert len(self.need)==(0 if W else s.ne)+s.nw+s.nt and self.need.min()>0
        self.plan=tree(s.nx,s.ny,ratio)
        self.pending={}; self.peak=self.live=self.flops=self.big=self.elim=self.fill=0
        self.start=time.time()
    def cell(self,q,values=None):
        g=self.g[q]; g=g[g>=0]
        node=self.merge(g,np.ones(len(g),np.int32),values,None)
        for idx in self.plan[q]:
            old=self.pending.pop(idx)
            I=np.concatenate((old[0],node[0])); counts=np.concatenate((old[1],node[1]))
            node=self.merge(I,counts,old[2],node[2])
        self.pending[q]=node
    def merge(self,I,counts,A,B):
        ids,bk=np.unique(I,return_inverse=True)
        total=np.bincount(bk,weights=counts).astype(np.int32)
        done=total==self.need[ids]
        n=len(ids); k=int(done.sum()); m=n-k
        self.big=max(n,self.big);self.elim+=k;self.fill+=packed(n)-packed(m)
        f=lambda i:i*(i+1)*(i+2)//3
        self.flops+=f(n)-f(m)
        self.peak=max(self.peak,self.live+packed(n)+packed(m))
        self.live+=packed(m)
        if B is not None:self.live-=packed(A[0])+packed(B[0])
        C=self.reduce(bk,n,k,done,A,B)
        return ids[~done],total[~done],C
    def reduce(self,bk,n,k,done,A,B):
        return (n-k,)
    def finish(self):
        assert len(self.pending)==1 and self.live==0 and self.elim==len(self.need)
        return dict(maxfront=self.big,storage_MiB=round(16*self.peak/2**20,1),
                    nnz_M=round(self.fill/1e6,2),Gflop=round(self.flops/1e9,2),
                    elapsed_s=round(time.time()-self.start,1))

if __name__=='__main__':
    import cert,sys
    class Layout(cert.Cert):
        def mesh(s,R,Ro,o):return np.arange(nx+1,dtype=float),nx-20,np.arange(ny+1,dtype=float)
    for arg in sys.argv[1:]:
        nx,ny,par,ratio=arg.split(','); nx,ny=int(nx),int(ny)
        s=Layout(par,np.exp(nx-20),np.exp(nx),cert.opts(['tails=v0,0'] if par=='a' else []),(None,None))
        c=Fronts(s,float(ratio))
        for q in range(nx*ny):c.cell(q)
        print(arg,c.finish(),flush=True)

import ctypes as C
from functools import lru_cache
import ball as bl
@lru_cache(None)
def routine():
    f=bl.lib('front',['-O3','-ffp-contract=off']).partial
    f.argtypes=[C.c_int32]*4+[C.c_void_p]*6
    f.restype=C.c_int
    return f
@lru_cache(None)
def tri(n):
    return np.triu_indices(n)

def partial(n,k,ip,A,rad=None,B=None):
    """Return a lower Schur form, with the number of negative squares
    separated off. All packed matrices have exact x87 entries."""
    m,nA=A
    r,nB=(0,None) if B is None else B
    ip=np.ascontiguousarray(ip,np.int32)
    assert ip.shape==(m+r,) and ip.min()>=0 and ip.max()<n
    assert nA.shape==(packed(m),) and nA.flags.c_contiguous and nA.dtype==bl.LD
    if B is not None:
        assert nB.shape==(packed(r),) and nB.flags.c_contiguous and nB.dtype==bl.LD
        assert len(np.unique(ip[:m]))==m and len(np.unique(ip[m:]))==r
    else:
        assert rad is not None and rad.shape==nA.shape and rad.dtype==float and rad.flags.c_contiguous
        assert np.all(np.isfinite(nA)) and np.all(np.isfinite(rad)) and np.all(rad>=0) and np.bincount(ip).max()<=2
    stats=np.empty(2)
    out=np.empty(packed(n-k),bl.LD)
    ptr=lambda a:None if a is None else a.ctypes.data
    neg=routine()(n,k,m,r,*map(ptr,(ip,nA,rad,nB,out,stats)))
    assert 0<=neg<=k,('front',n,k,neg)
    return neg,(n-k,out),stats

class Numeric(Fronts):
    def __init__(self,s,W=False):
        super().__init__(s,W=W)
        self.W=W;self.ne=s.ne;self.neg=0
        self.price=0;self.pivot=np.inf;self.wall=0
        self.next=0
    def add(self,ids,M,R):
        t=time.time()
        if self.W:
            z=ids>=self.ne
            ids=ids[z]-self.ne
            M=-M[np.ix_(z,z)];R=R[np.ix_(z,z)]
        q=self.next; g=self.g[q]
        assert np.array_equal(ids,g[g>=0]),('incidence',q)
        I=tri(len(ids))
        self.cell(q,(len(ids),M[I],R[I]))
        self.next+=1
        self.wall+=time.time()-t
    def reduce(self,bk,n,k,done,A,B):
        order=np.r_[np.flatnonzero(done),np.flatnonzero(~done)]
        inv=np.empty(n,dtype=np.int32);inv[order]=np.arange(n)
        rad=None if B is not None else A[2]
        neg,out,stats=partial(n,k,inv[bk],A[:2],rad,B)
        self.neg+=neg
        self.price=max(self.price,stats[0])
        self.pivot=min(self.pivot,stats[1])
        return out
    def finish(self):
        assert self.next==len(self.g)
        profile=super().finish()
        profile.update(neg=self.neg,maxshift=float(self.price),minpivot=float(self.pivot),factor_s=round(self.wall,1))
        return profile
