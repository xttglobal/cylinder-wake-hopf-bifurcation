"""Reuse one factorization for many targets, diagnostic dual estimates only.
OPENBLAS_NUM_THREADS=1 python3 -B scan.py N q d1 d2 ...
q locates the physical direction in units sqrt(kappa R1).
"""
from fields import Grid,incident,kap
import trial as t
import os,sys,time,resource,numpy as np
from scipy.sparse import diags,coo_matrix
from scipy.sparse.linalg import splu
class Family:
    def __init__(self,G,par,be,k=2):
        self.G,self.par,self.be,self.k=G,par,be,k
        idx,nt,n=t.indexing(G,par,k)
        self.ids=idx.reshape(-1,idx.shape[-1])
        self.nd=idx.shape[-1];self.n=n
        self.el=t.Elements(G,k)
        self.lu=None
    def factor(self,K):
        idx=self.ids;nd=self.nd
        n=self.n
        nt=n-2*len(idx)
        l,r=np.broadcast_arrays(idx[:,:,None],idx[:,None,:])
        ok=(l>=0)&(r>=0)&(K[:,:,:nd]!=0)
        B=coo_matrix((K[:,:,:nd][ok],(l[ok],r[ok])),shape=(n,n)).tocsc()
        sd=B.diagonal()
        sd[:nt]=1/np.sqrt(sd[:nt])
        P=B[nt:,:nt]@diags(sd[:nt])
        sd[nt:]=1/np.sqrt(np.array(P.multiply(P).sum(axis=1)).ravel())
        D=diags(sd)
        self.lu=splu((D@B@D-diags(np.r_[np.zeros(nt),np.full(n-nt,1.e-7)])).tocsc(),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.)
        self.D,self.B=D,B
    def run(self,targets):
        # Concatenate the data columns. Output the full Grams for the chosen targets.
        chunks=[incident(self.G,d,q,self.par) for d,q in targets]
        rows=np.concatenate([a[0]+6*l for l,a in enumerate(chunks)])
        data=[rows]+[tuple(np.concatenate(v,axis=-1) for v in zip(*(a[i] for a in chunks))) for i in range(1,4)]
        return self.columns(data,len(targets))
    def columns(self,data,count=None):
        rows=data[0]
        nr=len(rows);nd=self.nd
        A=[];E=[];K=[]
        for i in range(self.G.nx):
            a,b,c=self.el.column(i,data,self.be)
            K.append(a if self.lu is None else a[:,:,nd:].copy());A.append(b);E.append(c)
        A=np.concatenate(A);E=np.concatenate(E);K=np.concatenate(K)
        if self.lu is None:self.factor(K)
        D,B,L,idx=self.D,self.B,self.lu,self.ids
        rhs=np.zeros((self.n+1,nr))
        np.add.at(rhs,idx,K[:,:,-nr:]);rhs=rhs[:self.n]
        del K
        x=D@L.solve((D@rhs))
        x+=D@L.solve(D@(rhs-B@x))
        xx=np.vstack((x,np.zeros((1,nr))))[idx]
        y=xx[:,:16];z=np.concatenate([xx[:,:nd-2],-np.broadcast_to(np.eye(nr),(len(xx),nr,nr))],axis=1)
        energy=np.sum(y.transpose(0,2,1)@E@y,axis=0)
        res=np.sum(z.transpose(0,2,1)@A@z,axis=0)
        if count is None:return xx[:,:nd-2].copy(),energy*.5,res*.5
        out=np.zeros((2,6*count,6*count))
        out[:,rows[:,None],rows]=np.stack([energy,res])
        return out
def main(n,q0,ds):
    start=time.time()
    angle=q0/np.sqrt(t.R1*kap)
    assert 0<=angle<np.pi
    x,y=t.mesh(n,1,q0*np.sqrt((t.R1+1)/t.R1))
    G=Grid(x,y,int(os.getenv('ORDER',6)))
    G.flow();be=float(os.getenv('BE',25));b=float(os.getenv('B',2.4))
    print('N',n,'chart',q0,'dims',G.nx,G.ny,'be',be,'b',b,flush=True)
    batch=int(os.getenv('BATCH',3));data=[[(d,angle*np.sqrt(kap*(t.R1+d))) for d in ds[i:i+batch]] for i in range(0,len(ds),batch)]
    vals=[]
    for par in (1,-1):
        s=Family(G,par,be)
        for i,box in enumerate(data):
            r=s.run(box)
            if par==1:vals.append(r);continue
            EE,RR=r+vals[i]
            for j,(d,q) in enumerate(box):
                l=slice(6*j,6*j+6)
                E,R=EE[l,l],RR[l,l]
                v=np.sqrt(E.diagonal())+b*np.sqrt(abs(R.diagonal()))
                print('%9.4g q %8.3g'%(d,q),' '.join('%8.3f'%u for u in [v[0],v[1],t.pair_bound(E[2:4,2:4],R[2:4,2:4],b),v[4],v[5]]),flush=True)
        del s
    print('total %.3f s peak %d kB'%(time.time()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
if __name__=='__main__':main(int(sys.argv[1]),float(sys.argv[2]),list(map(float,sys.argv[3:])))
