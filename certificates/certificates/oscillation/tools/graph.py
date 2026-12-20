"""Tree of subdomains for the positive joint stress Gram of Section 14.
Trial variables go as soon as all their elements have been assembled.
Keep all the Lambda components all the way to the root.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time
import numpy as np
from cert2 import build

def split(i,j,s,t,ratio=1):
    # Both coordinate directions have the same number of traces per edge.
    if (j-i)*ratio>=t-s and j-i>1 or t-s==1:
        k=(i+j)//2
        return (i,k,s,t),(k,j,s,t)
    k=(s+t)//2
    return (i,j,s,k),(i,j,k,t)

class Tree:
    def __init__(self,F,C,ratio=1):
        self.F=F
        self.C=C
        self.ratio=ratio
        self.total=np.bincount(F.gm.ravel()+1)[1:]
        assert len(self.total)==F.N and self.total.min()>0
        self.dims=[]
        self.live=self.peak=0
        self.pivots=0
    def walk(self,i,j,s,t,leaf=None,combine=None):
        if j-i==1 and t-s==1:
            e=i*self.F.nt+s
            h=np.array(self.C.el[e],int)
            ix=np.r_[self.F.gm[e],self.F.N+h]
            z=ix>=0
            g,counts=np.unique(ix[z],return_counts=True)
            children=None
        else:
            (x,cx,a),(y,cy,b)=[self.walk(*p,leaf,combine) for p in split(i,j,s,t,self.ratio)]
            children=(x,y,a,b)
            g,inv=np.unique(np.r_[x,y],return_inverse=True)
            counts=np.bincount(inv,weights=np.r_[cx,cy]).astype(np.int64)
        done=g<self.F.N
        assert np.all(counts[done]<=self.total[g[done]])
        done[done]=counts[done]==self.total[g[done]]
        n,k=len(g),int(done.sum())
        self.dims.append((n,k,children is None))
        self.peak=max(self.peak,self.live+n*n)
        self.pivots+=k
        val=None
        if leaf is not None:
            q=np.r_[np.flatnonzero(done),np.flatnonzero(~done)]
            r=np.argsort(q)
            pos=lambda v: r[np.searchsorted(g,v)]
            if children is None:
                val=leaf(e,n,k,z,pos(ix[z]),g[q])
            else:
                val=combine(n,k,pos(x),pos(y),a,b,g[q])
        if children is not None: self.live-=len(x)**2+len(y)**2
        self.live+=(n-k)**2
        return g[~done],counts[~done],val
    def run(self,leaf=None,combine=None):
        t=time.time()
        g,counts,val=self.walk(0,self.F.nx,0,self.F.nt,leaf,combine)
        nr=len(self.C.rows)
        assert np.array_equal(g,np.arange(self.F.N,self.F.N+nr))
        assert self.pivots==self.F.N and self.live==nr**2
        d=np.asarray(self.dims)
        print('nodes',len(d),'rows',nr,'pivots',self.pivots,'max n,k',d[:,:2].max(0),'peak full GiB',round(16*self.peak/2**30,3))
        for region,mask in [('leaf',d[:,2]==1),('small',(d[:,2]==0)&(d[:,0]<500)),('big',d[:,0]>=500)]:
            n,k=d[mask,:2].T
            c=np.sum(n**3-(n-k)**3)/6
            print(region,len(n),'G entries %.4g G complex MAC %.4g'%(sum(n*n)*1e-9,c*1e-9))
        print('elapsed %.3fs'%(time.time()-t),flush=True)
        return val

if __name__=='__main__':
    F,C,om,_=build(sys.argv[1])
    for r in map(float,sys.argv[2:] or [1]): Tree(F,C,r).run()
