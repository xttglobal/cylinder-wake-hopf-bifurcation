"""NUMERICAL. Conforming adjoint and flux reconstruction in log polar cells.

Run with OPENBLAS_NUM_THREADS=1 python3 -B trial.py size d:q ...
The H(div) field is the sum of integrated side fluxes, a row-wise rotated
gradient, and a zero-normal polynomial with divergence equal to the
nonconstant part of the lower-order load. Two cell balance equations.
"""
import os,sys,time,resource
import numpy as np
from numpy.polynomial import Polynomial
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import splu
from fields import Grid,incident,R1,R2
def basis(t,k):
    if k==0:
        pp=[Polynomial(c) for c in [[1,0,-3,2],[0,1,-2,1],[0,0,3,-2],[0,0,-1,1]]]
    else:
        nodes=np.linspace(0,1,k+1)
        pp=[Polynomial.fromroots(np.delete(nodes,j))/np.prod(y-np.delete(nodes,j)) for j,y in enumerate(nodes)]
    return [np.stack([p.deriv(d)(t) for p in pp],axis=1) for d in range(2 if k else 3)]
def indexing(G,par,k):
    nx,ny=G.nx,G.ny
    ix,iy=np.indices((nx,ny))
    n=0
    def alloc(x,y,bad=None):
        nonlocal n
        idx=np.zeros((x,y),int)
        if bad is not None:idx[bad]=-1
        mask=idx==0;idx[mask]=np.arange(n,n+mask.sum());n+=mask.sum()
        return idx
    i,j=np.indices((2*nx+2,2*ny+2))
    axis=((j//2==0)|(j//2==ny))&(par!=0)
    s=alloc(*i.shape,(i<2)|(i>=2*nx)|(axis&(j%2==(0 if par==1 else 1))))
    if par==0:s[:,-2:]=s[:,:2]
    ids=[s[2*ix[...,None]+np.repeat(np.arange(4),4),2*iy[...,None]+np.tile(np.arange(4),4)]]
    for sig in [par,-par]:
        i,j=np.indices((k*nx+1,k*ny+1))
        hh=alloc(*i.shape,((i%k==0)&(j%k==0))|(i==k*nx)|(((j==0)|(j==k*ny))&(sig==1)))
        if par==0:hh[:,-1]=hh[:,0]
        a,b=np.indices((k+1,k+1))
        mask=(a%k!=0)|(b%k!=0)
        ids.append(hh[k*ix[...,None]+a[mask],k*iy[...,None]+b[mask]])
        i,j=np.indices((nx+1,ny))
        J=alloc(*i.shape,i==nx)
        i,j=np.indices((nx,ny+1))
        H=alloc(*i.shape,((j==0)|(j==ny))&(sig==1))
        if par==0:H[:,-1]=H[:,0]
        ids.append(np.stack([J[:-1],J[1:],H[:,:-1],H[:,1:]],axis=2))
    ntrial=n
    for _ in range(2):ids.append(alloc(nx,ny)[...,None])
    idx=np.concatenate(ids,axis=2)
    if par==0:
        unique,ind=np.unique(idx,return_inverse=True)
        assert unique[0]==-1
        idx=ind.reshape(idx.shape)-1
        ntrial=np.searchsorted(unique,ntrial)-1;n=len(unique)-1
    return idx,ntrial,n
def primitives(t,w):
    from numpy.polynomial.legendre import legvander,legint,legval
    V=legvander(2*t-1,len(t)-1)
    C=legint(np.eye(len(t)),lbnd=-1,axis=0)/2
    A=legval(2*t-1,C).T
    A[:,0]=0.
    B=A@np.linalg.inv(V)
    I=np.eye(len(t)); W=np.tile(w,(len(t),1))
    return np.array([np.kron(B,I),np.kron(B,W)]),np.array([np.kron(W,B),np.kron(I,B)])
class Elements:
    def __init__(self,G,k):
        self.G,self.k=G,k
        self.xi,self.th=primitives(G.t,G.w)
        self.bs=basis(G.t,0);self.bh=basis(G.t,k)
        self.w=np.kron(G.w,G.w)
    def sample(self,H,i):
        m=self.G.m
        a=H[i*m:i*m+m]
        return a.reshape(m,self.G.ny,m,-1).transpose(1,0,2,3).reshape(self.G.ny,m*m,-1)
    def column(self,i,data,be):
        G,k=self.G,self.k; m=G.m;ny=G.ny
        dx,dy=G.hx[i],G.hy[:,None,None]
        area=dx*dy; s=lambda h:self.sample(h,i)
        c=np.tile(G.C.reshape(ny,m),(1,m))[:,:,None]; b=np.tile(G.S.reshape(ny,m),(1,m))[:,:,None]
        e=np.repeat(1/G.r[i*m:(i+1)*m,0],m)[None,:,None]
        wx,wy=map(s,G.wind); ex,ey=map(s,G.drift)
        f11,f12,f21,f22=map(s,G.f)
        def basis2(a,d):
            h=np.array([1,dx,1,dx]);g=np.ones((ny,4));g[:,1::2]=dy[:,0]
            return e*np.kron(self.bs[a],self.bs[d])[None,:,:]*(h[None,None,:,None]*g[:,None,None,:]).reshape(ny,1,16)/dx**a/dy**d
        px,pt,pxx,pxt,ptt=[basis2(a,d) for a,d in ((1,0),(0,1),(2,0),(1,1),(0,2))]
        z1,z2=c*pt+b*px,b*pt-c*px
        zx=c*pxt+b*pxx-z1;zt=c*ptt-b*pt+c*px+b*pxt
        ux=b*pxt-c*pxx-z2;ut=b*ptt+c*pt+b*px-c*pxt
        def flux(a,d):
            r=np.kron(self.bh[a],self.bh[d])
            j,l=np.indices((k+1,k+1));mask=(j%k!=0)|(l%k!=0)
            return r[None,:,mask.ravel()]/dx**a/dy**d
        X=np.repeat(G.t,m);Y=np.tile(G.t,m);zero=X*0
        H=np.concatenate([flux(0,1),np.stack([1-X,X,zero,zero],axis=1)[None,:,:]/dy],axis=2)
        K=np.concatenate([-flux(1,0),np.stack([zero,zero,1-Y,Y],axis=1)[None,:,:]*np.ones_like(dy)/dx],axis=2)
        n=16+2*H.shape[-1]
        custom=len(data)==3
        if custom:rows,stress,load=data
        else:rows,field,lift,grad=data
        nr=len(rows)
        D=np.zeros((ny,4,m*m,n+nr))
        F=np.zeros((ny,2,n+nr))
        D[:,:,:,:16]=np.stack([zx+ex*z1,zt+ey*z1,ux+ex*z2,ut+ey*z2],axis=1)
        for j in range(2):
            a=16+j*H.shape[2]
            D[:,2*j,:,a:a+H.shape[2]]=H
            D[:,2*j+1,:,a:a+H.shape[2]]=K
            F[:,j,a+H.shape[2]-4:a+H.shape[2]]=[-1,1,-1,1]
        if custom:
            D[:,:,:,n:]=np.stack([s(f) for f in stress],axis=1)
            Z1,Z2=z1,z2
        elif G.xi[i]<np.log(R1)-1.e-12:
            p,q=map(s,field)
            D[:,:,:,n:]=np.stack([wx*p,wy*p,wx*q,wy*q],axis=1)
            if G.xi[i]<np.log(2.)-1.e-12:
                L1,L2=map(s,lift);a,d,h,l=map(s,grad)
                D[:,:,:,n:]-=np.stack([a+(ex-wx)*L1,d+(ey-wy)*L1,h+(ex-wx)*L2,l+(ey-wy)*L2],axis=1)
            Z1,Z2=np.concatenate((z1,p),axis=2),np.concatenate((z2,q),axis=2)
        else: Z1,Z2=z1,z2
        use=(dx>dy[:,0,0]).astype(int)
        for j,t in enumerate((f11*Z1+f21*Z2,f12*Z1+f22*Z2)):
            if custom:t=np.concatenate((t,s(load[j])),axis=2)
            for a,h in enumerate((slice(0,16),slice(n,None))):
                if a==1 and t.shape[-1]==16:continue
                u=t[:,:,slice(16,None) if a else slice(0,16)]
                D[:,2*j,:,h]-=dx*(self.xi[use]@u); D[:,2*j+1,:,h]-=dy*(self.th[use]@u)
                F[:,j,h]=area[:,0,:]*(self.w@u)
        r0,r1,r2,r3=[D[:,j] for j in range(4)]
        dev=np.concatenate([(c*r0-b*r1-b*r2-c*r3)/np.sqrt(2),b*r0+c*r1,c*r2-b*r3],axis=1)
        dev*=np.sqrt(2*area*np.tile(self.w,3)[None,:,None])
        dz=np.concatenate([zx,zt,ux,ut],axis=1)*np.sqrt(2*area*np.tile(self.w,4)[None,:,None])
        A=dev.transpose(0,2,1)@dev
        E=dz.transpose(0,2,1)@dz
        mat=np.zeros((ny,n+2,n+2+nr))
        mat[:,:n,:n]=A[:,:n,:n];mat[:,:16,:16]+=E/be
        mat[:,:n,n:n+2]=F[:,:,:n].transpose(0,2,1)
        mat[:,n:n+2,:n]=F[:,:,:n]
        mat[:,:n,n+2:]=A[:,:n,n:]
        mat[:,n:n+2,n+2:]=F[:,:,n:]
        return mat,A,E
def solve(G,par,d,q,k,be,retain=False):
    start=time.time()
    data=incident(G,d,q,par)
    idx,nt,n=indexing(G,par,k)
    nr=len(data[0]);nd=idx.shape[-1];el=Elements(G,k)
    A=[];E=[];K=[]
    for i in range(G.nx):
        a,b,c=el.column(i,data,be)
        K.append(a);A.append(b);E.append(c)
    A=np.concatenate(A);E=np.concatenate(E);K=np.concatenate(K)
    idx=idx.reshape(-1,nd)
    rhs=np.zeros((n+1,nr))
    np.add.at(rhs,idx,K[:,:,nd:])
    rhs=rhs[:n]
    l,r=np.broadcast_arrays(idx[:,:,None],idx[:,None,:])
    ok=(l>=0)&(r>=0)&(K[:,:,:nd]!=0)
    B=coo_matrix((K[:,:,:nd][ok],(l[ok],r[ok])),shape=(n,n)).tocsc()
    del K,l,r
    sd=B.diagonal()
    sd[:nt]=1/np.sqrt(sd[:nt])
    P=B[nt:,:nt]@diags(sd[:nt])
    sd[nt:]=1/np.sqrt(np.array(P.multiply(P).sum(axis=1)).ravel())
    D=diags(sd)
    print('  %s dofs %d nnz %d build %.3g'%('s' if par==1 else 'a',n,B.nnz,time.time()-start),flush=True)
    L=splu((D@B@D-diags(np.r_[np.zeros(nt),np.full(n-nt,1.e-7)])).tocsc(),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.)
    x=D@L.solve(D@rhs)
    err=D@(rhs-B@x)
    x+=D@L.solve(err)
    xx=np.vstack([x,np.zeros((1,nr))])[idx]
    y=xx[:,:16];z=np.concatenate([xx[:,:nd-2],-np.broadcast_to(np.eye(nr),(len(xx),nr,nr))],axis=1)
    energy=np.sum(y.transpose(0,2,1)@E@y,axis=0)
    res=np.sum(z.transpose(0,2,1)@A@z,axis=0)
    print('  nnzLU %d err %.2g total %.3g peak %d kB'%(L.nnz,np.linalg.norm(D@(rhs-B@x))/np.linalg.norm(D@rhs),time.time()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),flush=True)
    if retain:return xx[:,:nd-2]
    if os.getenv("EXPORT"):
        from witness import export
        export(G,par,d,q,k,xx[:,:nd-2],os.environ["EXPORT"])
    if int(os.getenv("VERIFY",0)):
        from verify import verify
        energy,res=verify(G,par,d,q,k,xx[:,:nd-2],int(os.getenv("VERIFY")))
    out=np.zeros((2,6,6))
    out[:,data[0][:,None],data[0]]=np.stack([energy,res])
    return out
def mesh(n,d,q):
    a=np.log(R1);b=np.log(R2)
    hi=float(os.getenv('RO',20000))
    def ladder(L,h,count):return np.geomspace(h,L,count)
    cut=np.log(2)
    x=np.unique(np.r_[np.linspace(0,cut,n//3+1),np.linspace(cut,a-.3,n+1),a-ladder(.3,.02/R1,n*2),a,a+ladder(.35,.02/R1,n*2),np.linspace(a+.35,b,n//2+1),np.linspace(b,np.log(hi),n//2+1)])
    y=np.r_[0,ladder(np.pi/2,.04/R1,n*2),np.pi-ladder(np.pi/2,.0004,n)[-2::-1],np.pi]
    if q!=0:
        t=q/np.sqrt((R1+d)*23.465/2)
        h=max(.01,min(.1,d/4))/R1
        u=np.r_[t,t+ladder(.05,h,n),t-ladder(min(.05,t*.9),min(h,t*.5),n)]
        y=np.sort(np.r_[y,u]);y=y[np.r_[True,np.diff(y)>1.e-9]]
    return x,y
def pair_bound(E,R,b):
    # Young's inequality followed by a 2-by-2 eigenvalue, true for all directions.
    def bound(t):
        return np.linalg.eigvalsh((1+t)*E+(1+1/t)*b*b*R)[-1]**.5
    from scipy.optimize import minimize_scalar
    return minimize_scalar(bound,bounds=(1e-6,1e6),method='bounded').fun
if __name__=='__main__':
    n=int(sys.argv[1]);k=int(os.getenv('DEG',2));be=float(os.getenv('BE',10))
    for arg in sys.argv[2:]:
        d,q=map(float,arg.split(':'))
        G=Grid(*mesh(n,d,q),int(os.getenv('ORDER',6)))
        print('d %g q %g cells %d x %d'%(d,q,G.nx,G.ny),flush=True)
        G.flow()
        E,R=sum(solve(G,p,d,q,k,be) for p in (1,-1))
        print(' o    ',np.sqrt(E.diagonal()).round(4))
        print(' res  ',np.sqrt(abs(R.diagonal())).round(4))
        print(' pair ',pair_bound(E[2:4,2:4],R[2:4,2:4],2.4))
        print(' total', (np.sqrt(E.diagonal())+2.4*np.sqrt(abs(R.diagonal()))).round(4),flush=True)
