"""Numerical mode and stress fields for the normalized pencil."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np
import fem, flow
import time,sys

class Fields:
    def __init__(self,F):
        self.F=F
        self.K=np.sqrt(F.kap)
        self.P=[]
        for a in [F.P,F.flow.der(F.x,F.t)]:
            self.P.append([a['x'],a['t'],a['xx']+a['tt']])
    def block(self,l,h):
        F=self.F
        e=np.arange(l,h)
        i,j=e//F.nt,e%F.nt
        q=F.q
        a,b=F.hx[i],F.ht[j]
        def basis(u,v,d):
            r=np.stack(u)[None]/v[:,None,None,None]**np.arange(d)[None,:,None,None]
            if d==3:r[:,:,[1,3]]*=v[:,None,None,None]
            return r
        self.ux,self.ut=[basis(F.c1,v,3) for v in (a,b)]
        self.vx,self.vt=[basis(F.c0,v,2) for v in (a,b)]
        ix=i[:,None]*q+np.arange(q)
        it=j[:,None]*q+np.arange(q)
        self.x=F.x[ix][:,:,None,None]
        self.r=np.exp(self.x)
        self.w=(np.sqrt((a*b)[:,None,None]*F.w[None,:,None]*F.w[None,None,:]))[:,:,:,None]
        self.pl=[[F.lam*M[ix[:,:,None],it[:,None,:]][:,:,:,None]/self.r**2 for M in p] for p in self.P]
        return self
    def values(self,X,adj=False):
        F=self.F
        m=F.n1**2
        k=self.K
        r=self.r
        def val(y,one):
            n=F.n1 if one else F.n0
            v=y.transpose(0,2,1).reshape(len(y),-1,n,n)
            x,t=(self.ux,self.ut) if one else (self.vx,self.vt)
            return lambda i,j: (x[:,i].swapaxes(-1,-2)[:,None]@v@t[:,j,None]).transpose(0,2,3,1)
        p=val(X[:,:m],1)
        h=val(X[:,m:m+F.n0**2],0)
        g=val(X[:,m+F.n0**2:],0)
        dx,dt=p(1,0),p(0,1)
        xx,xt,tt=p(2,0),p(1,1),p(0,2)
        L=xx+tt
        z=dx*0
        def vec(*f):
            return np.stack([self.w*v for v in f],axis=1).reshape(len(X),3*F.q**2,-1)
        V=vec(L/r,k*dx,k*dt)
        B=vec(z,dx/k,dt/k)
        K=vec(L/r,z,z)
        Q=vec(r*h(0,0),(h(1,0)-g(0,1))/k,(h(0,1)+g(1,0))/k)
        def drift(x,t,o):
            if adj:return vec(r*(t*dx-x*dt),-o*dt/k,o*dx/k)
            return vec(z,(t*L+o*dt)/k,-(x*L+o*dx)/k)
        A=K+Q+drift(*self.pl[0])
        D=drift(*self.pl[1])-K/F.lam
        # r times |velocity| and sqrt(2) times the norm of the
        # symmetric gradient. Full-domain normalization by sqrt(2) later.
        v=np.hypot(abs(dx),abs(dt))
        E=np.hypot(2*abs(xt-dt),abs(tt-xx+2*dx))/r
        return V,B,K,A,D,v,E

def load(base,primal,dual,q=9,adj=False,chunk=128):
    a,b=[np.load(i) for i in (primal,dual)]
    assert all(np.array_equal(a[k],b[k]) for k in ['bx','bt','p','lam','kap'])
    assert not bool(a['adj']) and bool(b['adj'])
    F=fem.Fem(flow.Base(base,R=160000),a['bx'],a['bt'],'e',float(a['kap']),p=int(a['p']),q=q,adj=adj,chunk=chunk)
    return F,a['x'],b['x'],complex(a['mu'])

def measure(base,primal,dual,q=9,**kw):
    t0=time.time()
    F,X,Y,mu=load(base,primal,dual,q,**kw)
    T=Fields(F)
    a=np.zeros(12,complex)
    b=np.zeros(6)
    # Whole strips for the T and Schur scalar weights.
    for i in range(F.nx):
        l,h=i*F.nt,(i+1)*F.nt
        T.block(l,h)
        u,B,K,A,D,v,e=T.values(X[l:h])
        z,J,L,C,G,w,f=T.values(Y[l:h],True)
        ip=np.vdot
        su=A+mu*B
        sz=C+np.conj(mu)*J
        a+=np.array([ip(z,B),ip(z,su),ip(sz,u),ip(z,D),ip(G,u),ip(u,u),ip(z,z),
                     ip(su,su),ip(sz,sz),ip(B,B)*F.kap,ip(J,J)*F.kap,ip(u,J)])
        # T(u), T(sym z), Sc, Sy.
        strip=lambda a:a[:,:,:,0].transpose(1,0,2).reshape(q,-1)
        V,Z=strip(v),strip(f)
        wt=(F.ht[:,None]*F.w).ravel()
        wx=F.hx[i]*F.w
        ln=T.x[0,:,0,0]
        near=ln<np.log(1600)
        b+=np.array([np.sum(wx*near*ln*V.max(1)**2)/2,np.sum(wx*near*ln*Z.max(1)**2)/2,
                     np.sum(wx*near*np.sqrt(ln*((V*Z)**2@wt)/2)),wx@(V*Z)@wt,wx@(V**2)@wt,wx@(Z**2)@wt])
        if i in (0,F.nx//2):
            for adj,U,R in ((False,X,su),(True,Y,sz)):
                F.adj=adj
                M,N,_=F.tab(l,h)
                print('stress agreement',adj, np.max(abs(R-(M+(np.conj(mu) if adj else mu)*N)@U[l:h])))
    print('B',a[0],'inverse',1/abs(a[0]),'pairing',a[1],a[2],'slope pair',a[3],a[4])
    print('V, residual, L2',np.sqrt(abs(a[5:11])))
    print('normalized nu',mu-a[1]/a[0],'nuprime',-a[3]/a[0],'physical slope',-a[3]/a[0]+mu/F.lam)
    b[:2]=np.sqrt(b[:2]);print('T(u) T(Dz) Sc Sy L2sq(u) L2sq(Dz)',b)
    for rad in [0,.0055,.012]:
        c=F.lam*(2e-7+2e-5*rad)
        y=F.lam*(2e-6+1e-4*rad)
        s=c*b[2]+y*b[3]
        r=c*b[0]+y*np.sqrt(b[4])
        d=(c*b[1]+y*np.sqrt(b[5]))/T.K
        k=(s+(r+np.sqrt(abs(a[7])))*(d+np.sqrt(abs(a[8])))/.04)/abs(a[0])
        print('radius',rad,'perturbation scalar, primal, adjoint, error at gap .04',s,r,d,k)
    print('elapsed %.2f'%(time.time()-t0))

if __name__=='__main__':measure(**eval('dict(%s)'%sys.argv[1]))
