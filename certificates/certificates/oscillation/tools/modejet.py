"""Trial polynomials in h=lambda-lc and t=normalized frequency offset."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np
import sys,time,resource
import modes,modefields,fem,flow

def inner(F,M,X,Y):
    m=F.n1**2
    # Columns of Y paired with X, using the velocity inner product.
    return np.einsum('eik,eil->kl',X[:,:m].conj(),M@Y[:,:m],optimize=True)

def run(base,out,adj=False,p=7,q=None,nu=.00010026+8.55646741j,slope=.0971924+.0353097j,
        ridge=.002,R=160000,H=.04,T=.00125,degree=2,steps=5,domain=None,**kw):
    t0=time.time()
    if domain is None:
        Fl=flow.Base(base,R=R)
        bx,bt=modes.mesh(Fl,**kw)
    else:
        Fl,bx,bt=domain
    kap=fem.rates(Fl.mu.imag,Fl.lam,.35,.5)[1]
    F=fem.Fem(Fl,bx,bt,'e',kap,p=p,q=q,chunk=64,adj=adj)
    print('mesh',F.nx,F.nt,'end',np.exp(bx[-1]),'N',F.N,'nu',nu,'adj',adj,flush=True)
    if adj:nu,slope=np.conj(nu),np.conj(slope)
    M=modes.Vgram(F)
    X=modes.inverse(F,M,nu,ridge,steps)
    Z=modefields.Fields(F)
    U=[X]
    assert 1<=degree<=3
    for k in range(1,degree+1):
        def load(a,b):
            z=Z.block(a,b)
            V,B,K,A,D,v,e=z.values(U[k-1][a:b],adj)
            rhs=np.zeros((b-a,B.shape[1],k+1),complex)
            rhs[:,:,:k]+=H*(D+slope*B)
            rhs[:,:,1:]+=T*B
            for j in range(2,k+1):
                rhs[:,:,:k-j+1]+=(-H/Fl.lam)**j*z.values(U[k-j][a:b],adj)[2]
            G,L,_=F.tab(a,b)
            return -np.swapaxes((G+nu*L).conj(),1,2)@rhs
        Y=np.concatenate(F.solve(F.load(load,k+1)))
        al=inner(F,M,X,Y)/inner(F,M,X,X)
        Y-=X*al
        U.append(Y)
        print('degree',k,'gauge removed',al,'V',np.sqrt(abs(inner(F,M,Y,Y).diagonal())),
              'elapsed %.1fs'%(time.time()-t0),flush=True)
    # Global dofs enforce single-valued traces even for the rounded jets.
    # One file per coefficient to stay under the automatic return cap.
    for k,Y in enumerate(U):
        for j in range(k+1):
            u=np.zeros(F.N+1,complex)
            u[F.gm]=Y[:,:,j]
            assert u[-1]==0 and np.array_equal(u[F.gm],Y[:,:,j])
            np.savez(out+'_%d%d.npz'%(k-j,j),x=u,bx=bx,bt=bt,p=p,kap=kap,mu=nu,slope=slope,
                     adj=adj,base=base,H=H,T=T)
    print('peak %.4f GiB elapsed %.1fs'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20,time.time()-t0))

if __name__=='__main__':run(**eval('dict(%s)'%sys.argv[1]))
