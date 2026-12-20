"""Trace and extension checks for all meshes used in the oscillation proof."""
from types import SimpleNamespace
import numpy as np
import cert2, fem

def shapes(p):
    for d,basis in enumerate(cert2.shapes(p)):
        n=2-d
        assert len(basis)==p+1-d
        for j,c in enumerate(basis):
            assert len(c)<=p+1-d and all(isinstance(z,int) for z in c)
            for order in range(n):
                assert c[0]==int(j==order) and sum(c)==int(j==n+order)
                c=[(i+1)*v for i,v in enumerate(c[1:])]
        assert all(v+w==int(k==0) for k,(v,w) in enumerate(zip(basis[0],basis[n],strict=True)))

def check(nx,nt,p,par):
    shapes(p)
    f=SimpleNamespace(nx=nx,nt=nt,p=p,par=par)
    fem.Fem.number(f)
    assert f.gm.shape==(nx*nt,(p+1)**2+2*p*p) and f.gm.min()==-1 and f.gm.max()==f.N-1
    g=f.gm.reshape(nx,nt,-1)
    even=par=='e'
    for i,(a,b) in enumerate(((0,(p+1)**2),((p+1)**2,(p+1)**2+p*p),((p+1)**2+p*p,None))):
        m=p+int(not i)
        n=1+int(not i)
        v=g[:,:,a:b].reshape(nx,nt,m,m)
        # Shared values and, where needed, shared physical slopes.
        assert np.array_equal(v[:-1,:,n:2*n,:],v[1:,:,:n,:])
        assert np.array_equal(v[:,:-1,:,n:2*n],v[:,1:,:,:n])
        assert (v[-1,:,n:2*n,:]==-1).all()
        if not i:
            assert (v[0,:,1,:]==-1).all()
            wall=np.full(m,-1)
            if even:
                assert f.con>=0
                wall[[0,2]]=f.con
            assert (v[0,:,0,:]==wall).all()
            assert (v[:,0,:,int(even)]==-1).all()
            assert (v[:,-1,:,2+int(even)]==-1).all()
        elif (i==2)==even:
            assert (v[:,0,:,0]==-1).all() and (v[:,-1,:,1]==-1).all()
    print('conforming',nx,nt,p,par,f.N)
    return f.N
def trials():
    for nx,nt in [(536,49),(766,51),(652,55)]:
        check(nx,nt,7,'e')
        if nx!=536:check(nx,nt,9,'e')
    check(300,49,7,'o')
if __name__=='__main__': trials()
