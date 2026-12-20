"""Piecewise bounds on the stream function derivatives of the pinned spline.
Run from this directory. Transcendental one-dimensional constants use MPFR.
"""
import os,ctypes as C,time,resource
import numpy as np,gmpy2 as mp
import ball as b
from base import Flow
from ball import B,LD,ld,PI
def compile_splines():
    so='libspline.so'
    if not os.path.exists(so) or os.path.getmtime(so)<os.path.getmtime('spline.cpp'):
        import subprocess
        t=so+'.'+str(os.getpid())
        subprocess.check_call(['g++','-O3','-std=c++17','-ffp-contract=off','-fPIC','-shared','spline.cpp','-o',t])
        os.replace(t,so)
    return C.CDLL('./'+so)
_s=compile_splines().spline
_s.restype=None;_s.argtypes=[C.c_int]*3+[C.c_void_p]*6
def theta_coeff(F,X,nd,nx):
    arr=lambda a,d:np.ascontiguousarray(a,d)
    m=np.empty((nx,nd)+X.shape,dtype=LD);r=np.empty(m.shape)
    x,rad=arr(X.m,LD),arr(X.r,float)
    for i in range(nx):
        k=arr(F.K[F.lev[i]],float);a=arr(F.u[0][i],LD)
        assert len(k)==len(a)+13 and F.p==12
        _s(len(a),x.size,nd,*[v.ctypes.data for v in (k,a,x,rad,m[i],r[i])])
    return B(m,r)
def roots(n):
    return ld([(1-mp.cos(mp.const_pi()*(2*j+1)/(2*n)))/2 for j in range(n)])
orders=[(1,0),(0,1),(2,0),(1,1),(0,2)]
def suprema(F):
    # On each of the common angular spans a polynomial of degree at most 12.
    # Sample it at 13 roots, then bound its supremum by sqrt(25) by Parseval.
    n=np.searchsorted(F.bx,np.log(6400)+1.e-8)
    u=np.unique(np.concatenate(F.ms))
    z=B(u[:-1,None])+(B(u[1:,None])-B(u[:-1,None]))*roots(13)
    N=n+F.p
    assert F.bx[n]>8.77 and F.bx[0]==0
    A=theta_coeff(F,z,12,N)
    K=B(F.tx);P=ld(F.nth)/PI
    out={};scale=B(1)
    for l in range(12):
        wanted=[a for a,j in orders if j+9==l]+[a+9 for a,j in orders if j==l]
        if wanted:
            D=A[:,l]*scale
            for j in range(max(wanted)+1):
                if j in wanted:
                    v=D.a().max(-1)
                    out[j,l]=np.stack([v[i:i+13-j].max(0) for i in range(n)])*5.00001
                if j<max(wanted):
                    i=np.arange(D.shape[0]-1)
                    D=(D[1:]-D[:-1])*((12-j)/(K[i+13]-K[i+j+1]))[:,None,None]
        scale=scale*P
    return F.bx[:n+1],u*np.pi/F.nth,out
def pick_grid(nodes,sup,base,eps):
    # The interpolation error on the whole interval depends on the largest
    # derivative on any polynomial piece it intersects, knots included.
    def err(a,d):
        ok=(nodes[:-1]<d+1.e-12)&(nodes[1:]>a-1.e-12)
        return sup[ok].max()*(d-a+3.e-14)**9/(2**17*362880)*1.00001
    cuts=[base[0]];e=[]
    for right in base[1:]:
        while cuts[-1]<right:
            left=cuts[-1]
            m=right
            if err(left,right)>eps:
                lo,hi=left,right
                for _ in range(27):
                    mid=(lo+hi)/2
                    if err(left,mid)<=eps:lo=mid
                    else:hi=mid
                m=lo
                if right-m<.25*(m-left):m=(left+right)/2
            assert m-left>1.e-10 and err(left,m)<=eps
            cuts.append(m);e.append(err(left,m))
    return np.array(cuts),np.array(e)
def knot_ball(v,isth=False):
    a=B(v)
    if isth:
        assert v[-1]==np.pi
        a.put(-1,PI)
    else:
        for i in [2,1600,6400]:
            ix=np.nonzero(v==np.log(i))[0]
            assert ix.size==1 and abs(mp.log(i)-float(v[ix[0]]))<1e-14
            a.put(ix[0],ld(mp.log(i)))
    return a
def on_cells(v,n):
    return v[:-1,None]+(v[1:,None]-v[:-1,None])*roots(n)
def dct(n):
    def entry(k,j):
        u=(2*(n-j)-1)*k
        if u%(2*n)==n:return mp.mpfr(0)
        return (mp.mpfr(2) if k else mp.mpfr(1))/n*mp.cos(mp.const_pi()*u/(2*n))
    return ld([[entry(k,j) for j in range(n)] for k in range(n)])
def sample(F,X,Y):
    # Coefficients of psi in xi, after differentiation in theta.
    x=X.re(-1,1);y=Y*(ld(F.nth)/PI)
    I=np.searchsorted(F.tx,x.m.ravel())-1
    assert np.all(x.lo().ravel()>F.tx[I]) and np.all(x.hi().ravel()<F.tx[I+1])
    A=theta_coeff(F,y,3,I.max()+1)
    bx=b.basis(F.tx,F.p,I,x,3)
    # First assemble in xi, then multiply by the factor of the angular derivative.
    M=ld(F.nth)/PI
    shapes=X.shape+Y.shape
    def xi(i):
        v=B.z((len(I),I.max()+1))
        v.put((np.arange(len(I))[:,None],I[:,None]-F.p+np.arange(13)),bx[i][:,0])
        return v
    mat=[xi(i) for i in range(3)]
    for i,j in orders:
        f=(mat[i]@A[:,j].re(I.max()+1,-1)).re(*shapes).tr(0,2,1,3)
        for _ in range(j):f=f*M
        yield f
def make(F,X,Y,eps=2.e-7):
    t=time.time()
    xn,yn,bd=suprema(F)
    print('derivative bounds',len(xn)-1,len(yn)-1,'seconds',time.time()-t,flush=True)
    # Only the spline part. The explicit term is evaluated by the caller.
    x,ex=pick_grid(xn,np.maximum.reduce([bd[i+9,j] for i,j in orders]).max(axis=1),X[X<=np.log(6400)],eps/6)
    y,ey=pick_grid(yn,np.maximum.reduce([bd[i,j+9] for i,j in orders]).max(axis=0),Y,eps/6)
    print('flow interpolation',len(x)-1,len(y)-1,flush=True)
    n=9;T=dct(n);co=[];er=[]
    for a in sample(F,on_cells(knot_ball(x),n),on_cells(knot_ball(y,True),n)):
        A=T@a@T.T
        m=A.m.astype(float)
        rad=(A.r+np.abs(A.m-m).astype(float)).sum(axis=(-1,-2))*1.00001
        co.append(m);er.append(rad+ex[:,None]+5*ey[None,:])
    co=np.stack(co,axis=2);er=np.stack(er,axis=2)*1.00001
    print('errors',er.max(axis=(0,1)),'sup',np.sum(abs(co),(-1,-2)).max(axis=(0,1)),flush=True)
    assert np.isfinite(co).all() and np.isfinite(er).all()
    return dict(x=x,y=y,co=co,err=er)
if __name__=='__main__':
    import sys
    t=time.time();F=Flow();seed=np.load(sys.argv[1])
    D=make(F,seed['x'],seed['y'])
    np.savez(sys.argv[2],**D)
    print('seconds',time.time()-t,'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
