"""Generate the exact dyadic parameters of the exterior approximation.
The solve only chooses the numbers. The verifier works on the stored numbers.
v = (12/5) theta/t does not depend on lambda, u = (lambda-lc)/H.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import hashlib, sys, time
import numpy as np
import gmpy2 as gp
from wake import Grid, Wake, mp
from resid import mq, ld, LD
import ser

H=LD('.02500000001')
def keys(n):
    return [(j,k) for j in range(n,7) for k in range(j//2+1)]

def dct(n):
    p=gp.const_pi()
    # v_i=9 (1-cos(pi i/n))/2; coefficients of T_j(2v/9-1)
    A=np.array([[gp.cos(p*(n-i)*j/n)*2/n for i in range(n+1)] for j in range(n+1)])
    A[[0,-1]]/=2
    A[:,[0,-1]]/=2
    return A

def generate(C,lc,n=94,m=7):
    gp.get_context().precision=190
    t0=time.time()
    D=dct(n)
    # Use Chebyshev zeros to sample the lambda parameter, then transform
    # to powers in u by Lagrange interpolation.
    x=[gp.cos((2*i+1)*gp.const_pi()/(2*m)) for i in range(m)]
    A=[]
    for i,r in enumerate(x):
        a=np.array([mp(1)])
        for j,s in enumerate(x):
            if j!=i: a=np.convolve(a,np.array([-s,mp(1)]))/(r-s)
        A.append(a)
    C=np.array([[mq(v) for v in g] for g in C])
    out=[]
    for u in x:
        h=mq(H)*u
        lam=mp(float(lc))+h
        F,A2,D2,A4,D4=sum(c*h**k for k,c in enumerate(C))
        grid=Grid(n,mp(9)*gp.sqrt(lam)/2*5/12)
        w=Wake(grid,lam,F,A2,order=6,dip=(D2,D4),intercepts=(A4,))
        p=[w.slope]+[w.pot[j][k] for j,k in keys(2)]
        tab=[w.W[j,k] for j,k in keys(2) if (j,k)!=(2,1)]
        tab+=[w.get(w.H,j,k) for j,k in keys(3) if (j,k)!=(3,1)]
        vals=np.concatenate((np.array(p),(np.array(tab)@D.T).ravel()))
        out.append(vals)
        print('node',len(out),'elapsed %.2fs'%(time.time()-t0),flush=True)
    data=ld(np.array(A).T@np.array(out))
    return data

def unpack(data):
    nh=1+len(keys(2))   # first scalar is the Hermite slope
    A=dict(zip(keys(2),data[:,1:nh].T))
    V=data[:,nh:]
    a=[z for z in keys(2) if z!=(2,1)]
    b=[z for z in keys(3) if z!=(3,1)]
    assert V.shape[1]%(len(a)+len(b))==0
    v=V.reshape(len(data),len(a)+len(b),-1).transpose(1,0,2)
    return data[:,0],A,dict(zip(a,v)),dict(zip(b,v[len(a):]))

def digest(data,src,C,lc):
    a=hashlib.sha256(b'wake-1 '+src.encode())
    for arr in [data,C,np.array([lc,H],LD)]:
        a.update(str(arr.shape).encode())
        for v in ser.split(arr): a.update(np.ascontiguousarray(v,'<f8').tobytes())
    return a.hexdigest()

def source(f):
    z=np.load(f)
    par=eval(str(z['par']),{'np':np})
    cs=z['cs']
    lc=float(z['lamc'])
    sha=ser.digest(cs,lc,par)
    assert str(z['sha256'])==sha and lc==ser.LAMC and par['cut']>0
    return cs[:,-5:],lc,sha

def read(f):
    z=np.load(f)
    data=z['data']
    src=str(z['source'])
    assert str(z['sha256'])==digest(data,src,z['globals'],float(z['lc']))
    return z['globals'],float(z['lc']),unpack(data),src

if __name__=='__main__':
    if sys.argv[1]=='demo':
        C=np.array([[-32.9921934,-.564,-2.707,0,0],[-.735,.01,-.1,0,0]],LD)
        lc=ser.LAMC
        sha='demo'
    else: C,lc,sha=source(sys.argv[1])
    data=generate(C,lc,*map(int,sys.argv[3:5]))
    print('order maxima',np.amax(abs(data),axis=1),'sha256',digest(data,sha,C,lc))
    np.savez(sys.argv[2],data=data,globals=C,lc=lc,source=sha,sha256=digest(data,sha,C,lc))
