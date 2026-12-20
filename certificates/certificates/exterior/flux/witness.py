"""Float proposal. All saved entries are used as exact dyadic rationals.
The checker reads cell-local DOFs and checks continuity separately.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np
from fields import Grid,incident
from trial import basis

def export(mesh,par,d,q,k,sol,prefix):
    assert q==0 and k==2
    g=Grid(mesh.xi,mesh.th,10)
    g.flow();rows,field,_,_=incident(g,d,q,par)
    p=8;m=g.m
    B=basis(g.t,0)
    T=np.polynomial.legendre.legvander(2*g.t-1,p-1)
    L=(T.T*g.w)*(1+2*np.arange(p))[:,None]
    index=int(np.nonzero(rows==(2 if par==1 else 3))[0][0])
    sol=sol[:,:,index].reshape(g.nx,g.ny,-1).copy()
    gpoly=np.zeros((g.nx,g.ny,2,p,p))
    for i in range(g.nx-1,-1,-1):
        dx,dy=g.hx[i],g.hy
        def s(A):return A[i*m:i*m+m].reshape(m,g.ny,m).transpose(1,0,2)
        e=1/g.r[i*m:i*m+m,0][None,:,None]
        c=g.C.reshape(g.ny,1,m);t=g.S.reshape(g.ny,1,m)
        coef=sol[i,:,:16].copy().reshape(g.ny,4,4)
        coef[:,1::2,:]*=dx;coef[:,:,1::2]*=dy[:,None,None]
        v=B[1]@coef@B[0].T/dx;u=(B[0]@coef@B[1].T)/dy[:,None,None]
        a1=-e*(t*v+c*u);a2=-e*(-c*v+t*u)
        if i*m<field[0].shape[0]:
            a1+=s(field[0][...,index]);a2+=s(field[1][...,index])
        for j in range(2):
            p0=L@(s(g.f[j])*a1+s(g.f[2+j])*a2)@L.T
            gpoly[i,:,j]=p0
            side=16+j*9+5
            J=sol[i,:,side:side+4]
            if i+1<g.nx:J[:,1]=sol[i+1,:,side]
            J[:,0]=J[:,1]+J[:,3]-J[:,2]-dx*dy*p0[:,0,0]
    np.savez(prefix+('s' if par==1 else 'a'),x=g.xi,y=g.th,co=sol,p=gpoly)
