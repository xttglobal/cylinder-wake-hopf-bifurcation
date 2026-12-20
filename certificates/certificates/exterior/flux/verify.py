"""Witness evaluation on fresh nodes. No normal equations or solve. NUMERICAL."""
import numpy as np
from trial import Grid,basis,primitives,incident,R1
def verify(mesh,par,d,q,k,sol,m):
    g=Grid(mesh.xi,mesh.th,m)
    g.flow()
    rows,field,lift,grad=incident(g,d,q,par)
    P,Q=primitives(g.t,g.w)
    B=basis(g.t,0);H=basis(g.t,k);wt=np.kron(g.w,g.w)[None,:,None]
    X=np.repeat(g.t,m)[None,:,None];Y=np.tile(g.t,m)[None,:,None]
    N=g.ny;nr=len(rows)
    sol=sol.reshape((g.nx,N,-1,nr))
    V=len(H[0][0])**2-4; a,b=np.indices((k+1,k+1));midx=((a%k!=0)|(b%k!=0)).ravel()
    upper=np.zeros((2,N,1,nr));energy=np.zeros((nr,nr));res=energy.copy();corr=energy.copy()
    bycol=[]
    error=energy.copy()
    from numpy.polynomial.legendre import legvander
    p=min(m-1,7)
    T=legvander(2*g.t-1,p)
    L=T@np.diag(2*np.arange(p+1)+1)@(T.T*g.w)
    Dproj=np.kron(L,L)
    for i in range(g.nx-1,-1,-1):
        dx,dy=g.hx[i],g.hy[:,None,None]
        def s(A):return A[i*m:i*m+m].reshape(m,N,m,-1).transpose(1,0,2,3).reshape(N,m*m,-1)
        w=2*dx*dy*wt
        e=np.repeat(1/g.r[i*m:(i+1)*m,0],m)[None,:,None]
        c=np.tile(g.C.reshape(N,m),(1,m))[:,:,None]
        t=np.tile(g.S.reshape(N,m),(1,m))[:,:,None]
        coef=sol[i,:,:16]*np.tile([1.,1.,1.,1.,dx,dx,dx,dx],2)[None,:,None]
        coef[:,1::2]*=dy
        def test(a,b):
            return np.kron(B[a],B[b])@coef/dx**a/dy**b
        v,u,vx,vt,ut=[test(a,b) for a,b in [(1,0),(0,1),(2,0),(1,1),(0,2)]]
        A=e*(t*v+c*u);D=e*(-c*v+t*u)
        gradz=[e*(t*vx+c*vt)-A,e*(c*v+t*vt-t*u+c*ut),
               e*(-c*vx+t*vt)-D,e*(t*v-c*vt+c*u+t*ut)]
        gram=lambda a:(a.transpose(0,2,1)@(a*w)).sum(axis=0)
        energy+=sum(gram(a) for a in gradz)
        M=[-v for v in gradz]; a1=-A;a2=-D
        if i*m<field[0].shape[0]:
            a1+=s(field[0]);a2+=s(field[1])
        if i*m<lift[0].shape[0]:
            A+=s(lift[0]);D+=s(lift[1])
            for j in range(4):M[j]-=s(grad[j])
        for j,z in enumerate([A,D]):
            h=16+j*(4+V)
            pot=sol[i,:,h:h+V]
            Jx,Tx,Jy,Ty=np.moveaxis(sol[i,:,h+V:h+V+4],1,0)[:,:,None,:]
            f=s(g.f[j])*a1+s(g.f[2+j])*a2
            error+=gram(2*g.xi[i+1]*(f-Dproj@f))
            F=(w*f).sum(axis=1,keepdims=True)/2
            lower=upper[j]+Tx-Jx+Ty-Jy-F
            delta=((1-X)*lower+X*upper[j])/dy
            corr+=gram(delta)
            upper[j]=lower
            fx=((1-X)*Jx+X*Tx)/dy+delta+(np.kron(H[0],H[1])[:,midx]@pot)/dy
            fy=((1-Y)*Jy+Y*Ty)/dx-(np.kron(H[1],H[0])[:,midx]@pot)/dx
            pick=(dx>g.hy).astype(int)
            fx+=dx*(P[pick]@f);fy+=dy*(Q[pick]@f)
            a=[a1,a2][j]
            M[2*j]+=a*s(g.wind[0])-23.465*c*z/e-fx
            M[2*j+1]+=a*s(g.wind[1])+23.465*t*z/e-fy
        A,B1,D,E=M
        v=gram((c*A-t*B1-t*D-c*E)/2**.5)+gram(t*A+c*B1)+gram(c*D-t*E)
        res+=v;bycol.append(v.diagonal())
    if par==0 and __import__("os").getenv("DIAG"):print("prefix",np.sqrt(corr.diagonal()*.5).round(3),"worst",np.exp(g.xi[:-1])[np.argmax(bycol[::-1],axis=0)].round(2))
    if par==0:return energy/2,res/2
    print('  Hardy projection',np.sqrt(error.diagonal()).round(6))
    print('  prefix correction',np.sqrt(corr.diagonal()).round(5))
    print('  worst r',np.exp(g.xi[:-1])[np.argmax(bycol[::-1],axis=0)].round(2))
    return energy,res
