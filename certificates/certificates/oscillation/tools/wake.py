"""Numerical construction of the exterior wake expansion. Coefficients in t=r^(-1/2)
and l=log r, with y=sqrt(lambda) theta/(2t). All arrays are values at Chebyshev points.
The potential is harmonic on the slit plane. Q is the Bernoulli variable q/t.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import gmpy2 as gp
import numpy as np
import math

mp = gp.mpfr

def solve(A, b):
    """Refine with a double inverse. The collocation residual is measured in mpfr."""
    from scipy.linalg import inv
    approx = inv(np.asarray(A,float),check_finite=False)
    x=np.zeros(len(b),dtype=object)
    scale=abs(b).max()
    if scale==0: return 0*b
    r=b
    for i in range(8):
        x += np.asarray(approx@np.asarray(r,float),object)*mp(1)
        r = b - A@x
        if abs(r).max() < scale*mp(2)**(16-gp.get_context().precision): break
    assert abs(r).max() < scale*mp('1e-34')
    return x

class Grid:
    def __init__(self, n=100, Y=9, prec=190):
        gp.get_context().precision = prec
        self.pi = pi = gp.const_pi()
        self.Y = mp(Y)
        self.n = n
        self.y = y = np.array([self.Y*(1-gp.cos(pi*i/n))/2 for i in range(n+1)])
        w = np.array([mp((-1)**i) for i in range(n+1)])
        w[0] /= 2
        w[-1] /= 2
        I = np.eye(n+1, dtype=int) * mp(1)
        D = (w[None,:]/w[:,None])/(y[:,None]-y[None,:]+I)
        D -= np.diag(D.sum(1))
        self.D = D
        self.D2 = D@D
        self.I = I
        self.B = D.copy()
        self.B[-1] = I[-1]

    def primitive(self, f):
        """Antiderivative zero at Y."""
        b = f.copy()
        b[-1] = mp(0)
        return solve(self.B, b)

def xx(g,j,v):
    """X on the term t^j v(y), X = d/d log r at fixed theta."""
    return (g.y*(g.D@v)-j*v)/2

class Wake:
    def __init__(self,g,lam='23.465',F='-32.992194',A='0',verbose=False,order=3,dip=('-2.707',),intercepts=()):
        self.g=g
        y,D,pi=g.y,g.D,g.pi
        self.lam=lam=mp(lam)
        self.a=a=gp.sqrt(lam)/2
        self.F=F=mp(F)
        self.A=A=mp(A)
        self.W,self.Q,self.P,self.Z={},{},{},{}
        self.gauss=np.array([gp.exp(-v*v) for v in y])
        self.W[0,0]=-F/(2*lam)*np.array([gp.erfc(v) for v in y])
        self.Q[0,0]=lam*a*(D@self.W[0,0])
        self.Z[0,0]=a*a*(g.D2@self.W[0,0])
        self.zero=y*0
        self.verbose=verbose
        self.order=order
        self.pot={0:[F/(2*pi*lam)]}
        self.dip=[mp(v) for v in dip]+[mp(0)]*order
        self.intercepts=[A]+[mp(v) for v in intercepts]+[mp(0)]*order
        self.H={}
        self.potential(0)
        for j in range(1,order+1):
            for k in range((j-1)//2,-1,-1):
                self.step(j,k)
            self.potential(j)
        self.B=self.pot[1][0]
        self.C=self.pot[2][1]
        self.E=self.pot[3]

    def potential(self,j):
        """H_j = Re[ e^{-ij theta/2} u_j A_j(l+i(theta-pi)) ],
        u_j = 1 (odd j), i (even j). H_j(l,0) = -W_j(l,0).
        Add its small-angle expansion to the transport terms of later orders.
        """
        pi=self.g.pi
        if j:
            d=j//2
            A=[mp(0)]*(d+1)
            even=int(j%2==0)
            if even: A[0]=self.dip[j//2-1]
            for k in range(d-even,-1,-1):
                b=-self.W[j,k][0]
                for m in range(k+even+2,d+1,2):
                    b-=A[m]*math.comb(m,k)*(-1)**((m-k)//2)*pi**(m-k)
                A[k+even]=b/((k+1)*pi if even else 1)
            self.pot[j]=A
        else:
            A=[mp(0),self.pot[0][0]]
        # V[k] = coefficient of l^k in u_j A(l-i*pi) at theta=0.
        V=[sum(gp.mpc(0,-pi)**(m-k)*math.comb(m,k)*A[m]
               for m in range(k,len(A)))*(1 if j%2 else gp.mpc(0,1))
           for k in range(len(A))]
        for k in range(j//2+1):
            self.P[j,k]=self.get(self.P,j,k)+self.W[j,k]
        for i in range(self.order+1-j):
            for k,v in enumerate(V):
                if v.real:
                    self.P[j+i,k]=self.get(self.P,j+i,k)+v.real*(self.g.y/self.a)**i/math.factorial(i)
            V=[gp.mpc(0,1)*((k+1)*u-mp(j)*v/2) for k,(v,u) in enumerate(zip(V,V[1:]+[0]))]

    def get(self,V,j,k):
        return V.get((j,k),self.zero)

    def x(self,V,j,k,shift=0):
        return xx(self.g,j+shift,self.get(V,j,k))+(k+1)*self.get(V,j,k+1)

    def x2(self,V,j,k):
        return xx(self.g,j,self.x(V,j,k))+(k+1)*self.x(V,j,k+1)

    def sources(self,j,k):
        """K = Z_j - a² W_j'', H = Q_j - lambda a W_j', S in
        W_j'' + 2y W_j' + 2j W_j - 4 d_l W_j = S.
        """
        g,lam,a=self.g,self.lam,self.a
        D,y,Z,P=g.D,g.y,self.Z,self.P
        K=self.x2(self.W,j-2,k)
        T=K.copy()
        R=K*y/a
        for i in range(2,j+1,2):
            v=self.get(Z,j-i,k)*((-1)**(i//2))*(y/a)**i/math.factorial(i)
            T+=v
            R+=v*y/(a*(i+1))
        for i in range(j):
            for l in range(k+1):
                v=self.get(Z,i,l)
                T+=v*a*(D@self.get(P,j-i-1,k-l))
                R+=v*self.x(P,j-i-1,k-l)
        H=g.primitive((lam*T-self.x(Z,j-2,k,2))/a)
        self.H[j,k]=H
        L=self.x(self.H,j,k,1)-lam*R-a*(D@K)
        return K,H,g.primitive(4*L/(lam*a))

    def step(self,j,k):
        g,lam,a=self.g,self.lam,self.a
        D,y=g.D,g.y
        K,H,S=self.sources(j,k)
        M=g.D2+2*y[:,None]*D+2*j*g.I
        b=S+4*(k+1)*self.get(self.W,j,k+1)
        mat=M.copy()
        mat[0]=g.I[0]
        mat[-1]=g.I[-1]
        b[0]=(b[0]+K[0]/(a*a))/(2*j)
        b[-1]=mp(0)
        if j%2==0:
            # The odd Hermite function e solves M e = 0. Its free coefficient
            # at log degree k+1 enters this equation through the log derivative.
            u=y.copy()
            coeff=mp(1)
            for n in range(1,j-1,2):
                coeff*=mp(2)*(n+1-j)/((n+1)*(n+2))
                u+=coeff*y**(n+2)
            null=u*self.gauss
            c=-4*(k+1)*null
            c[0]=c[-1]=mp(0)
            U=np.column_stack((mat,c))
            U=np.vstack((U,np.r_[D[0],mp(0)]))
            v=solve(U,np.r_[b,self.intercepts[j//2-1] if k==0 else mp(0)])
            w=v[:-1]
            if j==2: self.slope=v[-1]
            dw=v[-1]*null
            for M,f in ((self.W,dw),(self.Q,lam*a*(D@dw)),(self.Z,a*a*(g.D2@dw))):
                M[j,k+1]=self.get(M,j,k+1)+f
        else:
            w=solve(mat,b)
        self.W[j,k]=w
        self.Q[j,k]=lam*a*(D@w)+H
        self.Z[j,k]=a*a*(g.D2@w)+K
        if self.verbose:
            print('j %d k %d W(0) %+.12g W\'(0) %+.9g W\'(Y) %.3g Q\'(0) %.3g Z(0) %.3g'%
                  (j,k,w[0],D[0]@w,D[-1]@w,D[0]@self.Q[j,k],self.Z[j,k][0]))

if __name__=='__main__':
    import sys,time
    t0=time.time()
    g=Grid(*map(int,sys.argv[1:4]))
    w=Wake(g,A='-.564',verbose=True,order=int(sys.argv[4]) if len(sys.argv)>4 else 3)
    for j,v in w.pot.items(): print('H',j,np.array(v,float))
    print('B %.12g theory %.12g C %.12g slope %.12g E %s %.2fs'%
          (w.B,-w.F**2*gp.sqrt(g.pi/2)/(4*g.pi*w.lam**mp('1.5')),w.C,w.slope,np.array(w.E,float),time.time()-t0))
