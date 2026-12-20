"""The fifth-line envelope for the explicit exterior of the matched flow."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import math,sys,time
import numpy as np
import gmpy2 as gp
from wakepoly import mag,mp,Profiles
from wakeres import Series,setup,angular,derivs
from polyenv import power_lam
import far

def inner(p,R,verbose=True):
    setup(p,R,5)
    w,d,g,h,x,y,a,_,_=derivs(p)
    hx,ht,s,cm=angular(p,1,1)
    hxx,hxt=angular(p,2,1)[:2]
    one=Series(p,{(0,0):p.one})
    c=one+cm
    L,B=p.lam,p.b
    # The flux potential cancels exactly. t times P_theta, P_x,
    # t times (P_xt-P_t), P_xx-P_x and t² times (P_tt+P_x).
    pt=d*B+ht.shift(1)
    px=x+hx
    A=y*B+hxt.shift(1)-pt
    D=a+hxx-px
    E=g*(B*B)+(px-hxx).shift(2)
    cs=c*c-s.shift(1)*s.shift(1)
    # t r w1, r w2, t r² d1w1, t² r² d2w1, r² d1w2
    U=[c*pt+(s*px).shift(2),s*pt-c*px,cs*A+s*c*(D.shift(2)-E),
       (s*c*A*2).shift(2)+(s*s*D).shift(4)+c*c*E,s*c*A*2-c*c*D-s*s*E]
    # K_j(T) exp(T cos(theta))/t. Bound the real exponential directly
    # about its leading Gaussian, with zero-order error O(t²).
    V=mag(p.v)*5/12
    gap=23.49/48*V**4*p.t**2
    assert np.max(gap)<.002
    Z=p.Z0*power_lam(p,-.5)*p.co(gp.sqrt(gp.const_pi()))
    Z=Series(p,{(0,0):Z},mag(Z)*gap*1.003)
    u=p.ilam*2
    Umax=mag(u)*p.t**2
    assert Umax.max()<1e-5
    K=Z*Series(p,{(0,0):p.one},Umax*.126)
    M=Z*Series(p,{(0,0):p.one},Umax*.376)
    # (K1-K0)/t². Each first-order tail is bounded by its next term.
    delta=Z*Series(p,{(0,0):u*.5},Umax*mag(u)*.188)
    t2=Series(p,{(i-2,k):a for (i,k),a in cm.d.items()},cm.rem/p.t**2)
    e=[K+c*M,s*M,s*s*K*(L*.5)-cs*M,
       -(s*((M+c*K)*(L*.5)+(c*M*2).shift(2))),
       -(s*((t2*K-delta)*(L*.5)+c*M*2))]
    coeff=p.F*p.co(1/(4*gp.const_pi()))
    raw=[]
    for i,(u0,e0) in enumerate(zip(U,e)):
        diff=u0-e0*coeff
        if i==4: diff=diff.shift(1)
        z=diff.rem/p.t
        for (j,k),v in diff.d.items():
            if j==0:
                assert k==0 and mag(v).max()<1e-7,(i,mag(v).max())
                continue
            assert j>1 or k==0
            z=z+mag(v)*p.t**(j-1)*p.l**k
        raw.append(z)
    G=1+2.04*mag(p.v)**2
    nu=np.array([raw[0]*np.sqrt(G),raw[1],np.hypot(raw[2],raw[4])*np.sqrt(G),raw[3]*G])
    rhs=1.1*33.1**2*np.array(far.KW[:4])/(1+1/R)**np.array([.5,1,1.5,1])
    ratios=nu/rhs[:,None]*(1+1e-8)
    if verbose:
        print('wake ratios',ratios.max(1),'at',p.v.m[ratios.argmax(1),0,0,0])
    return ratios.max()

def outer(p,R):
    # Away from the wake |r w| = |H'| and r² |d1 w| = |H''-H'|.
    # With T=1/sqrt(R), t log(R^{-1}/t²) <= 2T/e.
    T=1/math.sqrt(R)
    z=math.log(R)+3.141593
    B=mag(p.A[1,0]).max()
    a,b=mag(p.A[2,0]).max(),mag(p.A[2,1]).max()
    u=T*(max(0,a+(z+1)*b-7)+.736*b)
    d=T*(max(0,2*a+(2*z+3)*b-14)+1.472*b)
    for (j,k),v in p.A.items():
        if j<3: continue
        c=mag(v).max()*T**(j-1)
        r=j/2
        u+=c*(r*z**k+k*z**(k-1))
        d+=c*((r*r+r)*z**k+(2*r+1)*k*z**(k-1)+k*(k-1)*z**(k-2))
    g=T*T+2*23.49
    m=0
    N=192
    for i in range(N):
        theta=gp.const_pi()*(2*i+1)/(2*N)
        val=float(1-gp.cos(theta))+.5*3.141593/N
        ca=float(abs(gp.cos(theta*5/2)))+1.25*3.141593/N
        m=max(m,(T*T+23.49*min(val,2))*(.75*B*min(ca,1)+d))
    lhs=[math.sqrt(g)*(.5*B+u),.5*B+u,math.sqrt(g)*(.75*B+d),m]
    rhs=1.1*33.1**2*np.array(far.KW[:4])/(1+1/R)**np.array([.5,1,1.5,1])
    # Already in the weighted units, including at fixed v as t tends to 0.
    ratios=(np.array(lhs)+1e-7)/rhs*(1+1e-8)
    print('outer harmonic ratios',ratios)
    return ratios.max()

if __name__=='__main__':
    t0=time.time()
    R=int(sys.argv[2]) if len(sys.argv)>2 else 180000
    p=Profiles(sys.argv[1],int(sys.argv[3]) if len(sys.argv)>3 else 8)
    if '--control' in sys.argv: p.A[1,0]=p.A[1,0]*1.1
    v=outer(p,R)
    u=inner(p,R)
    print('elapsed %.2fs'%(time.time()-t0))
    assert max(u,v)<1
