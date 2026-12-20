"""Rational restriction of the verified trial bounds. See Section 14."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from math import isqrt
from closing import LC, H, T, NU, SLOPE
from jetcheck import orders, stresses

lc,H0,T0=map(Q,(LC,H,T))
x,y,u,v=map(Q,(NU.real,NU.imag,SLOPE.real,SLOPE.imag))
b,rootkap,main=map(Q,('.060','.186','.0000167'))

def modulus(z):
    # Upper bound for a stored complex number, rounded up at 20 places.
    a=Q(float(z.real))**2+Q(float(z.imag))**2
    return Q(isqrt(int(a*10**40))+1,10**20)

def restrict(d,s,t,G,*,gap=b,affine=None,adjoint_pair=False):
    assert 0<s<=1 and 0<t<=1 and gap>0
    if affine is None:
        assert 0<=G<=Q('1e-7')
    else:
        assert G is None and 0<=affine<=Q('.014')
    up=Q('1.0000001')
    w=[Q(float(a))*up for a in d['weights']]
    rr,dr,vv,dv=[[[Q(float(a)) for a in row] for row in d[k]]
                  for k in ('rr','dr','vv','dv')]
    def mon(pair):
        return s**pair[0]*t**pair[1]
    poly=Q(0)
    k=int(adjoint_pair)
    pairing=d['B' if adjoint_pair else 'P']
    for i,I in enumerate(stresses):
        for j,J in enumerate(orders):
            err=(rr[k][i]*dv[1-k][j]+dr[k][i]*(vv[1-k][j]+dv[1-k][j])
                 +Q('1e-8')*rr[k][i]*vv[1-k][j])*up+Q('1e-135')
            coeff=0 if (i,j) in ((0,2),(2,0)) else modulus(pairing[i,j])
            poly+=(coeff+err)*mon(I)*mon(J)
    r,z=[sum((rr[i][j]+dr[i][j])*mon(I)*up for j,I in enumerate(stresses))
         for i in range(2)]
    U,Z=[sum((vv[i][j]+dv[i][j])*mon(J)*up for j,J in enumerate(orders))
         for i in range(2)]
    h=s*H0
    assert h<=Q('.03901')
    nonlin=Q('.000025')*(h/Q('.04'))**2
    tail=(h/lc)**3/(1-h/lc)
    if affine is None:
        ec,eo=lc*G,lc*Q('2e-6')
        du,dz,ds=eo*w[6],eo*w[7],eo*w[8]
    else:
        ec=lc*(Q('2e-7')+affine*Q('2e-5'))
        ey=lc*(Q('2e-6')+affine*Q('1e-4'))
        du,dz,ds=ey*w[4],ey*Z,ey*w[3]
    r+=ec*w[0]+du+nonlin*w[4]+tail*U
    z+=(ec*w[1]+dz+nonlin*Z)/rootkap+tail*Z
    flow=ec*w[2]+ds+nonlin*w[3]+tail*U*Z
    return (poly+flow+r*z/gap)/main,r,z

def price(d,s,G,C,Y):
    t=Q('.068')
    new,r,z=restrict(d,s,t,G)
    a,f=r/b,z/b
    inner=Q('.034')+Q('1.27')*a/rootkap+Q('12.7')*f+92*a*f
    outer=Q('1.1e-12')+Q('9e-6')*a/rootkap+Q('3.2e-6')*f+a*f/rootkap
    speed=(x+u*(2*Q('23.44')-lc))/lc-(1+Q('.03901')/lc)*T0*Q('.110')/Q('.014')
    speed-=Q('23.49')*T0*(inner*C+outer*Y)/(main*(1-t/(1-t)))
    return new,speed

def bracket(l,r,t):
    assert l<r
    def ref(L):
        return (x+u*(L-lc))*L/lc
    rad=r/lc*T0*t
    assert ref(l)<-rad and ref(r)>rad,'bracket'
    return rad,(y+v*(l-lc))*l/lc-rad,(y+v*(r-lc))*r/lc+rad

def check(d):
    # Requires jetcheck.full(d) and the local hypotheses of Section 14.
    l0,r0=Q('23.4608'),Q('23.4671')
    s=Q('.106')
    assert max(lc-l0,r0-lc)<s*H0
    G,C,Y=map(Q,('1.5e-8','.0004','.015'))
    t,speed=price(d,s,G,C,Y)
    assert t<Q('.0065') and speed>Q('.042')
    _,r,_=restrict(d,s,Q('.0065'),G)
    delta=Q('.0036')*Q('.0065')
    assert (delta+r/b)/(1-delta/Q('.98'))<Q('.00085')
    assert r0/lc*T0*Q('.0065')<Q('.0000082')
    left,right=Q('23.463897'),Q('23.464040')
    assert l0<left<right<r0 and max(lc-left,right-lc)<Q('.031')*H0
    t0,_,_=restrict(d,Q('.031'),Q('.0065'),G)
    assert t0<Q('.0055')
    rad,wl,wr=bracket(left,right,Q('.0055'))
    assert rad<Q('.00000688') and Q('8.556019')<wl<wr<Q('8.556091')
    try: bracket(Q('23.46392'),Q('23.46402'),Q('.0055'))
    except AssertionError as e: assert str(e)=='bracket'
    else: raise ArithmeticError('too narrow bracket accepted')
    print('Localized bounds on J and smaller interval',float(t),float(t0),
          'speed lower bound',float(speed),'narrow bracket rejected')
