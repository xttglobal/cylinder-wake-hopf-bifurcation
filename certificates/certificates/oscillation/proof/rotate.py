"""Verified Poincare and off-mesh inputs. Read only completed separation logs."""
from common import *
import fem,cells,closing,sys

def root(x):
    l=Q(mp.isqrt(int(x*2**300)),2**150)
    u=l+Q(1,2**150)
    assert 0<l and l*l<=x<=u*u
    return l,u

def poincare():
    # The cell remainder uses the projection constants MUP (proof/cells.py); certify them exactly (proof/projpoinc.py).
    import projpoinc
    from fractions import Fraction
    assert rat(fem.Cells.MUP[0])<=PI[0]**2
    for m in range(1,5):
        b=projpoinc.bound(m)
        assert b is not None and Fraction(float(fem.Cells.MUP[m]))<=Fraction(b.numerator,b.denominator)
        assert projpoinc.bound(m,control=True) is None
        print('Poincare projection',m,fem.Cells.MUP[m],'certified, control fails')
def envelope(rad):
    r=Q(rad)
    t=Q('23.44')*r/2
    p=root(PI[1]/(2*t))[1]
    p1=p*(1+3/(8*t))
    f=1/(4*PI[0])
    h=Q('23.49')*f/2
    m1=root(1/(trans(mp.exp,Q(1))[0]*t))[1]
    m2=2*m1**2
    F=Q('33.1')
    H=list(map(Q,('.002836','.000545','.004296','.027554','.004296')))
    E=[f*(p+p1+1/t),f*(p1*m1+1/t),h*(p*m2+(p1+1/t)/t),
        h*((p1+p)*m1+2*(p1*m1+1/t)/t)]
    # The common envelope bounds the Euclidean first-derivative row.
    # Use its full length even for one component.
    E.append(E[2]+E[3])
    w=[F*E[i]+Q('1.1')*F**2*H[j]/root(r*(1+r)**(1,2,3,2,3)[j])[0]
          +(7 if j<2 else 14)/r**(2 if j<2 else 3)
       for i,j in zip((0,1,4,3,4,2),(0,1,2,3,2,4))]
    return w

def exterior():
    w=envelope(17000)
    return w[5]+(w[3]+w[4])/2,w[3]+w[4],2*w[0]+w[0]**2+w[1]**2

def shift(k):
    eta,th,c,gl,lm=cells.parameters(k)
    om=k*closing.FREQ
    delta,kap=fem.rates(om,closing.LC,eta,th)
    if k==1:delta=fem.rates(om,closing.LC,eta,1.)[0]
    l,w,a,h,c,g,u=map(rat,(closing.LC,om,eta,delta,c,gl,lm))
    ka=rat(kap)
    d=root(1+h*h)[1]
    q=Q('.03901' if k==1 else '.02501')
    y=Q('.014') if k==1 else Q(0)
    dn=Q('.000382')+Q('.10343')*q+Q('.0012501') if k==1 else Q('.002511')*k
    assert abs(w-Q('8.5561')*k)<Q('1e-12')
    if k>1: assert k*Q('.00251')+abs(w-Q('8.5561')*k)<dn
    theta=Q('.023' if k==1 else '.008')
    dc=Q('66.5')*l*(Q('2e-7')+y*Q('2e-5'))/root(root(8*ka)[0])[0]
    D=q/(l-q)+dc
    W=q*Q('.32')+l*(Q('2e-6')+y*Q('1e-4'))
    M=W+dn/root(ka)[0]
    assert d*D+theta<g
    assert (d if k==1 else h)*dn+d*d*W**2/(4*theta)<u
    d0,d1,d2=exterior()
    N=l*d0+h*l*d1/2+(h*l)**2*(1+d2)/(4*a)+c*ka+u-h*w
    assert N<0
    return N,d,D,M,c-d*dc,kap,delta,om
def finish(k,par):
    z=Path('proof/sep-%d%s.txt'%(k,par)).read_text().splitlines()
    def capture(a):
        row,=[v.split() for v in z if v.startswith(a+' ')]
        return row
    assert not any('SAMPLE' in s for s in z)
    _,K,r,p,_,q,_,B,_,gamma=capture('COMPLETE')
    assert int(K)==k and r==par and int(q)==int(k==1 and par=='e')
    s=capture('cells')
    assert s[1:4]==[K,r,'order'] and 0<=int(s[4])<=4 and s[8]==gamma
    N,d,D,M,c0,ka,de,om=shift(k)
    p0=capture('mesh')
    assert (p0[4],*map(float,p0[10::2]))==(p,ka,de,om)
    assert capture('leaf')[1]==str(int(p0[1])*int(p0[2]))
    g,B=rat(float(gamma)),rat(float(B))
    assert 0<=g<Q('1e-5') and B>0
    sig=Q(('.090' if par=='e' else '.046') if k==1 else
          '.0733' if k==2 else '.20' if k==3 else '.18' if k==4 else '.151' if k<12 else '.091')
    target=(c0-g-d*sig)/(1+((sig+D)/rat(.2))**2+(M/rat(.15))**2) if k<12 else c0-g-d*sig
    print('result',k,par,'sig',float(sig),'upper',up(B),'target floor',-up(-target),'off mesh',up(N))
    assert B<target
    if k>1:
        rr,gg=(196,52) if k==2 else (48,16) if k<12 else (16,13)
        alpha=Q('1.0011')
        assert rat(closing.LC)/Q('23.44')<alpha
        assert k*alpha<rr*rat(ka)*sig and k*alpha**2<gg*gg*rat(ka)*sig**2
        if k==12: assert rat(de)*Q('8.55')>d*sig*rat(ka)/k
    return dict(k=k,par=par,q=int(q),kap=ka,delta=de,a=.2,mass=.15,gamma=float(g),upper=float(B))
def rows():
    return {(k,p):finish(k,p) for k in range(1,13) for p in 'eo'}
if __name__=='__main__':
    poincare()
    print('exterior',*map(up,exterior()))
    for k in range(1,13):assert shift(k)[0]<0
    for name in sys.argv[1:]: finish(int(name[:-1]),name[-1])
    if not sys.argv[1:]:assert len(rows())==24
