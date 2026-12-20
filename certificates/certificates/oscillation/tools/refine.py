"""Reuse the first even Gram at a larger singular-value cutoff."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from localize import lc,H0,T0,main,rootkap,restrict,bracket,x,y,u,v

gap=Q('.088')


def cutoff(row):
    # The same cells and comparison shifts as in the original test.
    assert row['k']==row['q']==1 and row['par']=='e'
    assert Q(row['upper'])<Q('.160590') and Q(row['gamma'])<Q('.000010')
    d=Q('1.00006')
    assert 1+Q(row['delta'])**2<d*d and Q(row['kap'])>rootkap**2
    assert row['a']==.2 and row['mass']==.15
    h=Q('.03901')
    dc=lc*Q('4.8e-7')*92
    assert 8*Q(row['kap'])*92**4>Q('66.5')**4
    assert Q(.3)-Q('.000010')-d*dc>Q('.2989')
    assert dc+h/(lc-h)<Q('.00271')
    dn=Q('.000382')+Q('.10343')*h+Q('.0012501')
    assert h*Q('.32')+lc*Q('3.4e-6')+dn/rootkap<Q('.0431')
    def threshold(sigma):
        return (Q('.2989')-d*sigma)/(1+((sigma+Q('.00271'))/Q(.2))**2+(Q('.0431')/Q(.15))**2)
    assert threshold(Q('.090'))>Q('.1609')>Q(row['upper'])>threshold(Q('.091'))
    assert Q('.090')**2-Q('.0128')**2-Q('.0054')**2>gap**2


def eleventh(d,real,disc):
    # Jet weights only, no other mode data.
    G,C,Y=map(Q,('1.437e-8','.000334','.00920'))
    assert Q('.35')*Q('8.7e-7')<Q('2e-6') and G<Q('1e-7')
    assert Q('.089')*C+Q('.000035')*Y<Q('.0000301')<Q('.000042')
    def bound(s,t):
        return restrict(d,s,t,G,gap=gap)
    p=bound(real,Q('.068'))[0]
    pd=bound(disc,Q('.110'))[0]
    assert p<Q('.0261') and pd<Q('.0604')
    _,ru,rz=bound(real,p)
    a,f=ru/gap,rz/gap
    inner=Q('.034')+Q('1.27')*a/rootkap+Q('12.7')*f+92*a*f
    outer=Q('1.1e-12')+Q('9e-6')*a/rootkap+Q('3.2e-6')*f+a*f/rootkap
    loss=bound(real,Q(1))[0]/(1-p)
    assert inner<Q('.06034') and outer<Q('.00000684') and loss<Q('.044')
    def error(c):
        fixed=(1+Q('.03901')/lc)*T0*pd/Q('.014')
        return fixed+Q('23.49')*T0*(inner*c+outer*Y)/(main*(1-loss))
    left,right=Q('23.44'),Q('23.49')
    R=(x+u*(2*left-lc))/lc
    I=(y+v*(2*left-lc))/lc
    assert u>0 and v>0 and R-error(C)>Q('.054') and I-error(C)>Q('.357')
    assert R-error(Q('.0004'))<Q('.049')
    rad=right/lc*T0*p
    D=Q('.0036')*p
    assert rad<Q('.000033') and (D+a)/(1-D/Q('.98'))<Q('.0011')
    assert left/lc*(x+u*(left-lc))+rad<Q('-.00229')
    assert right/lc*(x+u*(right-lc))-rad>Q('.00249')
    for j,sign in [(Q('23.4608'),-1),(Q('23.4671'),1)]:
        assert sign*j/lc*(x+u*(j-lc))>Q('.000033')>rad
    l,r,t0=map(Q,('23.463916','23.464021','.00402'))
    assert max(lc-l,r-lc)<H0*Q('.031')
    assert bound(Q('.031'),bound(Q('.106'),Q('.068'))[0])[0]<t0
    _,wl,wr=bracket(l,r,t0)
    assert Q('8.556028')<wl<wr<Q('8.556081')
    print('Eleventh line and three-value derivative, ratios, error and slopes',
          *map(float,(p,pd,error(C),R-error(C),I-error(C))))


def check(d,row):
    cutoff(row)
    real,disc,J=map(Q,('.6251','.9752','.106'))
    width=max(lc-Q('23.44'),Q('23.49')-lc)
    assert width<real*H0 and width+Q('.014')<disc*H0<=Q('.03901')
    assert max(lc-Q('23.4608'),Q('23.4671')-lc)<J*H0
    eleventh(d,real,disc)
    for local in (False,True):
        def bound(s,t,rad=Q(0)):
            if local:
                return restrict(d,s,t,Q('1e-7'),gap=gap)
            return restrict(d,s,t,None,gap=gap,affine=rad)
        if local:
            td,tr,R,V,speed=map(Q,('.110','.068','.000042','.0012','.034'))
            l,r,t0,wl,wr=map(Q,('23.46382','23.46412','.0114','8.55598','8.55613'))
        else:
            td,tr,R,V,speed=map(Q,('.532','.236','.000213','.0031','.060'))
            l,r,t0,wl,wr=map(Q,('23.46216','23.46577','.139','8.55515','8.55695'))
        pd=bound(disc,td,Q('.014'))[0]
        p,ru,rz=bound(real,tr)
        assert pd<td and p<tr
        delta=Q('.0036')*p
        assert p*T0*(1+width/lc)<R and (delta+ru/gap)/(1-delta/Q('.98'))<V
        error=(1+Q('.03901')/lc)*T0*pd/Q('.014')
        if local:
            _,ru,rz=bound(real,p)
            a,z=ru/gap,rz/gap
            inner=Q('.034')+Q('1.27')*a/rootkap+Q('12.7')*z+92*a*z
            outer=Q('1.1e-12')+Q('9e-6')*a/rootkap+Q('3.2e-6')*z+a*z/rootkap
            j=bound(real,Q(1))[0]/(1-p)
            assert j<Q('.053')
            score=Q('.000042')*max(inner/Q('.089'),outer/Q('.000035'))
            error+=Q('23.49')*T0*score/(main*(1-j))
        assert Q('.0969')-error>speed
        assert Q('23.4608')<l<r<Q('23.4671') and bound(J,tr)[0]<t0
        _,lower,upper=bracket(l,r,t0)
        assert wl<lower<upper<wr
        print('Refined', 'local' if local else 'affine', 'ratios and slope error',
              *map(float,(pd,p,error)))


if __name__=='__main__':
    import json,numpy as np
    with open('certificates/separation.txt') as f:
        row=json.loads(f.readline().split(' ',1)[1])
    with np.load('runs/jetC_data.npz') as d:
        check(d,row)
