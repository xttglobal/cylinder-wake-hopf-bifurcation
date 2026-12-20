"""Rational scalar comparisons for the normalized pencil of Section 14.
The inputs below are thresholds: jetcheck, basecert and separate must pass.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q

H,T=.04,.00125
NU=.00010026+8.55646741j
SLOPE=.0971924+.0353097j
SIGMA=.0625
LC=23.465
FREQ=8.5561

def check(shift=False):
    lc,H0,T0=map(Q,(LC,H,T))
    x,y,u,v=map(Q,(NU.real,NU.imag,SLOPE.real,SLOPE.imag))
    left,right=Q('23.44'),Q('23.49')
    rad=Q('.014')
    hr=max(lc-left,right-lc)
    h=hr+rad
    assert h<Q('.03901')<H0 and hr<Q('.02501')
    assert (h/lc)**3/(1-h/lc)<Q('5.1e-9')
    assert Q('.000025')*(hr/Q('.04'))**2<Q('.000010')
    # The first-frequency comparison uses the rounded centre.
    assert x*x+(y-Q(FREQ))**2<Q('.000382')**2
    assert u*u+v*v<Q('.10343')**2 and T0<Q('.0012501')
    # Bounds on the reference vectors are taken on the full discs.
    b=Q('.060')
    assert Q(SIGMA)**2-Q('.0128')**2-Q('.0054')**2>b*b
    main,other=Q('1.67e-5'),Q('3.7e-7')
    for R,S,E,t in [('4.10e-4','7.60e-4','3.31e-6','.532'),
                    ('2.36e-4','4.57e-4','1.76e-6','.236')]:
        assert other+Q(E)+Q(R)*Q(S)/b<main*Q(t)
    pos,low=Q('.0036'),Q('.98')
    assert (pos+Q('2.36e-4')/b)/(1-pos/low)<Q('.0076')
    # t is now bounded by .532 on the stadium and .236 on the real axis.
    complex_error=(1+h/lc)*T0*Q('.532')
    error=(1+hr/lc)*T0*Q('.236')
    assert complex_error<Q('.000667') and error<Q('.000296')
    def re(l): return l/lc*(x+u*(l-lc))
    def im(l): return l/lc*(y+v*(l-lc))
    assert u>0 and v>0 and (y+v*(2*left-lc))>0
    assert (x+u*(2*left-lc))/lc-complex_error/rad>Q('.049')
    assert re(left)+error<Q('-.00203') and re(right)-error>Q('.00223')
    lo,hi=Q('23.4608'),Q('23.4671')
    if shift: lo=Q('23.465')
    assert left<lo<hi<right and re(lo)+error<0<re(hi)-error, 'crossing bracket'
    assert im(lo)-error>Q('8.5544') and im(hi)+error<Q('8.5577')
    for l in (lo,hi):
        normalized=y+v*(l-lc)
        for k in range(2,13):
            assert abs(k*normalized-Q(k*FREQ))+k*T0*Q('.236')<k*Q('.0011')
    print('CONDITIONAL endpoint, speed, crossing and normalized harmonics PASS')
    print('real radius .000296, velocity .0076, speed >.049, lambda in (23.4608,23.4671), omega in (8.5544,8.5577)')

def local():
    # Frozen g, then differentiate the exact scalar Schur complement.
    k=Q('.186')
    assert Q('66.5')**4 < 92**4*8*k*k
    main,other,b=Q('1.67e-5'),Q('3.7e-7'),Q('.060')
    for R,S,E,t in [('1.49e-4','2.70e-4','7.9e-7','.110'),
                    ('1.21e-4','1.89e-4','3.7e-7','.068')]:
        assert other+Q(E)+Q(R)*Q(S)/b<main*Q(t)
    a,z=Q('.000121')/b,Q('.000189')/b
    inner=Q('.034')+Q('1.27')*a/k+Q('12.7')*z+92*a*z
    outer=Q('1.1e-12')+Q('9e-6')*a/k+Q('3.2e-6')*z+a*z/k
    assert inner<Q('.089') and outer<Q('.000035')
    assert Q('.089')*Q('.0004')+Q('.000035')*Q('.15')<Q('.000042')
    lc,t=Q(LC),Q(T)
    x,y,u,v=map(Q,(NU.real,NU.imag,SLOPE.real,SLOPE.imag))
    left,right=Q('23.44'),Q('23.49')
    Jt=main*(1-Q('.068')/Q('.932'))
    slope=(x+u*(2*left-lc))/lc
    price=(1+Q('.03901')/lc)*t*Q('.110')/Q('.014')+right*t*Q('.000042')/Jt
    assert slope-price>Q('.007')
    err=right/lc*t*Q('.068')
    lo,hi=Q('23.4630'),Q('23.4649')
    assert err<Q('.000086') and (Q('.0036')+a)/(1-Q('.0036')/Q('.98'))<Q('.0057')
    assert lo/lc*(x+u*(lo-lc))+err<0<hi/lc*(x+u*(hi-lc))-err
    assert lo/lc*(y+v*(lo-lc))-err>Q('8.5555')
    assert hi/lc*(y+v*(hi-lc))+err<Q('8.5566')
    print('CONDITIONAL local bounds PASS, speed >.007, lambda in (23.4630,23.4649), omega in (8.5555,8.5566)')

if __name__=='__main__':
    check()
    local()
    try:check(shift=True)
    except AssertionError as e:
        assert str(e)=='crossing bracket'
        print('left endpoint 23.465 rejected as required')
    else:raise ArithmeticError('misplaced bracket passed')
