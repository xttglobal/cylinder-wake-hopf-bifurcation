"""Finite comparisons for the frozen far equation. See REPLAY.md."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import sys
import numpy as np
import shared, wakestore
from splitsteady import L4, q, ka

FLOW = '988432a9b2d23a8209e9886bc8984a57d26dadf65a0c976c75b3a3e7ee820d36'


def dy(x):
    return Q(*x.as_integer_ratio())


def hull(a, scale):
    return sum(scale**k*sum(dy(abs(z)) for z in np.ravel(row))
               for k, row in enumerate(a))


def check(f):
    shared.check(f)
    with np.load(f, allow_pickle=False) as z:
        assert str(z['flow_sha256']) == FLOW
        assert 0 < dy(z['lam'][()])-23 < 1
        bx = list(map(dy, z['bx']))
        assert min(b-a for a,b in zip(bx,bx[1:])) > Q('.04')
        assert bx[-1]-bx[int(z['blend'])] > Q('.5')
        assert int(z['nth']) == 11
        for i in range(int(z['nm'])):
            t = list(map(dy, z['m%d'%i]))
            assert min(b-a for a,b in zip(t,t[1:]))*3/11 > Q('4e-6')
        assert hull(np.max(np.abs(z['C']), axis=1), 13) < 10**10
    C,lc,(s,A,W,_),_ = wakestore.read(f)
    assert Q(1,40) < dy(wakestore.H)
    assert abs(dy(lc)-Q('23.465')) < Q('.00001')
    assert hull(C[:,0], 13) < 57 and hull(s, 520) < 1
    assert max(hull(a, 520) for a in A.values()) < 2*10**9
    assert max(hull(a, 520) for a in W.values()) < 10**10
    assert all(a.shape[1] <= 95 for a in W.values())
    print('FROZEN-HULL', FLOW)


def test(n, D='24.25', wide=False, *, centre=False):
    assert n>0 and (centre or (n%2 and n<=36))
    X,M,H,m,ma,D = map(Q, ('1.33e-8','8.7e-7','1.437e-8','1e-8','2.35e-9',D))
    P = M+m
    A = (ma+M*M/ka)/(1-q*(1+2*M/ka))
    h = Q('.0206')
    assert Q('23.4608')-h >= Q('23.4401') and Q('23.4671')+h <= Q('23.4899')
    r = Q('1.01')
    assert (Q('23.49')/Q('23.44'))**2 < r
    U = r*M
    assert 2*U*Q('937.5') < Q('.02')
    a = D*X/2 + Q('.03')*P + Q('.9')*A
    a += Q('.18')*Q('4.26e-9') + L4*H**2 + q*(m+U+U**2/ka)
    assert Q('23.49')/Q('23.44')*Q('43.72') < 44
    b = D*X*(44+2/Q('23.44'))
    error = 10**80*(h/12)**(n+1)/(1-h/12)
    extra = Q('.18')*Q('5.17e-9')+q*Q('1.028e-7')
    if centre:
        # Section 7, outside w_0 frozen at the real parameter.
        assert not wide
        real = r*(a+h*(b+q*11*U))
        assert real < Q('1.343e-6')
        extra += q*11*M
        tail = 10**58*(h/12)**(n+1)/(1-h/12)
        return (real+tail)*n/h+extra
    if wide:
        h,rad,sine = map(Q,('.0249','11','.468'))
        assert rad+h < 12 and Q('.022')**2 < h*h*(1-sine*sine)
        assert n==33 and Q('8.13')**2 > 2*n
        error = 10**80*(h/rad)**(n+1)/(1-h/rad)
        derror = error*((n+1)/h+1/(rad-h))
        return (r*a+error)*n/(h*sine)+r*b*(Q('8.13')+1/sine)+derror+extra
    zeta = (r*a+error)*n/h + 6*r*b + extra
    print('degree',n,'a,b,tail,upper',*[float(x) for x in (r*a,r*b,error,zeta)])
    return zeta


def centre_check():
    z=test(23,centre=True)
    assert z<Q('.001512')<Q('.0016')<test(22,centre=True)
    print('Bernstein at centre, degree 23',float(z),'degree 22 rejected')


if __name__ == '__main__':
    check(sys.argv[1])
    centre_check()
    assert test(33) < Q('.0016')
    assert test(33,wide=True) < Q('.00268')
    assert test(29) > Q('.0018')
    print('FROZEN scalar PASS, low degree rejected')
