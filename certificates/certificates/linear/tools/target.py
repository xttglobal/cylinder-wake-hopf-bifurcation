"""Two conditional steady comparisons at the common weighted target, see Section 4."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from return_box import box


def change(D, X, M, H, A, *, centered, shift=18, verbose=False):
    # Section 6 §§1,2,5. The same λ-independent caps for both segments.
    if centered:
        h, rho = Q('.0206'), 1100
        assert Q('23.4401') < Q('23.4608')-h and Q('23.4671')+h < Q('23.4899')
        assert h*(rho+Q(1,rho))/2 < 12
    else:
        h, rho = Q('.0249'), 950
        assert Q('23.465')-h == Q('23.4401') and Q('23.465')+h == Q('23.4899')
        assert h*(1+(rho+Q(1,rho))/2) < 12

    def slope(n, mag, a, b):
        e = Q(2*mag, rho**(n+1))
        rem = e/(1-Q(1,rho))
        drem = e*(n+1)**2/h/(1-Q(4,rho))
        if centered:
            assert n%2 and n < 16
            return n*(a+rem)/h + 4*b + drem
        assert n <= 18
        return n*n*(a+rem)/h + (2*n+6)*b + drem

    D0, D1, d, f, m, q, r = map(Q, ('.9','.03','.18','4.26e-9','1e-8','.77','1.01'))
    assert Q('17.85')*Q('23.49')/Q('23.44') < shift
    assert M >= m and D == Q('24.25')
    U = r*M
    ai = D*X/2+D1*(M+m)+D0*A+d*f+Q('23.49')*Q('1.631')*40*Q('805.6')*H**2
    bi = D*X*(shift+2/Q('23.44'))
    inner = slope(13,10**30,r*ai,r*bi)
    outer = slope(11 if centered else 10,10**23,r*q*(m+U+U**2/Q('.0044')),r*q*U*11)
    extra = d*Q('5.17e-9')+q*(Q('1.028e-7')+M*11)
    if verbose:
        print('J' if centered else 'I double prime', 'inner outer restored total',
              *map(float,(inner,outer,extra,inner+outer+extra)))
    return inner+outer+extra


def check(row, centered, *, shift=18, scale=Q(1), verbose=False):
    coeff, full, local = row
    zeta, N, Y = local if centered else full

    def frozen(*args):
        return change(*args, centered=centered, shift=shift, verbose=verbose)

    return box('24.25', *coeff, zeta, verbose=verbose, frozen=frozen,
               limits=(scale*Q(N),scale*Q(Y)))


ROWS = (
    (('.00551','.00360','5.88e-9','4.5e-7','6.6e-9'),
     ('.00230','.000175','.00738'), ('.000284','.0000242','.000964')),
    (('.00337','.00169','3.62e-9','3.12e-7','4.2e-9'),
     ('.00158','.000045','.00355'), ('.000196','.00000684','.000466')),
)


if __name__ == '__main__':
    assert __debug__
    for row in ROWS:
        for centered in (False,True):
            assert check(row, centered, verbose=True)
            assert not check(row, centered, shift=44)
            assert not check(row, centered, scale=Q('.99'))
        coeff, full, local = row
        assert not check((('.00794','.00571',*coeff[2:]),full,local),False)
    print('CONDITIONAL PASS, coarser transport, .99 limits and original source prices rejected')
