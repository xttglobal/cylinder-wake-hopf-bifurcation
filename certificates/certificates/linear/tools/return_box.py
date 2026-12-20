"""Conditional steady and derivative comparisons for Section 11."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from increments import price


def box(D='34', T='.00551', Ts='.00360', X='9.1e-9', M='8.7e-7', H='1.02e-8',
        zeta='.0016', verbose=True, *, limits=None, frozen=None):
    D,T,Ts,X,M,H,zeta = map(Q,(D,T,Ts,X,M,H,zeta))
    b = 2
    q,kappa,lam,C4 = map(Q,('.77','.0044','23.49','1.631'))
    m,ma,rho,rhow = map(Q,('1e-8','2.35e-9','6.16e-10','4.26e-9'))
    T0,t,t0,d,d0 = map(Q,('.06252','.00085','.02842','.03','.9'))
    assert 0 < Ts <= T and 2*M*Q('937.5') < Q('.02')
    theta = 2*M/kappa
    C = 1/(1-q*(1+theta))
    assert C > 0
    P,A = M+m,C*(ma+M**2/kappa)
    L,K = lam*C4**2*1600,lam*C4*40*Q('805.6')
    E = X+t*P+t0*A
    image = E
    if limits is not None:
        E = H
    B = Ts*P+T0*A+rho+L*E**2
    Z = C*(D*B+d*P+d0*A+q*m+Q('.18')*rhow+K*E**2)
    e,s,a = t+t0*C*theta,T+T0*C*theta,d+d0*C*theta
    j,k,l,n = 1-2*b*L*E,b*s+e,2*C*(D*L+K)*E,1-C*(D*s+a)
    det = j*n-k*l
    if verbose:
        print('D, image X M, energy, full determinant',*map(float,(D,b*B,Z,image,det)))
    if not (b*B<X and Z<M and image<H<=Q('1e-7') and M*Q('.35')<Q('2e-6')
            and min(j,k,l,n,det)>0):
        return False
    # Dominate every term of the frozen comparison on C by the old box.
    assert X <= Q('1.33e-8') and D*X <= Q('24.25')*Q('1.33e-8')
    assert H <= Q('1.437e-8') and M <= Q('8.7e-7')
    if frozen is None:
        assert zeta >= Q('.0016')
    else:
        assert limits is not None
        if not frozen(D, X, M, H, A) < zeta:
            return False
    if limits is not None:
        assert D*X <= 34*Q('9.1e-9') and H <= Q('1.02e-8') and X <= Q('9.1e-9')
    return price(obs=D, energy=H, X=X, M=M, L='11', m=m, me=m, rho=rho,
                 zeta=zeta, ma=ma, Ts=Ts, verbose=verbose, limits=limits)


def wake(D='55',T='.00337',zeta='.00485',limits=('.000227','.01743')):
    return box(D,T,'.00169','5.62e-9','8.7e-7','6.7e-9',zeta,limits=limits)


if __name__ == '__main__':
    assert __debug__
    import sys
    if sys.argv[1:]==['--boxes']:
        assert wake()
        assert wake(zeta='.0016',limits=('.000079','.006'))
        assert not wake(D='56')
        assert not wake(T='.00551')
        assert not wake(limits=('.00022','.01743'))
        print('CONDITIONAL PASS at D=55, D=56, old T and small inner slope rejected')
        sys.exit(0)
    assert len(sys.argv)==1
    assert box()
    assert not box(D='35')
    assert not box(T='.00794')
    assert not box(zeta='.004')
    print('CONDITIONAL PASS at D=34, large D, old T and large frozen increment rejected')
