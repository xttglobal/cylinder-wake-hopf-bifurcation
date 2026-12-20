"""Rational near estimates for the split of the difference in Section 5."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q


def price(b='2', obs='20', energy='1e-7', X='9e-8', M='5.5e-6', L='50',
          m='1e-8', me='2e-6', rho='3e-9', zeta='.0013', ma=None, verbose=True,
          Ts='.00571', limits=None):
    b, D, H, X, M, L, m, me, rho, zeta = map(Q, (b, obs, energy, X, M, L, m, me, rho, zeta))
    qf, qe, eps, kappa, lam, lo = map(Q, ('.77','.15','.0024','.0044','23.49','23.44'))
    theta = 2*M/kappa
    C = 1/(1-qf*(1+theta))
    assert C>0 and max(M, X, H)>0
    # The physical force and the global energy of the old incident velocity.
    # Optional Section 9 for the old solution only.
    P0, A, E0 = (M, C*(m+M**2/kappa+eps*me), me) if ma is None else (M+m, C*(Q(ma)+M**2/kappa), 0)
    mass = Q('781.25')*(Q('2.89')*(P0+A)+Q('1.24')*E0)
    sup = Q('.35')*(qf*(P0+A)+qe*E0)
    sq = mass*sup
    # Round sqrt upwards in units of 1e-10.
    from math import isqrt
    grad = Q(isqrt(int(sq*10**20))+1,10**10)
    assert grad**2>sq
    ann = Q('1.005')*(P0/80+(qf*A+eps*E0)/40)
    inner = Q('.00008')*P0+Q('.00076')*A+Q('.00000052')*E0
    K = (grad+X+H)/lo+Q('17.85')*(X+max(ann,inner))
    # Hopf derivative test on C, plus the rescaling of the old residual.
    m1, me1, rho1 = Q('1.03e-7')+m/lo, Q('4.01e-9')+me/lo, Q('3.87e-10')+rho/lo
    R = C*(m1+2*eps*me1)
    t, t0, T, T0, d, d0 = map(Q, ('.00085','.02842',Ts,'.06252','.03','.9'))
    tau = t*M*L+t0*R
    xi = K+rho1+T*M*L+T0*R
    dz = d*M*L+d0*R
    e, s, a = t+t0*C*theta, T+T0*C*theta, d+d0*C*theta
    q = 2*lam*Q('1.631')**2*1600*H
    w = 2*lam*Q('1.631')*40*Q('805.6')*H
    j, k, l, n = 1-b*q, b*s+e, C*(D*q+w), 1-C*(D*s+a)
    det = j*n-k*l
    assert min(j,k,l,n,det)>0
    def solve(r, u):
        N, P = (n*r+k*u)/det, (l*r+j*u)/det
        return N, P, Q('.089')*N+Q('.000035')*Q('.35')*P
    r, u = tau+b*xi, C*(D*xi+dz+zeta)
    N, P, score = solve(r,u)
    limit = Q('.000042')
    if verbose:
        print('inputs b D H X M L frozen',*map(float,(b,D,H,X,M,L,zeta)))
        print('mass sup grad ann inner K',*map(float,(mass,sup,grad,ann,inner,K)))
        print('tau xi dz det',*map(float,(tau,xi,dz,det)))
        print('N P score frozen ceiling',*map(float,(N,P,score,zeta+(limit-score)/solve(0,C)[2])))
    if limits is not None:
        inner,outer=map(Q,limits)
        if not (N<inner and Q('.35')*P<outer):
            return False
    return score < limit


if __name__ == '__main__':
    assert price()
    assert price(obs='23.5', X='3.3e-8', M='2.1e-6', me='2e-10')
    assert price(obs='24.25', energy='1.437e-8', X='1.33e-8', M='8.7e-7', ma='2.35e-9', me='1e-8', zeta='.0018')
    assert not price(zeta='.003')
    print('CONDITIONAL PASS, large frozen increment rejected')
