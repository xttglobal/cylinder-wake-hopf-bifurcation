"""Scalar handoff from steady increments to the localized Hopf test."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import splitsteady as ss


TARGET=tuple(map(Q, ('24.25','5.88e-9','4.5e-7','6.6e-9')))


def bounds(zeta, verbose=False, *, improved=False, target=False):
    # Inputs to Section 5 in the linear comparison.
    b, D, M, X, H = map(Q, ('2','24.25','8.7e-7','1.33e-8','1.437e-8'))
    L,K,m,ma,low = map(Q, ('11','1.378e-6','1e-8','2.35e-9','23.44'))
    if target:
        improved=True
        D,X,M,H=TARGET
    elif improved:
        D,X,H = map(Q, ('34','9.1e-9','1.02e-8'))
    theta = 2*M/ss.ka
    C = 1/(1-ss.q*(1+theta))
    A = C*(ma+M*M/ss.ka)
    assert C>0
    if not improved:
        assert ss.box(D,X,M,ma,m)
    assert X+ss.t*(M+m)+ss.t0*A < H < Q('1.5e-8')
    assert Q('.35')*M < Q('2e-6')
    # v and u differences at two parameters, keeping m_e=m for this step.
    eps = Q('.0024')
    R = C*(Q('1.03e-7')+m/low+2*eps*(Q('4.01e-9')+m/low))
    T = Q('.00360' if improved else '.00571')
    if improved:
        # Near Section 11 §3, with H substituted for the energy.
        B = T*(M+m)+ss.T0*A+Q('6.16e-10')+ss.L*H**2
        Z = D*B+ss.D1*(M+m)+ss.D0*A+ss.q*m+Q('.18')*Q('4.26e-9')+ss.L4*H**2
        assert b*B<X and C*Z<M and 2*M*Q('937.5')<Q('.02')
    tau = ss.t*M*L+ss.t0*R
    xi = K+Q('3.87e-10')+Q('6.16e-10')/low+T*M*L+ss.T0*R
    z = ss.D1*M*L+ss.D0*R
    e,s,d = ss.t+ss.t0*C*theta, T+ss.T0*C*theta, ss.D1+ss.D0*C*theta
    a,h,j,k = 1-2*b*ss.L*H, b*s+e, 2*C*(D*ss.L+ss.L4)*H, 1-C*(D*s+d)
    det = a*k-h*j
    assert min(a,h,j,k)>0 and det>Q('.477' if target else '.241')
    if improved:
        ds = Q('.00551')-T
        assert k>C*D*ds
        assert a*(k-C*D*ds)-(h+b*ds)*j>Q('.275' if target else '.025')
    r,u = tau+b*xi, C*(D*xi+z+Q(zeta))
    N,P = (k*r+h*u)/det, (j*r+a*u)/det
    Y = Q('.35')*P
    score = Q('.089')*N+Q('.000035')*Y
    if verbose:
        print('tau xi z det N P Y score',*map(float,(tau,xi,z,det,N,P,Y,score)))
    return N,Y,score


def slopes(zeta, verbose=False):
    N,Y,score = bounds(zeta, verbose)
    P = Y/Q('.35')
    return N < Q('.000374') and P < Q('.02936') and Y < Q('.015') and score < Q('.000042')


if __name__ == '__main__':
    assert slopes('.0016',True)
    assert not slopes('.0021',True)
    print('Conditional derivative PASS, larger frozen variation rejected')
