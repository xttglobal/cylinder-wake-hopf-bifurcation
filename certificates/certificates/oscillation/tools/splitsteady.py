"""Conditional steady comparisons for the two far residuals of Section 9."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from pathlib import Path

lam,c4,b,T0,t,t0,D1,D0,D4=map(Q,('23.49','1.631','2.06','.06252','.00085',
                                    '.02842','.03','.9','805.6'))
q,ka=Q('.77'),Q('.0044')
L=lam*c4**2*1600
L4=lam*c4*40*D4


def box(D,X,M,ma='2.35e-9',m='1e-8',verbose=False):
    D,X,M,ma,m=map(Q,(D,X,M,ma,m))
    theta=2*M/ka
    C=1/(1-q*(1+theta))
    assert C>0 and 2*M*Q('937.5')<=Q('.02')
    A=C*(ma+M*M/ka)
    E=X+t*(M+m)+t0*A
    B=Q('.00571')*(M+m)+T0*A+Q('6.16e-10')+L*E**2
    Z=D*B+D1*(M+m)+D0*A+q*m+Q('.18')*Q('4.26e-9')+L4*E**2
    # Variations in total inner gradient and the five far rows.
    e=t+t0*C*theta
    d=D1+D0*C*theta
    def matrix(beta,T):
        s=T+T0*C*theta
        return 1-2*beta*L*E, beta*s+e, 2*C*(D*L+L4)*E, 1-C*(D*s+d)
    a,h,j,k=matrix(Q('2.4'),Q('.00794'))
    if verbose:
        print('D, X image, M image, energy, full determinant',
              *map(float,(D,b*B,C*Z,E,a*k-h*j)))
    if not (b*B<X and C*Z<M and E<Q('1e-7') and M*Q('.35')<Q('2e-6')
            and a>0 and k>0 and a*k>h*j):
        return None
    a,h,j,k=matrix(b,Q('.00571'))
    det=a*k-h*j
    assert min(a,h,j,k,det)>0
    A1=(Q('.089')*k+Q('.000035')*Q('.35')*j)/det
    A2=(Q('.089')*h+Q('.000035')*Q('.35')*a)/det
    weights=A1,b*A1+C*D*A2,C*A2
    if verbose:
        print('tau, xi, zeta multipliers',*map(float,weights))
    return weights


def annulus(rows):
    cells=[line.split() for line in rows]
    assert [v[0] for v in cells]==['e%d'%j for j in range(111,127)]
    assert all(v[1]=='r' and v.count('spline')==1 for v in cells)
    assert Q(cells[0][2])*Q('1.000001')<1600 and Q(cells[-1][2])*Q('.999999')>6400
    ma=max(Q(v[v.index('spline')+1]) for v in cells[:-1])*Q('1.000001')
    assert Q('2.3e-9')<ma<Q('2.35e-9')
    return ma


if __name__=='__main__':
    rows=(Path(__file__).resolve().parents[1]/'certificates/annulus.txt').read_text().splitlines()
    annulus(rows)
    for D,X,M in [('20','9.3e-9','5.4e-7'),('24.25','1.33e-8','8.7e-7')]:
        w=box(D,X,M,verbose=True)
        caps=('.091','.466','.014') if D=='20' else ('.092','.697','.021')
        assert w is not None and all(p<Q(r) for p,r in zip(w,caps))
        assert box(D,X,M,ma='1e-8') is None
        assert box('25.2',X,M) is None
    print('CONDITIONAL PASS, enlarged annular residual and D rejected')
