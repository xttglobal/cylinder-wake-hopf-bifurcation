"""A13. Exact endpoint extrapolation and both matrices, retaining the A9 box.
Run python3 -I close_interval.py split_I.txt in this directory.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as F
from runpy import run_path
from sys import argv

split = run_path('close_split.py')
rho = 950
radius = F('1.000001')
gap = F('2e-15')
lo, hi = 2*F(11.72), 2*F(11.745)
half = (hi-lo)/2
y = 1+gap/half
assert 0 < lo-F('23.44') < gap and 0 < F('23.49')-hi < gap
assert (radius+1/radius)/2 >= y
assert half*((F(rho)+F(1,rho))/2+y) < 12

def transfer(price, n=16):
    # Section 5 (1), a common overestimate of B and of b/a.
    t, tn, u, un = 1, y, 0, 1
    for _ in range(1,n):
        t, tn = tn, 2*y*tn-t
        u, un = un, 2*y*un-u
    def error(s):
        z = F(s)/rho
        return 2*10**37*z**(n+1)/(1-z)
    return (price+error(1))*tn+price*F('.18')*half*(y*y-1)*un+error(radius)

def two_class(c,C,K,a,h,j,k,det):
    # Alternative A11 on J. Use the enlarged prices even in the slope test.
    X,M,D,qf = (c[key] for key in ('X','M','D_star','q_f'))
    b=c['b_obs']
    low=F('23.44')
    U0=M+c['m']
    A=C*(c['m_a']+M*M/c['kappa_a'])
    H=F('1.437e-8')
    J=F('781.25')*F('2.89')*(U0+A)
    U=F('.35')*qf*(U0+A)
    # A11 first derivation, increments (1) with its section 4 substitutions.
    Y=max(F('1.005')*(U0/80+qf*A/40),F('.00008')*U0+F('.00076')*A)
    allowed=(F('1.378e-6')-F('17.85')*(X+Y))*low-H-X
    assert allowed>0 and allowed**2>J*U
    print('old correction: K < 1.378e-6')
    global_grad,trace,k0=map(F, ('2.21e-5','2.2e-8','2e-6'))
    assert global_grad>H+X and (global_grad-H-X)**2>J*U
    assert 1+(F('.5085')*F('7.2')/40)**2<F('1.005')**2
    assert trace**2>max(2*H**2,2*F(22,7)/7*(F('1.005')*M/40)**2)
    assert F('43.72')*c['lam']/low<44 and global_grad/low+44*trace<k0

    # Frozen section 7. No variation of the exterior spline on the disc.
    L=11
    scale,delta=map(F,('1.01','.0206'))
    u=scale*M
    assert (c['lam']/low)**2<scale and 2*u*c['GRe']<c['sigma']
    price=D*X/2+c['D1']*U0+c['D0']*A+c['DR']*c['rho_w']
    price+=K*H*H+qf*(c['m']+u+u*u/c['kappa_a'])
    slope=D*X*(44+2/low)+qf*L*u
    real=F('1.343e-6')
    assert scale*(price+delta*slope)<real
    extra=c['DR']*F('5.17e-9')+qf*(F('1.028e-7')+L*M)
    def frozen(n):
        tail=10**58*(delta/12)**(n+1)/(1-delta/12)
        return (real+tail)*n/delta+extra
    zeta=F('.00155')
    assert frozen(23)<zeta<frozen(22)

    # Same cuts for residuals in existence and differences.
    m1=F('1.03e-7')+c['m']/low
    rho1=F('3.87e-10')+c['rho']/low
    f=M*L+m1
    R=C*m1
    xi=k0+rho1+c['T_s']*f+c['T0']*R
    tau=c['t_P']*f+c['t_0']*R
    z=c['D1']*f+c['D0']*R
    def solve(bound):
        r,v=tau+b*xi,C*(D*xi+z+bound)
        return (k*r+h*v)/det,(j*r+a*v)/det
    N,P=solve(zeta)
    print('two classes on J: frozen N P velocity',*map(float,(frozen(23),N,P,F('.35')*P)))
    assert 0<N<F('.000374') and 0<P<F('.02936')
    n,p=solve(F('.003'))
    assert n>F('.0004') and F('.35')*p>F('.015')
    print('REJECT degree 22 and frozen increment .003')

def difference(c):
    # Comparison of whole corrections, A11. Only invertibility is needed here.
    b, M, D = (c[k] for k in ('b_obs','M','D_star'))
    H = F('1.437e-8')
    theta = 2*M/c['kappa_a']
    C = 1/(1-c['q_f']*(1+theta))
    L = c['lam']*c['C4']**2*c['R1']
    K = c['lam']*c['C4']*40*c['D4']
    e = c['t_P']+c['t_0']*C*theta
    s = c['T_s']+c['T0']*C*theta
    d = c['D1']+c['D0']*C*theta
    a, h = 1-2*b*L*H, b*s+e
    j, k = 2*C*(D*L+K)*H, 1-C*(D*s+d)
    det = a*k-h*j
    print('difference diagonals and determinant', *map(float,(a,k,det)))
    assert min(C,a,h,j,k)>0 and det>F('.24')
    two_class(c,C,K,a,h,j,k,det)
    return True

def main():
    assert __debug__ and len(argv)==2
    c, opens = split['read'](argv[1])
    assert split['test'](c)=='pass'
    for key in ('q_f','q_a'):
        c[key] += F('1e-9')
    for key in ('D_star','D1','D0','D4','DR'):
        price = c[key]
        c[key] += F('1e-6')
        print(key, 'increase bounded by', float(transfer(price)-price))
        assert transfer(price) < c[key] < transfer(price,13)
    assert split['test'](c, True)=='pass' and difference(c)
    for key,new,expected in [('q_f','1','far'),('rho','.001','data'),
                             ('m_a','1e-8','image'),('D_star','25.2','image')]:
        result=split['test']({**c,key:F(new)})
        assert result==expected
        print('REJECT',key,new,result)
    print('REJECT degree 13 for common disc bound')
    print('OPEN',opens)
    print('PASS EXACT INEQUALITIES ON I')

if __name__ == '__main__':
    main()
