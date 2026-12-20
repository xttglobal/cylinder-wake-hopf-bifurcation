"""Rational checks for the tail beyond the last circle (Section 12 of the paper). Decimal output is diagnostic only."""
from fractions import Fraction as F
from math import isqrt
import sys
sys.path.insert(0, '../far3')
from table_exact import PI, P
assert __debug__
def vec(s):
    return list(map(F, s.split()))
def root(x, n=2):
    """Round up, in units 10^-15."""
    assert x >= 0
    scale = 10**15
    y = int(x * scale**n)
    if n == 2:
        h = isqrt(y)+1
    else:
        h = 1 << ((y.bit_length()+n-1)//n)
        l = 0
        while l+1 < h:
            t = (l+h)//2
            if t**n > y:
                h = t
            else:
                l = t
    assert h**n > y
    return F(h, scale)
def exp_poly(x, n=28):
    s = F(1)
    for k in range(n, 0, -1):
        s = 1 + x*s/k
    return s
def check(name, actual, caps):
    assert len(actual)==len(caps)
    for j,(x,c) in enumerate(zip(actual,caps)):
        assert isinstance(x,(int,F)) and x<c, (name,j,float(x),float(c))
    print(name, ' '.join('%.10g'%x for x in actual), '<', ' '.join(str(float(x)) for x in caps))
lo, hi = F('3.14159'), F('3.14160')
assert lo*P < PI[0] < PI[1] < hi*P
k, lam, alpha = F('11.72'), F('23.49'), vec('1 .5085 5.2205 6.4201 5.8808')
def kernel(s, n, cost):
    # Entries 11,12,22 and derivatives d1(11,12,22),d2(11).
    t = k*s
    u = 1/(2*t)
    h,b,f = root(hi/(2*k)),root(hi),1/(4*lo)
    v = root(1/s)
    def cell(a,q,cap):
        e = 1/exp_poly(a)
        r, H = root(q),root(1+2*q)
        L = 1+2*q
        wake = [h*(2+u)*H, b*(1+u)*r/k, h*v*(F(1,2)+(1+u)*q)/k,
                h*H*(1+u+2*q), b*v*H*r*(F(5,2)+2*u+q)/k,
                h*H*(2+u+q*q/t), b*r*L*(2+u+2*(1+u)/t)]
        U, V, X = 1/k, root(1/s+2*lam)/k, (1/s+2*lam)/k
        g = F(1)
        if cap:
            V, X = min(V,H*v/k), min(X,L/t)
            g = min(g,root(2*q/t))
        pot = [V,g*U,U,V,min(1,2*g)*V,V,min(1,2*g)*X]
        columns = [f*(e*x+y) for x,y in zip(wake,pot)]
        # On the last cone the two potential coefficients are a unit vector.
        AB = root(columns[3]**2+columns[4]**2) if cap else f*(V+e*root(wake[3]**2+wake[4]**2))
        return columns + [AB]
    vs = [cell(F(40*i*i,n*n),F(40*(i+1)**2,n*n),True) for i in range(n)]
    assert 1/exp_poly(F(40))<F(1,10**14)
    vs.append(cell(F(40),F(40),False))
    vm = [max(c) for c in zip(*vs)]
    # Initial units s^(-a) S^(-b). Convert to (1+s)^(-a) only for s>=1600.
    a,d,l,A,B,C,D,AB = vm
    H = root(1/s+2*lam)
    m = [max(a,d*H),max(d,l),root(B*B+max(A,C)**2),max(D,A*H),max(A,B)]
    c1 = [a,d,AB,D,A]
    if s==1600:
        for j in range(5):
            factor = root(1+1/s)**[1,2,3,2,3][j]
            m[j] *= factor
            c1[j] *= factor
    check('both columns, s>='+str(s), [x/y for x,y in zip(m,alpha)], [cost]*5)
    return c1
kernel(F(1,2),400,F('.25'))
col = vec('.0595 .006796 .0585 .326 .0585')
check('first column', kernel(F(1600),800,F('.065')), col)
# Small disc, t<=5.873
assert 2*root(hi*3)+4+12<23
assert root(F(2))*23/(4*lo*min(alpha[2:]))<F('.5')
assert (1/k+1)/(4*lo*min(alpha[:2]))<F('.5')

R,Re,f0 = 1600, 5000000, F('33.1')
c = vec('.002836 .000545 .004296 .027554 .004296')
w = vec('2.32 .256 2.406 12.967 2.419')
H = root(F(47))
dip = [7*H, 7, 14*H, 14*47,14*H]
assert root(1+F(1,R))**3<F('1.001')
check('w / W', [f0*a+F('1.1')*f0*f0*b/40+F('1.001')*d/R+F('.02')*al
                  for a,b,d,al in zip(col,c,dip,alpha)], w)
coef = [114,354,570,39,243]
check('source', [lam*x for x in (2*w[2], alpha[1]*(w[3]+H*w[4]), 2*w[0]*alpha[2],
                                 w[1]*alpha[3], H*w[1]*alpha[4])], coef)
assert sum(x*y for x,y in zip(coef,vec('1 1.2 1.1 1 1.1')))<1500
for j,r,h,price in [(0,6400,5,'.0085'),(1,1601,F('7.2'),'.00448'),(1,6400,F('1.2'),'.0134')]:
    assert F('1.1')*f0*f0*c[j] > F(price)*alpha[j]*h*root(F(r))
assert 4**10<102**3 and 5*root(F(121600))<root(F(Re))
assert Re*F('1.2')/6400==F('937.5') and 121600*F('7.2')/6400<937
assert 25*F(1,1600) < F(Re,6400**2)
assert F(Re,6400**2)+(alpha[1]*F('7.2')/1600)**2<F('.35')**2
print('conv elementary comparisons OK')

# Transverse moment on 1600<p<=Re
A = F('.92')
assert 2*hi*root(1/(4*k))<A
assert 80*root(F('.05')**3,5)/F('.4')<F('33.16')
assert F('4.8')*root(F(1,100**3),10)<F('1.21')
ms = vec('.0025 .044 .052 .082 .206')
total = []
for a,b,h1,cp,m in zip([0,1,100,1000,4800],[1,100,1000,4800,121000],
                         vec('7.2 4.8 1.21 1.2 1.2'),[133000,23800,3400,2410,2060],ms):
    hp = F('33.16') if not a else F('4.5') if a==1 else F(1)
    q = root(F(1,a**3),10) if a else F('2.5')
    h = 114*F(4,3)+354*h1+(F('1.1')*813+39)*hp*(1+F(40,15)*root(F(1,max(a,1))))+6500*q
    assert h < cp
    v = A*6400*cp*(b-a)/Re*root(F(1,(1600+a)**3)) if a<4800 else A*cp*2*(root(F(122600))-80)/Re
    total.append(v)
check('mass',total,ms)
assert sum(ms)<F('.4') and 1500*2*A*root(F(1,Re))<F('1.24')
L = 10**11-Re
assert (F('.4')*lam*122600**2+1500*hi*Re)/(2*L)<F('.83')
assert (1+F(Re,L))**3<F('1.001')**2 and 1/(1-F(Re,2*L))<F('1.001')
assert F('1.001')*(F('1.001')*root(F('1.65'))+root(F('.83')))**2<F('4.86')
assert F('.08')*F('4.86')+F('.15')<F('.55')
print('shifted inner contribution OK')

# Four outer-source regions, monotone estimates for r>=10^15
r = 10**15
v = root(F(1,r))
assert exp_poly(F(35),100)>r and exp_poly(F(18),70)>r//(8*Re)
assert exp_poly(F(21),70)>16*root(F(r))
assert F(8,7)**3<F('1.223')**2
assert 1+F(1,14)+F(1,2*14**2)/(1-F(1,42))<F('1.075')
assert 1+F(1,6)+F(1,72)/(1-F(1,18))<F('1.19')
assert 2*1500*A*root(F(1,Re))<F('1.112')**2
assert 1500*F(8,7)*hi*root(F('2.25')/(2*k))*2*19*v<F('.045')**2
C = F('.065')*1500
T = F('.065')*F('1.223')*(F('1.075')*F('1.112')+F('.045'))**2
B = 8*C*(2*2*A*root(F(8))+64*A*F(2,3)*root(F(27))+F(9,4)*2*A)*v
assert (1+F(1,r))**3*F(4,3)**4<F('1.78')**2
D = F('1.78')*C*v*(F('1.65')*A*21*35+F('5.45')*A*35+4*2*hi*root(3/(2*k))*36)
assert (1+F(1,r))**3/(1-F(1600,r))**4<F('1.001')**2
U = F('1.001')*1500*v*(F('.25')*2*hi*80+F('.5')*25*hi)
check('outer regions', [T,B,D,U,T+B+D+U], vec('.123 .0054 .009 .008 .15'))
assert T+B+D+U>F('.14')
print('control .14 rejected')
