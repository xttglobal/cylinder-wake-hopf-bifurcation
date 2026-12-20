"""External constants in the two mean comparisons, Section 15."""
from fractions import Fraction as Q
import sys
sys.path.insert(0, 'tools')
from meanscalar import root as r
if not __debug__:
    raise RuntimeError('enable assertions')
l,pi,p=map(Q,('23.44','3.14159','3.141593'))
T=1600
F=Q('33.1')
c=F*r(1/(16*pi*l))
d=F/(2*pi*l)
assert d<Q('.225') and c<Q('.965')
a=1+1/(l*T)
k=Q('1.1')*F**2
assert c*(1+a)<Q('1.94') and d+Q(7,T)<Q('.230')
assert k*Q('.002836')<Q('3.42')
assert c*a*Q('.86')*r(1/l)<d
assert d+k*Q('.000545')/40+Q(7,T)<Q('.246')
assert c*a<Q('.966') and d+Q(14,T)<Q('.234')
assert k*Q('.004296')<Q('5.18')
assert F*r(1/(4*pi))*(1+(1+4*a)/(l*T))<Q('9.4')
assert k*Q('.027554')<Q('33.21')
q=Q('3.12e-7')
assert q*Q('781.25')*5<Q('.00122')
assert q*Q('781.25')*Q('7.2')*Q('.5085')<Q('.00090')
assert q*5/40<Q('4.1e-8')
assert Q('1.94')/40+Q('3.65')/T+Q('.00122')/40<Q('.052')
assert Q('.247')/1599<Q('.00016') and Q('.247')**3*2*p/1599<Q('.040')**3
assert 2*r(1/l)<Q('.414') and 2*r(2/l)<Q('.59')
I=r(p/2)
D=Q('.414')*I
B=Q('.59')*p*r(Q(1,2))
A=Q('1.94')*r(D*(1+Q(1,72000)))+Q('.230')*r(p/40)+Q('3.42')*r(B)/40
m0,m2,m4,m6=1,Q(1,4),Q(3,16),Q(15,64)
X=Q('.966')*r(D*(m0+4*m2+4*m4+(m2+4*m4+4*m6)/18000))+Q('.234')*r(p/80)+Q('5.18')*r(B)/40
Y=Q('9.4')*r(D*(m2+m4/18000))+Q('.234')*r(p/(2*40**3))+Q('33.21')*r(B/2)/40
print("slice A B C",*(float(x) for x in (A,X,Y)))
assert A<Q('1.560') and X<Q('1.350') and Y<Q('4.060')
h=Q('.84')
assert (1+Q('.83')*h**4)**2*(1-h**4)>1
assert 1+h+h*h+h**3>Q('3.13')
schur=8*(h+Q('.83')*h**5/5+2*r((1-h)/Q('3.13')))
assert schur<11
assert 22**3>2*p*T
small=Q('.00122')*r(B*20/(4*Q('8.58')))+Q('.26')*Q('4.1e-8')*22
print('Schur and omission',float(schur),float(small))
assert small<Q('.0021')
# Gaussian exterior bounds for both adjoints, using the larger coefficients.
for cap in ('real','imag'):
    a,b,c,f,h,i=map(Q,('.00000881 .0002441 .000328 .000000954 .000000624 .000000382' if cap=='real' else
                     '.00003588 .001174 .01011 .00001069 .000004744 .000001747').split())
    v=a+(b+2*f+3*h+4*i)/T
    g=a+(2*b+6*f+12*h+20*i)/T
    A=Q('3.545')*a
    d=c/T
    z=Q('2.424')
    speed=(v+A/2+Q('1.5')*d)/40+z*(A+d)
    assert speed<Q('.0001' if cap=='real' else '.0004')
    assert 2*g<Q('.0002') and A<Q('.000128') and d<Q('.00000632')
    # Bounds on X, T/sqrt(r), XX, XT/sqrt(r), TT/r with exp(-y^2/2) removed.
    X=A/2+Q('1.7')*d
    U=z*(A+3*d)
    XX=Q('4.95')*d+Q('.85')*A
    XT=z*(Q('6.9')*d+Q('1.5')*A)
    TT=z*z*(2*A+Q('10.8')*d)+(A+Q('3.4')*d)/(4*T)
    strain=2*(XT+U)/40+TT+(2*X+XX)/T
    print(cap,'scaled speed and strain',float(speed),float(strain))
    assert strain<Q('.004')
assert Q('.004')*r(2*r(p**3/l)/40)+Q('.0002')*r(p)/T<Q('.01')
assert k*Q('.002836')*Q('5.2205')*(Q(T,T+1))**3>16
assert 25+(Q('7.2')*Q('.5085'))**2/T<Q('5.01')**2
print('PASS auxiliary mean prices')
