"""Check the argument-reduction constants and the uniform Horner bounds.
Only integer and rational comparisons, with binary64 literal decoding."""
from fractions import Fraction as F
from math import factorial as fac
from pathlib import Path
from re import findall
from table_exact import circle,P
assert __debug__
u=F(1,2**53)
s=Path('enclosed.h').read_text().split('[[noreturn]]')[0]
ll,lh,lt,*pairs=[F(float.fromhex(v)) for v in findall(r'0x[.0-9a-f]+p[+\-]\d+',s)]
assert len(pairs)==18 and pairs[:2]==[0,0]
pi0,pi1=[F(i,P) for i in circle()]
for n in range(1,9):
    h,t=pairs[2*n:2*n+2]
    step=F(2)**(h.numerator.bit_length()-h.denominator.bit_length()-52)
    for pi in pi0,pi1:
        d=n*pi/2-h
        assert 0<d<step/2 and abs(d-t)<u*d
        assert abs(F(float('0.6366197723675814'))*pi/2-1)<u
ln=sum(F(2,(2*k+1)*3**(2*k+1)) for k in range(80))
for l in ln,ln+F(3,3**161):
    assert abs(ll-l)<u*l and abs(lh+lt-l)<u*F(1,2**38)
    assert abs(l-lh)<F(1,2**38)
    assert abs(F(float('1.4426950408889634'))*l-1)<u
assert all(F(float(n*lh))==n*lh for n in range(-1011,1012))
assert all(int(float(fac(n)))==fac(n) for n in range(21))
print('constants OK, logarithm split, 8 sine/cosine reductions, factorials through 20')

def rho(k):
    return ((1+u)**k-1)/u
def check(name,bound,limit):
    assert bound<limit
    print(name, float(bound),'<',limit,'units')
# Absolute errors in units u. For odd functions divide by the magnitude
# of the residual. One coefficient rounding and at most one addition
# at the last level, then a multiply and addition per outer level.
z=F(201,1000)
at=sum(rho(3+3*k)*z**(2*k)/(2*k+1) for k in range(13))+z**26/(27*(1-z*z)*u)
check('atanh relative, rounded argument',at,4)
z=F(786,1000)
for i in [0,1]:
    n=(20-i)//2
    err=sum(rho(2+i+3*k)*z**(2*k)/fac(2*k+i) for k in range(n+1))
    err+=z**(2*n+2)/(fac(2*n+2+i)*u)
    check(['cos absolute','sin divided by argument'][i],err,4)
z=F(347,1000)
err=sum(rho(2+2*k)*z**k/fac(k) for k in range(15))
err+=F(2)*z**15/(fac(15)*u)
check('exp absolute',err,5)
# Altered low part of pi/2 and degree 19 in place of the atanh series.
assert abs((pi0/2-pairs[2])-pairs[3]*(1+4*u))>u*(pi0/2-pairs[2])
assert F(1,5)**20/(21*u)>4
print('controls rejected')
