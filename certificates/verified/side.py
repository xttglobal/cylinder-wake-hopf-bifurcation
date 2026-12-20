"""Exact consequence of the response estimates. From the folder that holds verified/, run
python3 verified/side.py | tee verified/side.log
"""
from fractions import Fraction as Q
from math import isqrt

if not __debug__: raise RuntimeError('assertions required')
def root(x):
    d=10**35
    n=isqrt(x.numerator*d*d//x.denominator)
    assert n*n<=x*d*d<(n+1)**2
    return Q(n,d),Q(n+1,d)
def enclosure(label,a,b,l,h):
    assert Q(l)<a<b<Q(h)
    print(label,l,h,'strict, rational margins in units of 1e-15 at least',
          (a-Q(l))*10**15//1,(Q(h)-b)*10**15//1)
x,y=map(Q,('.01336003','.00066265'))
L,H=root(x*x+y*y)
a=Q('.05024')*x+Q('.167052')*y
b=Q('.167052')*x-Q('.05024')*y
assert a>0 and b>0
u=Q('.4161')+Q('.1161')+Q('16.41')*Q('.0026')+Q('.00628')*Q('.154')+Q('.00821')*Q('4e-7')
r=u+Q('.12')+Q('.042')
i=u+Q('1.36')+Q('.21')
x0,x1=Q('1.74215')-a/L-r,Q('1.74215')-a/H+r
y0,y1=Q('6.2822')+b/H-i,Q('6.2822')+b/L+i
enclosure('X',x0,x1,'.94586','2.42153')
enclosure('Y',y0,y1,'4.30072','8.59240')
eps=Q('.00602')
d=eps*root(x1*x1+y1*y1)[1]
assert d<min(x0,y0)
lo=Q('23.4639607')/((1-eps**2)*H*10**6)
hi=Q('23.4639762')/((1-eps**2)*L*10**6)
v,w=lo*(x0-d),hi*(x1+d)
enclosure('Re F_sigma',v,w,'.0015649494','.0043420920')
enclosure('-Im F_sigma',lo*(y0-d),hi*(y1+d),'.0074500','.0151670')
enclosure('lambda_sigma',v/Q('.09870'),w/Q('.09567'),'.0158556','.0453862')
e=Q('.000282')/Q('.186')
enclosure('energy slope',(Q('1.803')-e)**2/(4*Q('.0453862')),
          (Q('1.804')+e)**2/(4*Q('.0158556')),'17.8762','51.3997')
# Tightening the rounded lower endpoint is essential here.
assert Q('.0015649')/Q('.09870')<Q('.0158556')
