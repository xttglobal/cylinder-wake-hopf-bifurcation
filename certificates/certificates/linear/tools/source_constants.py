"""Small inequalities used by the source integrals (Section 11 of the paper)."""
import gmpy2 as g
from fractions import Fraction as F
from math import factorial as fact
if not __debug__: raise SystemExit("Replay requires assertions enabled")
with g.context(precision=192):
    lo,hi=[],[]
    for direction,answers in [(g.RoundDown,lo),(g.RoundUp,hi)]:
        with g.context(precision=192,round=direction):
            answers.extend(F(*v.as_integer_ratio()) for v in
                        (g.const_pi(),g.log(g.mpfr(2)),g.const_euler()))
    for name,l,h,v in zip(['pi','log 2','Euler'],lo,hi,
                    [3.14159265358979323846,.69314718055994530942,.57721566490153286]):
        err=max(abs(l-F(v)),abs(h-F(v)))
        print(name,'binary64 error at most',float(err))
        assert err<F('2e-16')
    pi=lo[0]
    assert hi[0]<F(3.1415926535897936)<pi+F('1e-15')
    assert hi[0]*495<7*F('14.905')**2
    assert 1<32*pi*F('11.72')*F('.0292')**2
    assert 1<32*pi*F('.09974')**2
    assert 80**5*F('.05')**3<F('13.2579')**5
    for j,k in [(4,24),(130,36),(258,48)]:
        with g.context(precision=192,round=g.RoundUp):
            t=g.mpfr(j)/64
            err=g.exp(t)*t**k/fact(k)
        print(j,k,'Taylor error at most',float(err))
        assert F(*err.as_integer_ratio())<F('3e-30')
print('PASS')
