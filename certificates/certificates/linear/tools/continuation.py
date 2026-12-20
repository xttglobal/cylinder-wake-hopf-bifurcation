"""Endpoint comparison on I. Run from the repository root, with assertions."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import hashlib
import sys
from pathlib import Path
from stripbridge import ring, columns, strip_grid, covered, merge, FAR

LO,HI=Q('23.44'),Q('23.49')
K=2*Q(11.72),2*Q(11.745)
D=Q(1600.005)-1600
SMALL=Q('2e-15')
GAP=Q('.0000733')
RHO=950

def compare(bounds,gap,rstar,n,B,slope):
    """Lobatto amplification for real bound 1+slope*distance, plus absolute error."""
    h=(bounds[1]-bounds[0])/2
    assert 0<h<=Q('.025') and h*(RHO+Q(1,RHO))/2+Q('.051')<12
    x=1+gap/h
    assert rstar>1 and (rstar+1/rstar)/2>=x
    # T_n, U_{n-1}
    t,v=Q(1),x
    u,w=Q(0),Q(1)
    for _ in range(n):
        t,v=v,2*x*v-t
        u,w=w,2*x*w-u
    M=h*(x*x-1)*u
    def e(r):
        a=Q(r,RHO)
        return 2*B*a**(n+1)/(1-a)
    return t+slope*M,e(rstar)+t*e(1)

def prices():
    assert 0<K[0]-LO<SMALL and 0<HI-K[1]<SMALL
    assert Q('.005')<D<Q('.005000000001')
    assert 0<K[0]-LO*1600/(1600+D)<GAP
    # R^4 <= 1+.18*distance by MVT, rho bound on the analytic integrands.
    assert 4*HI**3/Q('23.439')**4<Q('.18')
    assert 2*36*8*10**6*3*10**7*2*10**4*10**6/Q('.0025')<10**30
    def far(gap,z,n):
        return compare(K,gap,Q(z),n,10**30,Q('.18'))
    a,e=far(SMALL,'1.000001',14)
    print('binary endpoints',float(a-1),'excess, error',float(e))
    assert a+e<1+Q('1e-9')
    assert sum(far(SMALL,'1.000001',12))>1+Q('1e-9')
    a,e=far(GAP,'1.08',11)
    print('ring dilation',float(a),'factor, error',float(e))
    assert a<Q('1.377') and e<Q('.00002') and a+e/Q('.010')<Q('1.39')
    assert a*Q('.0006')+e<Q('.00085')
    b,f=far(GAP,'1.08',10)
    assert b+f/Q('.010')>Q('1.39')
    print('PASS, degree 12 at binary endpoints and 10 for dilation rejected')

def exterior():
    for f,dig in [('a','8a9e16f12488124ea3678b1a162c4541204e2a6600449011e924611920e4bb7f'),
                  ('b','cea1e73dc8c6e5e9a5bcdb8cadba419c2587804fcf03ce2d4e7c0a8c5a62f3f3')]:
        p=FAR/'far3/runs'/(f+'_ee_ring.txt')
        assert hashlib.sha256(p.read_bytes()).hexdigest()==dig
        iv,bad,n=covered([str(p)],Q('.00059'),None)
        assert not bad and any(x<=1600+D and y>=1601 for x,y in merge(iv))
        print('exterior ring',f,n,'cells, maximum <= .0006 with printing')
    assert Q('1.517')*Q('.00085')<Q('.0024')

def strip():
    r=ring()
    assert columns()<.14
    w=strip_grid(wide=True)
    v,parts=strip_grid(.14,wide=True)
    print('wide strip',*w,'axial',v,*parts)
    assert max(w)<.271 and w[3]<.0062 and v<.088
    assert Q('1.517')*Q('1.39')*Q('.281')+Q('.271')<Q('.92')
    two=Q('1.12')*Q('1.39')*r[2]+Q('.088')
    three=Q('1.517')*Q('1.39')*r[3]+Q('.0062')
    assert two<Q('.34') and three<Q('.028')
    # Radial bounds at the target.  D^.4, .05^.6, angular sine and m growth.
    j=Q('.120113')
    assert j**5>D**2 and Q('.16573')**5>Q('.05')**3
    assert Q('.00731')**2*LO*1600>=2
    assert 1+D/1600<Q('1.000004')
    assert Q('1.000004')/(1-D/20000)<Q('1.00001')
    assert 40*Q('1.00001')/5<Q('8.001')
    h=80*Q('.16573')*Q('8.001')
    assert h<501 and 2500*Q('1.00001')/5<501
    a=j/Q('.4')*Q('5.2205')*Q('1.1')*h/1600
    b=j/Q('.4')*Q('6.4201')*501/40*Q('.00731')
    c=j/Q('.4')*Q('1.1')*80*Q('.16573')*Q('5.2205')/(Q('.5085')*40*Q('7.2'))*40/30
    print('radial 2/0, 3/0, 2/1',float(a),float(b),float(c))
    assert a<Q('.115') and b<Q('.177') and c<Q('.21')
    zero=Q('1.00001')*(r[0]+Q('1e-9'))+Q('.115')*Q('.34')+Q('.177')*Q('.028')
    one=r[1]+Q('1e-9')+Q('.21')*Q('.34')
    print('full rows',*map(float,[zero,one,two,three,two*Q('5.2205')/Q('5.8808')]))
    assert zero<Q('.22') and one<Q('.31') and two>Q('.33')
    print('PASS .34, reduced comparison .33 rejected')

if __name__=='__main__':
    assert __debug__ and len(sys.argv)==1
    prices()
    exterior()
    strip()
