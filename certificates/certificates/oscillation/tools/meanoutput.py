"""Rational comparison of the mean pairing with changed output modes."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
from pathlib import Path
from patchbound import sqrt

K = Q('.186')
C = sqrt(sqrt(1/(Q('12.56')*K**2)))
a,b = Q('.00006261'),Q('.00003437')
u,w = Q('.000011407'),Q('.000009283')
assert Q('.00001139')+Q('1.62e-8')<u and Q('.00000927')+Q('1.27e-8')<w
A,Z = Q('1.729'),Q('.470')
T,F,D = Q('.00003157'),Q('.00000351'),Q('.00000580')
M4 = Q('.04793')
tail = Q('.001')
energy=Q('9.643e-7')+Q('9.311e-7')
holder=Q('6.038e-7')+Q('3.470e-7')


def products():
    lines=Path('runs/meanproduct.log').read_text().splitlines()
    [i]=[i for i,s in enumerate(lines) if s.startswith('cells 215004 cpu ')]
    def parse(line):
        val,err,tag,upper=line.split()
        assert tag=='upper' and Q(val)>0 and Q(err)>0
        return sqrt(Q(val)*Q('1.00000000000001')+Q(err)*Q('1.0000001'))
    mp,mz,cz=map(parse,lines[i+1:i+4])
    for x,y in zip((mp,mz,cz),('.011341','.000232','.000255')):
        assert x<Q(y)<2*x
    return mp+tail*Q('.000018'),mz+tail*Q('.000230'),cz+tail*Q('.000230')


def trial(*,a=a,b=b,u=u,w=w,holder=holder):
    mp,mz,cz=products()
    fixed=M4*holder+tail*((a+u)*D/K+(b+w)*F)
    rest=u*sqrt(mz*mz+(cz/K)**2)+w*mp
    last=a*b*(C*M4+tail/K)
    print('mean trial known, remainder, cross',*map(float,(fixed,rest,last)))
    return fixed+rest+last


def coefficients(*,a=a,b=b,u=u,w=w,energy=energy):
    inner=energy+u*(Z+C*Q('.1982'))+w*A+12*a*b
    outer=2*Q('2.32')*T*u+a*D/K+b*F+a*b/K
    print('per inner energy and exterior maximum',float(inner),float(outer))
    return inner,outer


def total():
    x=trial()
    i,o=coefficients()
    y=x+i*Q('.019')+o*Q('.35')*Q('1.85')
    print('output at fixed mean solution',float(y),'double mode control',float(2*y))
    assert i<Q('2.612e-5') and o<Q('1.532e-8')
    assert y<Q('6.730e-7')<2*y
    return y


def room():
    # Units of 1e-6 before the real scaling lambda/|D0|.
    r=Q('.00602')
    mult=r/(1-r)
    # For the real lower bound use the absolute numerator divided by a
    # lower bound on the length of the phase vector.
    b=Q(66265,1336003)
    hyp=sqrt(1+b**2)
    lo=hyp-Q('1e-28')
    assert lo>1 and lo*lo<1+b**2
    R=(Q('.05024')+b*Q('.167052'))/lo
    I=(Q('.167052')-b*Q('.05024'))/lo
    delta=Q('.2275')+Q('.6730')
    x=Q('1.74215')-Q('.12')-R-delta
    y=Q('6.2822')+Q('1.36')+I+delta
    allowance=x-mult*y
    print('R lower, |I| upper, room, phase multiplier',*map(float,(x,y,allowance,mult)))
    assert mult<Q('.006057') and Q('.6104')<allowance<Q('.6105')
    assert (1+mult)*Q('26.12')<Q('26.28')
    assert (1+mult)*Q('.01532')<Q('.01542')
    return allowance


def incident(*,a=a,b=b,u=u):
    # Exterior trace and volume prices per plane H norm, in millionths.
    import portable
    bx,bt,_,_=portable.read()
    hx,ht=Q('.003'),Q('.004')
    R=1600
    for grid,unit,width in [(bx,Q(1),hx),(bt,Q('3.14')/Q(float(bt[-1])),ht)]:
        assert all(unit*(Q(float(y))-Q(float(x)))>width for x,y in zip(grid,grid[1:]))
    assert Q('2.32')**2*K>1
    z=8*T*sqrt(1/(R*ht))
    p=64*F*sqrt(1/(hx*ht))/R
    trace=2*Q('2.32')**2*z*u
    volume=C*C*(a*D+a*b)+C*sqrt(p*F)*b
    price=10**6*Q('1.006057')*(trace+volume)
    print('incident price after rotation, double control',float(price),float(2*price))
    return price


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    total()
    room()
    price=incident()
    assert price<Q('.01668')<Q('.03335')<2*price
