"""Authenticate the barrier and rectangle records, then check their union.
Run after verify_flux.py and gather_charts.py, from exterior/flux.
"""
from fractions import Fraction as Q
from pathlib import Path
import os
import sys
import cover
import verify_flux
from link_inputs import sha

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
proof = Path('proof')


def binary(s):
    return Q(float(s))


def charts(name):
    lines = (proof / name).read_text().splitlines()
    assert len(lines) > 0
    knots = {}
    for line in lines:
        words = line.split()
        assert words[0] == 'BOUND' and len(words) == 11
        a,h,d,k = map(binary,words[1:5])
        assert 0<=a and Q('1e-5')<=h and a+h<Q('.05')
        assert Q('1e-4')<=d<=4800 and k in range(4)
        assert all(Q('1e-25')<binary(v)<10000 for v in words[5:])
        knots.setdefault(int(k), set()).add(d)
    if name != 'circles_a.txt':
        counts = {0:3, 1:3, 2:84, 3:42} if name=='prices_a.txt' else {1:3, 2:84}
        assert {k:len(d) for k,d in knots.items()} == counts
        for k in counts:
            x = sorted(knots[k])
            assert Q('.001')<x[0] and x[-1]<400
            assert all(b>Q('1.15')*a for a,b in zip(x,x[1:]))
    print(name,len(lines),sha(str(proof / name)))
    return len(lines)


def circles(*, archive=False):
    assert charts('circles_a.txt') == 110
    lines = verify_flux.check('compare_a.log',
        verify_flux.serial | verify_flux.direct |
        {'exterior.inc', 'transport.cpp', 'barrier.cpp', 'prices.h',
         'propagation.txt', 'proof/circles_a.txt'}, archive=archive)
    begin = []
    n = 0
    for line in Path('propagation.txt').read_text().splitlines():
        w = line.split()
        if w[0] == 'BEGIN':
            assert n == 0
            R,T,k,q,n = map(binary,w[1:])
            assert 0<n<500 and n.denominator==1
            begin.append((R,T,k))
        else:
            kind,x,y,c=map(binary,w)
            assert kind in (0,2) and Q('1e-8')<c<10**6 and n>0
            if kind==2:
                assert x*x+y*y < (R-93)**2
            n -= 1
    assert n == 0 and len(begin)==10
    passed = []
    for line in lines:
        w = line.split()
        if w[:1]==['COVER']:
            assert w[3]=='k' and w[5]=='edge' and w[7]=='region'
            assert 0<Q(w[6])<1 and 0<Q(w[8])<20
            passed.append(tuple(map(Q,(w[1],w[2],w[4]))))
    assert passed == begin
    assert any(l.startswith('END OK 10 passed 0 failed ') for l in lines)
    assert lines[-1]=='CONTROL REJECTED' and lines[-2].startswith('END NOT-OK 0 passed 1 failed ')
    assert 'high moments 268.6198 control 250 rejected' in lines
    print('all 10 shifted barriers, distance >93, high moments <269')


def central():
    lines = verify_flux.check('central_a.log',
        verify_flux.serial | {'offwake.cpp','central.sh','integrate.cpp','interpolate.cpp',
        'prices.h','ring_tables.py','rings.py','wake.sh'} |
        {'proof/'+g+'_a.log' for g in ('inside','side','across','anchor')})
    for name,n in zip(('inside','flanks','across','anchor'),(756,882,576,12)):
        assert lines.count(f'{name} records {n}') == 1
    for name in ('prices_a.txt', 'long_a.txt'):
        count=charts(name)
        assert lines.count(f'proof/{name} {count} '+sha('proof/'+name)) == 1
    os.environ['FLUX_PROOF'] = 'proof'
    cover.main('a',proof / 'central_a.log')


if __name__=='__main__':
    circles()
    if sys.argv[1:]==[]:
        central()
    else:
        assert sys.argv[1:]==['circles']
