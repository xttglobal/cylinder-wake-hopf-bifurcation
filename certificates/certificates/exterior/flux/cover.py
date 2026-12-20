"""Join the closed radial and angular intervals of assembly A10.

Run from tools/flux, python3 -I cover.py a ../runs/central_a.log
Input is the output of the indicated workers, not decimal radii from
the notes. Controls remove the first pair interval and the second
comparison interval for the transverse derivative.
"""
from fractions import Fraction as Q
from pathlib import Path
import re
import os
import sys

def binary(s):
    return Q.from_float(float(s))

def ends(z):
    a,b=map(binary,z.strip('[]').split(','))
    assert 0<=a<b
    return a,b

def log(name):
    if os.environ.get('FLUX_PROOF') and name=='exterior_direct.log':
        name='off-27.txt'
    return (Path(os.environ.get('FLUX_PROOF', '../runs'))/name).read_text().splitlines()

# Angles are in units of 1/137. The small, simple decimal endpoints
# in side.sh, collar.sh and central.sh are printed to at least 7
# significant digits, and padded outwards by 1e-12 radians in C++.
# Retain only 1e-11 of the 137e-12 in these units.
def padded(z):
    a,b=map(Q,z.strip('[]').split(','))
    assert 0<=a<b<=7 and all(10000*v%1==0 for v in (a,b))
    return max(0,a-Q('1e-11')),b+Q('1e-11')

def cover(rows,lo,hi,angle):
    assert lo<hi and angle>0
    cuts={lo,hi}
    for l,h,a,b in rows:
        cuts.update(x for x in (l,h) if lo<x<hi)
    cuts=sorted(cuts)
    for x,y in zip(cuts,cuts[1:]):
        reach=0
        for a,b in sorted((a,b) for l,h,a,b in rows if l<=x and h>=y):
            if a>reach:break
            reach=max(reach,b)
        if reach<angle:
            raise ValueError('gap',float(x),float(y),float(reach),float(angle))
    return len(cuts)-1

def exterior(build):
    lines=log('exterior_'+('direct' if build=='a' else 'replay')+'.log')
    assert any(l.startswith('END OK shells 0 to 27 ') for l in lines)
    assert 'CONTROL NOT-OK as required' in lines
    rows=[]
    last=Q(1600)
    for l in lines:
        if not l.startswith('shell '):continue
        w=l.split()
        x,y=ends(w[2])
        assert int(w[1])==len(rows) and x==last
        a=137*binary(w[5])
        assert 0<=a<7
        rows.append((x,y,a,Q(431))) # marker for the full half-circle
        last=y
    assert len(rows)==27 and last==10**9
    return rows

def collar(build,rows):
    for name,count in [('collar_',17),('side_direct_',5)]:
        lines=log(name+build+'.log')
        n=0
        for l in lines:
            if l.startswith('END OK '):break
            if l.startswith('k '):
                w=l.split()
                assert w[5:7]==['OK','max'] and 0<Q(w[7])<=Q('24.25')
                rows[int(w[1])].append((*ends(w[2]),*padded(w[4])))
                n+=1
        else:raise ValueError('incomplete',name)
        assert n==count and 'CONTROL REJECTED' in lines

def comparison(build,rows):
    lines=log('compare_'+build+'.log')
    assert any(l.startswith('END OK 10 passed 0 failed ') for l in lines)
    assert 'CONTROL REJECTED' in lines
    n=0
    for l in lines:
        if l.startswith('COVER '):
            w=l.split()
            x,y=map(Q,w[1:3])
            assert 1660<=x<y<=300000 and Q(w[6])<=1 and Q(w[8])<=20
            rows[int(w[4])].append((x,y,0,Q(431)))
            n+=1
    assert n==10

def central(lines,rows):
    assert lines.count('END OK')==2 and 'BOTH CONTROLS REJECTED' in lines
    # Sin(theta) <= theta covers even the rounded exterior angle at 1625.
    assert 1660*(5+Q('1e-11'))/137<binary('60.6')
    n=m=0
    for l in lines:
        if l.startswith('END NOT-OK'):break
        if l.startswith('PASS k '):
            w=l.split()
            x,y=ends(w[4])
            assert w[7]=='max' and w[9:11]==['limit','24.25']
            assert 0<Q(w[8])<=Q('24.25') and int(w[2]) in (2,3)
            rows[int(w[2])].append((1600+x,1600+y,*padded(w[6])))
            n+=1
        elif l.startswith('PASS k'):
            assert re.match(r'PASS k[01] y \[0,60.6\] d \[0,60\] max ',l)
            assert ' limit 24.25 pair 24.25 ' in l and ' failed 0 ' in l
            rows[int(l[6])].append((1600,1660,0,5+Q('1e-11')))
            m+=1
    assert n==6 and m==2

def main(build,path):
    assert __debug__ and build in ('a','b')
    rows=[exterior(build) for _ in range(4)]
    collar(build,rows)
    comparison(build,rows)
    central(Path(path).read_text().splitlines(),rows)
    for k,rs in enumerate(rows):
        print('k',k,'radial spans',cover(rs,1600,10**9,431))
    for k,l,h in [(2,1600,1600+Q(1,1024)),(3,2400,3200)]:
        short=[t for t in rows[k] if t[:3]!=(l,h,0)]
        try:cover(short,1600,10**9,431)
        except ValueError as e:print('REJECT k',k,*e.args)
        else:raise AssertionError('missing interval accepted')
    print('COVER OK',build)

if __name__=='__main__':main(*sys.argv[1:])
