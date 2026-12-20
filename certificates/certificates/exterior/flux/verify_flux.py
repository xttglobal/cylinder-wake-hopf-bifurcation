"""Join observation tables to the current producers. Run from flux."""
from fractions import Fraction as F
import os
from pathlib import Path
import re
from struct import iter_unpack
from runpy import run_path

from link_inputs import C, near, sha, source, verify

if not __debug__:
    raise RuntimeError('Replay requires assertions enabled')

profile = '../runs/local_rows.txt'
common = {'flow.npz','jet.npz','ball.py','base.py','ball.c'}
serial = {'incidents.cpp','sweep.inc','../serial/d4c.cpp','observed.h',
          'serial-core.inc','../far3/enclosed.h',profile}
direct = {'prices.txt','offwake.cpp','displacement.h','taper.h','proof/density.bin'}
sources = {'extract.c','nets.py','sources.py'}


def check(name, mandatory, *, archive=False):
    lines = Path('proof',name).read_text().splitlines()
    logged = [m[2] for line in lines if (m:=re.fullmatch(r'([0-9a-f]{64})  (\S+)', line))]
    assert len(set(logged)) == len(logged) and mandatory <= set(logged), (name,mandatory-set(logged))
    if archive:
        # The directed producer always checks the binary itself. For
        # record replay match the unique digest of the full off-axis
        # run, whose mesh and input checks are in proof/links.txt.
        assert name == 'compare_a.log' and 'proof/density.bin' in mandatory
        rows = Path('proof/off-27.txt').read_text().splitlines()
        assert rows[-1].startswith('END OK shells 0 to 27 ') and ' bad 0 max ' in rows[-1]
        digest, = [s[:64] for s in rows if re.fullmatch('[0-9a-f]{64}  proof/density[.]bin', s)]
        verify(lines,{f:digest if f == 'proof/density.bin' else sha(f) for f in logged})
    else:
        verify(lines,{file:sha(file) for file in logged})
    if logged:
        print(name, 'verified hashes',len(logged))
    return lines


def tiles(rows, low, high):
    p = low
    for a,b in sorted(set(rows)):
        assert p==a and a<b
        p = b
    assert p==high


def inputs():
    assert Path('serial-core.inc').read_text() == Path('../serial/d4_enclosed.cpp').read_text().split('int main(int argc')[0].replace('"d4c.cpp"','"../serial/d4c.cpp"')
    assert sha(profile)=='43beab6e401c3fd77b917995c84ddf104467fba742a5ee04af556efb459d474d'
    rows = [line.split()[1:] for line in Path(profile).read_text().splitlines() if line.startswith('q ')]
    assert len(rows)==180
    cells = {}
    for a,b,c,d,*q in rows:
        assert all(x.isdigit() and int(x)<=10**11 for x in (a+'/'+b).split('/'))
        assert all(x.isdigit() and int(x)<=10**8 for x in (c,d))
        q = list(map(int,q))
        assert len(q)==5 and 0<=min(q)<=max(q)<=770 and q[4]<=q[2]
        cells.setdefault((F(a),F(b)),[]).append((F(c),F(d)))
    tiles(cells,1600,10**11)
    for group in cells.values():
        tiles(group,0,10**8)
    print('serial prefix identical, Q rows',len(rows),'row 4 <= row 2')
    assert C==sha('../../oscillation/runs/base_spline.npz')
    pins = Path('../../../SHA256SUMS').read_text().splitlines()
    verify(pins,{'certificates/exterior/flux/'+f:sha(f) for f in ['jet.npz','flow.npz']})
    verify(pins,{'certificates/oscillation/runs/base_spline.npz':C})
    for prefix in ['','../../linear/runs/']:
        source({file:sha(prefix+file) for file in near})
    try:
        source(near|{'source1800.txt':sha('source10.txt')})
    except AssertionError:
        print('REJECT swapped cut')
    else:
        raise AssertionError('swapped cut accepted')
    j = check('jet.txt',set())
    assert j[0]=='reference '+sha('flow.npz')+' candidate '+C
    assert j[1]=='shape (101, 228, 5) grid 226 538 orders 6 mode check'
    assert j[-2:]==['END OK','CONTROL half table NOT-OK']
    assert j[-3].startswith('sup ratio ') and F(j[-3].split()[2]) < F('.915')
    w = check('wall.txt',set())
    assert w[0].startswith('reference '+sha('flow.npz')+' mesh 194 769 peak ')
    assert F(w[0].split()[-1]) < F('1.11') and w[-2:]==['CONTROL 1 rejected','END OK']
    r = check('ray.txt',set())
    assert r[-2:]==['control 14 rejected','END OK']
    assert len(r[0].split())==6 and len(r[1].split())==4
    assert all(0<F(x)<F(y) for x,y in zip(r[0].split()[1:]+r[1].split()[2:],
                ['14.514','371.963','745.49','.050969','.002728','4935','9.196']))
    print('candidate, flow, jet',C,sha('flow.npz'),sha('jet.npz'))


def covers():
    # These ranges are also used in the lower recurrence and in the
    # displacement proof. The file identities are checked below.
    for file,n,m,f in [('sources',209,396,6),('density',215,679,4)]:
        a = [F(x) for x, in iter_unpack('d',Path('proof',file+'.bin').read_bytes())]
        assert a[:2]==[n,m]
        r,t = a[2:n+3],a[n+3:n+m+4]
        assert min(y-x for x,y in zip(r,r[1:]))>F('1e-4')
        assert min(y-x for x,y in zip(t,t[1:]))>F('4e-6')
        z = a[n+m+4:]
        assert len(z)==n*m*f+(6 if file=='sources' else 0)
        assert F('1e-12')<min(z) and max(z)<7000
        print(file,'checked mesh and positive ranges',n,m,f)
    for name,n,needed in [('incident-18.txt',18,set(near)|{'proof/sources.bin'}),
                          ('off-27.txt',27,direct|{'density.py','exterior.inc'})]:
        lines = check(name,common|serial|sources|needed)
        last = F(1600)
        shells = [l for l in lines if l.startswith('shell ')]
        assert len(shells)==n and 'CONTROL NOT-OK as required' in lines
        for i,line in enumerate(shells):
            fields = line.split()
            l,h = map(F,fields[2].strip('[]').split(','))
            assert int(fields[1])==i and l==last<h
            last = h
        assert last==10**9 and lines[-1].startswith('END OK shells 0 to '+str(n)+' ')
        assert ' bad 0 max ' in lines[-1]
        peaks = [list(map(F,l.split()[1:])) for l in lines if l.startswith('peaks ')]
        assert [len(p) for p in peaks]==([5]*3 if n==18 else [4])
        assert max(map(max,peaks))==F(lines[-1].split(' max ')[1].split()[0]) < (1 if n==18 else 20)
        print(lines[-1])
    for name,num in [('side_direct_a.log',5),('collar_a.log',17)]:
        lines = check(name,serial|direct|{'collar.cpp'} if num==5 else set())
        pos, = [i for i,l in enumerate(lines) if l.startswith('END OK ')]
        assert lines[-2].startswith('END NOT-OK ') and lines[-1]=='CONTROL REJECTED'
        prices = [l.split() for l in lines[:pos] if l.startswith('k ')]
        assert len(prices)==num and all(p[5]=='OK' and 0<F(p[7])<=F('24.25') for p in prices)
        print(name,'rectangles',num,'peak',float(max(F(p[7]) for p in prices)))


def harmonic():
    lines = check('harmonic.txt',common|{'harmonic_run.py','harmonic_check.py','harmonic.cpp','elementary.h','chart_flow.py'})
    assert [tuple(map(int,l.split()[1:4:2])) for l in lines if l.startswith('mode ')] == [(m,j) for a in range(0,120,10) for m in range(a,a+10) for j in range(2)]
    assert [int(l.split()[1]) for l in lines if l.startswith('prefix ')]==list(range(10,121,10))
    actual, = [list(map(int,l.split()[2:])) for l in lines if l.startswith('prices tenths ')]
    budget = list(map(int,Path('prices.txt').read_text().split()))
    assert len(actual)==len(budget)==120
    ratio = max(F(x,y) for x,y in zip(actual,budget))
    assert ratio<F('.859') and lines[-1]=='END OK' and 'CONTROL 10 rejected for constant mode' in lines
    print('powers',len(actual),'max ratio',ratio)


def endpoints():
    wd = Path.cwd()
    try:
        os.chdir('..')
        transfer = run_path('close_interval.py')['transfer']
        for p in ('24.25','.03','.9','.00216'):
            bound = transfer(F(p))
            assert bound < F(p)+F('1e-6')
            print('endpoint',p,'increase',float(bound-F(p)))
    finally:
        os.chdir(wd)


if __name__=='__main__':
    inputs()
    covers()
    harmonic()
    endpoints()
    print('LINKS OK')
