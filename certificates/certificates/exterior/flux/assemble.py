"""Join the archived runs and evaluate the two steady tests on C.
Run in certificates/exterior/flux with python3 -B assemble.py, no optional inputs.
This checks the recorded arithmetic premises. It does not run the
PDE computations again or establish the mathematical imports.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import sys
import circle_tables
import cover
import ring_tables
from link_inputs import C, near, sha, verify, log

runs = Path('../runs')


def far_cells(rows, a, b):
    """Rebuild the common beta table from both sets of cell endpoints."""
    def command(name,*args):
        return run([sys.executable,'-B',name,*args],cwd='../far3',
                   capture_output=True,text=True)
    # row_bounds reads the four groups of full rows in whole.sh and
    # both exterior-source covers. The two strip bridges are separate.
    for name in ('a_ring','b_chk_ring'):
        bridge=command('cover.py','.28','.28','1600.005','1600.00501','runs/'+name+'.txt')
        bridge.check_returncode()
        assert bridge.stdout.splitlines()[-1] in rows
    missing=command('cover.py','-p','.77','.92','1620','1680','runs/b_chk_d80.txt')
    assert missing.returncode==1 and not missing.stderr
    rejected=missing.stdout.splitlines()[-1]
    assert rejected.startswith('COVER NOT-OK') and rejected in rows
    print('REJECT missing patch',rejected)
    rebuilt=command('row_bounds.py')
    rebuilt.check_returncode()
    def prices(lines):
        return [s for s in lines if s.startswith(('covered pass ','q ','r ','END OK '))]
    records=prices(rebuilt.stdout.splitlines())
    assert records==prices(a)==prices(b)
    assert len([s for s in records if s.startswith('q ')])==180
    assert records[-1]=='END OK .047   CONTROL .040 NOT-OK'
    print('Rebuilt beta from both covers',*records[:4],sep='\n')


def common():
    rows = log('rows_cover')
    assert 'ALL OK, including the missing-patch control' in rows
    assert any(s.startswith('CONTROL EXCEEDS goal .34') for s in rows)
    for domain,goal in [('1600.005, 6400','.77 .92'), ('6400, 1e11','.77 -'),
                        ('6400, 1.07e15','.15 -'), ('1600.005, 1600.00501','.28 .28')]:
        assert sum(s.startswith('COVER OK ['+domain+'] ') and
                   s.endswith(' goal '+goal) for s in rows)==2
    a,b = (runs/'local_rows.txt').read_text().splitlines(), log('local_rows_replay')
    far_cells(rows,a,b)
    q = [s for s in a if s.startswith('q ')]
    assert q and q==[s for s in b if s.startswith('q ')]
    assert all('END OK .047   CONTROL .040 NOT-OK' in lines for lines in [a,b])
    for k in 'AB':
        lines=log('d4_serial_'+k)
        assert 'END NOT-OK' in lines and lines[-1]=='serial '+k+' PASS'
        assert lines[-4:-2]==['END OK','arithmetic flags 0']
        assert lines[-5]=='D4 <= 805.59397221120832  DR <= 0.17999516950028449  (goals 805.6, 0.18)'
        from decimal import Decimal
        d4, dr=map(Decimal,lines[-5].split()[2:6:3])
        assert d4<Decimal('805.6') and Decimal('.05')<dr<Decimal('.18')
        print('fixed subdivision',k,d4,dr,'DR fails .05')
        for item in 'd4_enclosed.cpp d4c.cpp ../far3/enclosed.h d4c_head.inc d4c_body.inc d4_enclosed.py'.split():
            assert sha('../serial/'+item)+' '+item in lines
    print('far rows, two covers, D4 and DR',len(q),'common bins')
    first,second=log('link_direct'),log('link_replay')
    assert first==second[second.index('C '+C):]
    assert all(sha(key)==digest for key,digest in near.items())
    assert first[0]=='C '+C and first[-1]=='LINKS OK'
    assert 'reference, jet '+sha('flow.npz')+' '+sha('jet.npz') in first
    print(first[0])
    return first


def observations(build,links):
    jet,inc,harm = (('direct','a','a') if build=='a'
                    else ('replay','b','b'))
    lines=log('jet_C_'+jet)
    assert 'reference '+sha('flow.npz')+' candidate '+C in lines
    assert lines[-2:]==['END OK','CONTROL half table NOT-OK']
    lines=log('incident_'+inc)
    assert any(s.startswith('END OK shells 0 to 18 ') for s in lines)
    assert 'CONTROL NOT-OK as required' in lines
    fixed={f:sha(f) for f in ('../runs/local_rows.txt','../tpc/d4c.cpp','sweep.inc')}
    verify(lines,fixed|near|{'jet.npz':sha('jet.npz')})
    lines=log('harmonic_'+harm)
    assert 'prices tenths '+' '.join(Path('prices.txt').read_text().split()) in lines
    assert 'CONTROL 10 rejected for constant mode' in lines and lines[-1]=='END OK'
    circles='../runs/circles_'+build+'.txt'
    circle_tables.main(build,'../runs/orbit_'+build+'.log','../runs/cross_'+build+'.log',circles)
    assert build+' 110 BOUND '+sha(circles) in links
    density=links[links.index('build '+build)+1].split()
    assert density[0]=='density'
    fields=fixed|{'../runs/exterior_'+build+'/density.bin':density[1],'prices.txt':sha('prices.txt')}
    verify(log('compare_'+build),fields|{circles:sha(circles)})
    verify(log('side_direct_'+build),fields)


def join(build):
    path=runs/('joined_'+build+'.log')
    lines=path.read_text().splitlines()
    logs=['../runs/'+s+'_'+build+'.log' for s in ['inside','side','across','anchor']]
    files='joined.sh cover.py rings.py ring_tables.py central.sh wake.sh interpolate.cpp integrate.cpp offwake.cpp prices.h incidents.cpp sweep.inc ../tpc/d4c.cpp ../runs/local_rows.txt'
    # Historical headers describe the original sources and chart reports.
    historical={       '../runs/across_a.log': (       '32502ff22ef11f3df5ab7ac334993edcad71c430bba0ccfe91e7c8a98b8c6110',
                                        '73007dad091201a10e8f1929a104606e591e2319f0f04f192260d531eaf4f741'),
        '../runs/across_b.log': (       '8f06604255004f9609163bbc2425f407157e0ccb6c0af162a2173e593afcb585',
                                        'd7cd75b1217b9793078937e57404f0a6239f082e7d93034b2b26cb8093ecc0c6'),
        '../runs/anchor_a.log': (       '20cb3357d8120571fbc5df0dc30f311991d4f97ae5180835f2dba8b7d0ae02e8',
                                        'c6bdedeada7eb9ff724d44acc75d10fd8214a27df7a8566b02f028871d1d5ed8'),
        '../runs/anchor_b.log': (       '95463f2cbda9a242a01e6bb1ea52587a17f5dac91cdd033bfcc101b9db35ca14',
                                        '4f03f1130d7fa8bda0961f242f52dc9ab0644477697f84ac1c067996e62fb9ab'),
        '../runs/inside_a.log': (       '8c646ffa49ad1f485358d54ef2269f94f314abef6e1d1ecd7c58e32b025142ad',
                                        '318c9e8f7669c84f024d4a572a707b526cc1207e9c0ae7a2168025d9e2400e5b'),
        '../runs/inside_b.log': (       'ab108d3379de18c9f81720a8a3537c2e30cd3c4826fad39d03a28da948f4fb53',
                                        '7540f7cdd796127449a606b693ea352c3947a9b57426ff28101abb9887061d53'),
        '../runs/side_a.log': (       '04769e249074ab3e2596cbd33cd44bbe665b1b14b494005a33078fae90dc5849',
                                      'f55cb8542005e5cb6f0f7be8a55f5f599d556598327dd5067da78388b24f1538'),
        '../runs/side_b.log': (       '75f926ae71bc589a7b48a6092638b60865a9368a14de9e7d7daedc5a336295df',
                                      'fb1595b375e38c3724e4edb130b43205d7f9fee8a4f01befa66e0596b69b61eb'),
        'cover.py': (       '8526062672bbfac177ed4e25eee643708f8bec6ca4d14ed5b30f2e5e1a4b46a0',
                            '423fd1fb08cf398a997aaa6174cf6f69de8d5dca1ab1995fb3bd7b353df1a421')}
    actual={name:sha(name) for name in files.split()+logs}
    if any(h+'  '+n in lines for n,(h,_) in historical.items()):
        for n,(h,d) in historical.items():
            if n in actual:
                assert actual[n]==d
                actual[n]=h
    verify(lines,actual)
    with TemporaryDirectory(dir=runs) as out:
        tables=[runs/Path(out).name/s for s in ['pair','second']]
        ring_tables.main(build,*tables,*logs)
        for name in tables:
            assert sum(s.endswith(' '+sha(name)) for s in lines)==1
    assert 'COVER OK '+build in lines
    cover.main(build,path)


def close():
    for name in ('close_split.py','close_interval.py'):
        data=check_output([sys.executable,'-I',name,'split_I.txt'],cwd='..',text=True)
        lines=data.splitlines()
        assert 'OPEN []' in lines and lines[-1].startswith('PASS EXACT INEQUALITIES')
        print(name)
        for l in lines:
            if l.startswith(('X1 ','M1 ','E ','det ','weighted norm ','difference ',
                             'old correction: ','two classes ','REJECT ','PASS ')):
                print(l)


if __name__=='__main__':
    assert __debug__ and len(sys.argv)==1
    links=common()
    for build in 'ab':
        observations(build,links)
        join(build)
    close()
    print('STEADY ARITHMETIC OK')
