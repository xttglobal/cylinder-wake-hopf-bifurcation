"""Checks on the fixed proof records. Run through verified/verify.py from the folder that holds verified/."""
from ast import literal_eval
from hashlib import file_digest, sha256
import gzip
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    raise RuntimeError('enable assertions')
os.environ.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1',
                  MKL_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
os.environ.pop('PYTHONPATH',None)
V=Path('verified')
C=Path('certificates')
E,L,O=(C/d for d in ('exterior','linear','oscillation'))

def pins(path):
    d={}
    for line in path.read_text().splitlines():
        h,name=line.split('  ',1)
        p=Path(name)
        assert re.fullmatch('[a-f0-9]{64}',h) and p not in d and not p.is_absolute() and '..' not in p.parts
        d[p]=h
    return d

def check_files(pin):
    path=V/'PINS.sha256'
    assert sha256(path.read_bytes()).hexdigest()==pin,'wrong proof manifest'
    d=pins(path)
    for p,h in d.items():
        with p.open('rb') as f:
            assert file_digest(f,'sha256').hexdigest()==h,p
    # The release contains many items outside this tree. Only the original
    # numerical arrays in the certificates directory are used here.
    archive={p:h for p,h in pins(Path('SHA256SUMS')).items()
             if C in p.parents and p.suffix in ('.npz','.npy','.bin')}
    trials={O/p:h for p,h in pins(O/'proof/inputs.sha256').items()}
    for group in (archive,trials):
        assert group and group.items()<=d.items(),set(group.items())-d.items()
    assert len(archive)==20 and len(trials)==41
    assert run(Path('.'),'verified/inputs.py')==complete(V/'inputs.log')
    assert d[L/'data/st_g12b.npz']==d[E/'flux/flow.npz']
    for name in ('mean','modeC','base_spline'):
        assert d[L/'data'/(name+'.npz')]==d[O/'runs'/(name+'.npz')]
    h=d[L/'data/base_spline.npz']
    ref=d[L/'data/st_g12b.npz']
    tube=d[L/'data/extended.npz']
    branch=(L/'runs/verified/branch.txt').read_text().splitlines()
    label,file,a,source,b,shared=once(branch,'file ').split()
    assert (label,file,a,b)==('file',h,'source','shared')
    assert f'reference {ref} candidate {h} tube {tube}' in branch
    assert (E/'flux/proof/jet.txt').read_text().splitlines()[0]==f'reference {ref} candidate {h}'
    for key in ('jet','U','Z','sep1','sep2'):
        z=(O/'proof'/('base-'+key+'.txt')).read_text().splitlines()
        assert z[:3]==[f'source {source} orders 6 mesh 186 end 174',
                       f'shared {shared} blend 167',f'file {h}']
        assert re.fullmatch(f'COMPLETE {key} [0-9a-f]{{64}}',z[-1])
    print('Verified',len(d),'files including',len(archive),'release arrays and',len(trials),'oscillation inputs')

def run(cwd,*args):
    env={**os.environ}
    if cwd==O or Path(cwd).resolve().parent==O.resolve(): env['PYTHONPATH']='tools:proof'
    command=[sys.executable,'-B',*args] if args[0].endswith('.py') else list(args)
    p=subprocess.run(command,cwd=cwd,capture_output=True,text=True,env=env)
    if p.returncode:
        print(p.stdout,p.stderr,file=sys.stderr)
        p.check_returncode()
    return p.stdout.splitlines()

def once(rows,prefix):
    value,=[r for r in rows if r.startswith(prefix)]
    return value

def complete(file,mark='PASS'):
    z=file.read_text().splitlines()
    assert z and z[-1]==mark,file
    return z

def base():
    from fractions import Fraction as Q
    import numpy as np
    d=V/'base/repaired'
    # Independently form the common angular partition of each radial strip.
    with np.load(O/'runs/base_spline.npz',allow_pickle=False) as data:
        levels=data['lev']
        assert len(levels)==186 and len(data['bx'])==175
        knots={l:set(data['m%d'%l]) for l in set(levels)}
        cells=[len(set().union(*(knots[l] for l in levels[e:e+13])))-1 for e in range(174)]
    def log(name,ext="log"):
        # Lines starting '=== ' record how a run was launched and are skipped.
        # A second attempt with partial or duplicate data cannot supply a
        # complete strip list.
        return [s for s in (d/(name+'.'+ext)).read_text().splitlines() if s and not s.startswith('=== ')]
    def traversal(name,start,stop,count,mark):
        z=log(name)
        assert z.count(mark)==1 and z[-2]==mark,name
        rows=[re.match(r'^e(\d+) n(\d+) ',s) for s in z[:stop-start]]
        assert all(rows) and [(int(m[1]),int(m[2])) for m in rows]==list(enumerate(cells[start:stop],start)),name
        assert sum(cells[start:stop])==count and not any(s.startswith('e') for s in z[stop-start:]),name
        return z
    def upper(s,**caps):
        words=s.split()
        for key,bound in caps.items():
            assert words.count(key)==1
            x=Q(words[words.index(key)+1])
            assert 0<=x<Q(bound),(key,x,bound)
    inner=traversal('inner',0,112,17378,'INNER COMPLETE PASS')
    upper(once(inner,'value '),rho='6.147730e-10',weighted='4.237790e-9')
    upper(once(inner,'derivative '),rho='2.122826e-10',weighted='1.542597e-9')
    outer=traversal('outer',0,174,29082,'SPLINE CHANGE PASS before blending')
    sharp=traversal('sharp',111,174,11880,'SHARP SPLINE PASS')
    for z in (outer,sharp):
        assert z[-3]=='FINITE RESIDUAL PASS before blending'
        upper(once(z,'m '),m='6.994e-9',ma='2.297e-9',derivative='2.062e-8',
              change='.305391',tail='.000014371',blend='.001565',stream='.27507')
    upper(once(sharp,'m '),m='6.165e-9')
    env=traversal('envelope',111,174,11880,'FINITE ENVELOPE PASS before blending')
    upper(once(env,'maximum '),maximum='.987322',join='.972855')
    blend=traversal('blend',167,174,1490,'BLEND PASS')
    for s in blend[:7]:
        upper(s,env='.000006',total='7.63e-9',derivative='7.104e-8')
    for s in blend[:6]:
        upper(s,total='4.011e-9')
    upper(blend[6],extra='.691e-9')
    wake=log('wake')
    assert wake.count('INFINITE CHARTS PASS')==1 and wake[-1]=='INFINITE CHARTS PASS'
    chart=once(wake,'charts 72 R179000 ').split()
    assert Q(chart[3])<Q('1.103e-9') and Q(chart[4])<Q('6.22e-10')
    exact=run('.','verified/base/sharp.py')
    assert exact==log('sharp','txt') and exact[-1]=='EXACT PASS'
    test=run('.','bash','verified/base/derivcheck.sh')
    assert test==log('derivcheck') and test[-1]=='PASS exact derivative enclosures'
    print(*test,sep='\n')
    print('Base strips and spans passed, inner 17378, outer 29082, sharp and envelope 11880 each, join 1490, wake 72 charts')

def energy(z,parity,dim):
    assert z[-1]==f'PASS {parity} R 6400.0 b 2 on E'
    assert int(once(z,'cells ').split('dim W ')[1].split()[0])==dim
    line=once(z,'fronts ')
    full,block=map(literal_eval,line[7:].split(' negative W block '))
    assert full['neg']==dim and block['neg']==0 and min(full['minpivot'],block['minpivot'])>0
    assert f'dim W {dim} ' in once(z,'b 2 excess 0 check 2 True ')
    return full['neg'],block['neg']

def source_links(d):
    for name,n,layers,cells in [('source10',2923,168336,24215832),
                                ('source1800',4283,168340,24216408),
                                ('grad1600',5133,168336,24215832)]:
        u=(L/'runs'/(name+'.txt')).read_bytes()
        assert u==(E/'flux'/(name+'.txt')).read_bytes()
        assert len(u.splitlines())==n+2
        z=complete(d/(name+'.txt'),'PASS corrected tables')
        assert z[1]==f'{name} pinned {sha256(u).hexdigest()} {n} data rows'
        assert f'layers {layers} cells {cells} fine 12' in z[2]
        assert z[-2]=='all entries dominated, .95 control rejected'
    z=complete(d/'returnrows.txt')
    assert z==run(L,'tools/verified_rows.py')
    header=(L/'data/verified_rows.h').read_bytes()
    hd=sha256(header).hexdigest()
    assert f'return profile {len(header)} bytes {hd}' in z
    s=complete(d/'stencil-replay.txt')
    assert s[0]=='header '+hd
    raw=gzip.decompress((d/'boxes-rows.gz').read_bytes())
    assert len(raw.splitlines())==4284
    assert raw.startswith(b'# layers 168340 cells 10763344 fine 8 cut 1800\n')
    rd=sha256(raw).hexdigest()
    assert 'profile sha256 excluding timing '+rd in s
    assert complete(d/'boxes.txt','PASS return')[0]=='profile '+rd
    print('Three common source tables, return parents and 4283 stencil rows linked')

def linear():
    d=L/'runs/verified'
    complete(d/'branch.txt','PASS near hypotheses on I shared file')
    for name,parity,n in [('even','s',76504),('odd','a',82794)]:
        z=(d/(name+'.txt')).read_text().splitlines()
        assert energy(z,parity,n)==(n,0)
        for key,old,new in [('full',n,n-1),('full',n,n+1),('block',0,1)]:
            change=[s.replace(f"'neg': {old},",f"'neg': {new},") if s.startswith('fronts ') else s for s in z]
            try: energy(change,parity,n)
            except AssertionError: pass
            else: raise AssertionError(('altered count accepted',name,key,new))
        print('Negative counts',name,n,0,'and controls passed')
    source_links(d)
    for name in ('constants','dual1600','dual1800','bulk1600','bulk1800','gradient','lift_grad',
                 'variation','transport','collar'):
        complete(d/(name+'.txt'))
    print('Linear sources, gradients, variation, transport and sharpened return passed')

def spatial():
    far=E/'far3'
    d=far/'checks'
    complete(d/'tables.log')
    complete(d/'constants.log','controls rejected')
    complete(d/'strip.log')
    complete(d/'strip-ratios.log','strip ratios OK')
    complete(E/'tail/runs/tail-exact.log','control .14 rejected')
    z=run(far,'enclosed_check.py','checks/restricted.zip','checks/spatial.zip')
    assert z[-1]=='END OK' and once(z,'targets 24972 source predictors ')
    assert [int(s.split()[2]) for s in z if s.startswith('cover ') and ' leaves,' in s]==[149,15621,4216,581,966,5105]
    print('Six full covers, 24972 targets, strip and analytic tail passed')
    z=run(E/'serial','verify.py','checks/serial.log.gz')
    assert z==complete(E/'serial/checks/serial-check.log','serial PASS')
    print(once(z,'40391 '),once(z,'exact maxima '))

def trial_data():
    z=run(O,'proof/gate.py','fixed')
    d=O/'proof'
    trial=complete(d/'gate-trials.txt','SAMPLE selected gates only')[:-1]
    assert z[-2:]==['checked quadrature and controls','SAMPLE selected gates only']
    assert z[:-1]==trial[:len(z)-1]
    complete(d/'source.txt','COMPLETE 165 source strips')
    for key,n,m in [('jet',536,49),('U',766,51),('Z',652,55)]:
        for runname in [key,('double' if key=='jet' else 'patch'+key)]:
            complete(d/('test-'+runname+'.txt'),f'COMPLETE {runname} {n} {m} {n*m}')
    # The producer asserts both strict inequalities before passing the
    # compression test. Displayed decimal conversions play no part in the comparison.
    z=(d/'fixed.txt').read_text().splitlines()
    print('Compressed mass from verified order-eight integral, interval (1.803,1.804).',once(z,'mass squared 0 '))
    print('Fixed trials, patches, both mode changes and double test passed')

def scalars():
    assert run('.','verified/disc.py')==(V/'disc.log').read_text().splitlines()
    z=run('.','bash','verified/scalars.sh')
    assert 'PASS fixed and incident mean, both phases, including traversal controls' in z
    assert z[-1].startswith('PASS, degree 12 ')
    print('Disc bounds, both steady comparisons and both mean traversals passed')

def side():
    # Rebuild the directed Schur trace kernel from the pinned sources.
    # Expose just the input files to runs/, even in a populated producer tree.
    with TemporaryDirectory(dir=O,prefix='verify-') as tmp:
        work=Path(tmp)
        for name in ('proof','tools','certificates'):
            (work/name).symlink_to((O/name).resolve(),target_is_directory=True)
        (work/'runs').mkdir()
        for path in pins(O/'proof/inputs.sha256'):
            if path.parent==Path('runs'):
                (work/path).symlink_to((O/path).resolve())
        run(work,'bash','proof/build.sh','modes')
        z=run(work,'proof/chain.py')
        margins=run(work,str((V/'margins.py').resolve()))
    assert margins==complete(V/'margins.log','PASS strict margins')
    print(*margins,sep=chr(10))
    assert z==complete(O/'proof/chain.txt','PASS exact scalar consequences')
    for s in z:
        if s.startswith(('portable constant,','fixed, variable coefficients,','dK/dlambda ','St ','dSt/dRe_D ')):
            print(s)
    z=run('.','verified/side.py')
    assert z==(V/'side.log').read_text().splitlines()
    print(*z,sep='\n')

def flux():
    # verify_flux.py performs its full comparison in the producer tree.
    # The short check can use its completion record without reproducing
    # either binary scratch file. Require the same digest at every use.
    d=E/'flux'
    links=complete(d/'proof/links.txt','LINKS OK')
    assert links[3:5]==['sources checked mesh and positive ranges 209 396 6',
                        'density checked mesh and positive ranges 215 679 4']
    archives={}
    for name in ('incident-18.txt','off-27.txt','side_direct_a.log','collar_a.log','harmonic.txt'):
        z=(d/'proof'/name).read_text().splitlines()
        hashes={}
        for row in z:
            m=re.fullmatch(r'([0-9a-f]{64})  (\S+)',row)
            if not m: continue
            h,f=m.groups()
            assert f not in hashes
            hashes[f]=h
            if f in ('proof/density.bin','proof/sources.bin'):
                old,uses=archives.setdefault(f,(h,[]))
                assert old==h
                uses.append(name)
            else:
                assert sha256((d/f).read_bytes()).hexdigest()==h,f
        if hashes:assert f'{name} verified hashes {len(hashes)}' in links
        if name in ('incident-18.txt','off-27.txt'):
            n=int(name.split('-')[1].split('.')[0])
            assert z[-1] in links and z[-1].startswith(f'END OK shells 0 to {n} ')
            assert ' bad 0 max ' in z[-1]
            assert [int(s.split()[1]) for s in z if s.startswith('shell ')]==list(range(n))
        elif name=='harmonic.txt':
            assert [tuple(map(int,s.split()[1:4:2])) for s in z if s.startswith('mode ')]==[
                (m,j) for m in range(120) for j in range(2)]
            assert z[-1]=='END OK'
        else:
            assert len([r for r in z if r.startswith('END OK ')])==1
            assert z[-1]=='CONTROL REJECTED'
    assert archives['proof/density.bin'][1]==['off-27.txt','side_direct_a.log']
    assert archives['proof/sources.bin'][1]==['incident-18.txt']
    side=run(d,sys.executable,'-B','-c',
             'import verify_flux as f; f.inputs(); f.harmonic(); f.endpoints()')
    assert side==[r for r in links[:-1] if not r.startswith(
        ('sources checked','density checked','incident-18.txt','off-27.txt','END OK shells','side_direct_a.log','collar_a.log'))]
    print('Observation profiles, 18 incident and 27 off-axis shells, direct rectangles and 120 paired powers passed')

def separation():
    # The full producer gate also reads the generated mesh caches. For
    # replay without those files use its pinned transcript, and repeat
    # the scalar inequalities for all 24 of the original matrix records.
    d=O/'proof'
    final=complete(d/'final.txt','PASS exact scalar consequences')
    assert not any('SAMPLE' in s or 'Traceback' in s for s in final)
    marker='PASS all oscillation mesh gates'
    assert final.count(marker)==1
    pos=final.index(marker)
    assert final[pos+1:]==complete(d/'chain.txt','PASS exact scalar consequences')
    files=pins(d/'inputs.sha256')
    assert final[:len(files)]==[f'{p}: OK' for p in files]
    # The partial trial gate is useful for its intermediate checks only.
    # All its output through the last mesh must recur in the full run.
    trial=complete(d/'gate-trials.txt','SAMPLE selected gates only')[:-1]
    assert trial==final[len(files):len(files)+len(trial)]
    for name,n,m in [('jet',536,49),('U',766,51),('Z',652,55),('sep1',464,50),('sep2',160,31)]:
        base=(d/('base-'+name+'.txt')).read_text().splitlines()
        digest=base[-1].split()[-1]
        assert once(final[:pos],f'checked base {name} ')==f'checked base {name} {n} {m} {digest}'
    z=run(O,'proof/rotate.py')
    rows=[s for s in z if s.startswith('result ')]
    assert len(rows)==24 and rows==[s for s in final[:pos] if s.startswith('result ')]
    assert z[:5]+rows[2:]==(d/'rotation-2-12.txt').read_text().splitlines()
    for k in range(1,13):
        n,m=(464,50) if k==1 else (160,31)
        for parity in 'eo':
            a=(d/f'sep-{k}{parity}.txt').read_text().splitlines()
            assert a[-2].startswith(f'COMPLETE {k} {parity} ') and a[-1].startswith('seconds ')
            assert once(a,'mesh ').startswith(f'mesh {n} {m} ')
            assert once(a,'nodes ').startswith(f'nodes {2*n*m-1} ')
            assert once(a,'leaf ').startswith(f'leaf {n*m} ')
            key=f'result {k} {parity} '
            one=once(rows,key)
            if k in (1,2,12): print(one)
    print('24 complete rotation and off-mesh comparisons, both parities')

def chart_tables(groups):
    d=E/'flux'
    with TemporaryDirectory(dir=E,prefix='verify-') as tmp:
        work=Path(tmp)
        for src in d.iterdir():
            if src.is_file() and src.suffix in ('.py','.h','.c','.cpp','.sh','.npz','.inc','.txt'):
                (work/src.name).symlink_to(src.resolve())
        out=work/'proof'
        out.mkdir()
        for group in groups:
            circle=group=='circles'
            for i in range(115,137) if circle else range(115):
                p=d/'proof'/f'chart-{i}.txt'
                (out/p.name).symlink_to(p.resolve())
            summary=run(work,'gather_charts.py',group)
            assert summary==(d/'proof'/f'gather-{group}.txt').read_text().splitlines()
            if not circle:
                logs=[f'proof/{k}_a.log' for k in ('inside','side','across','anchor')]
                run(work,'ring_tables.py','a','proof/prices_a.txt','proof/long_a.txt',*logs)
        # Require the tables read by the spatial check to be exactly
        # those produced from the full set of chart computations.
        tables=['circles_a.txt']
        records=['compare_a.log','off-27.txt']
        if 'central' in groups:
            tables.extend(['prices_a.txt','long_a.txt'])
            records.extend(['central_a.log','side_direct_a.log','collar_a.log'])
        for name in tables:
            assert (out/name).read_bytes()==(d/'proof'/name).read_bytes(),name
        for name in records:
            (out/name).symlink_to((d/'proof'/name).resolve())
        # Central checks the hashes of the four regenerated worker logs.
        # The original density binary is scratch. Use the digest already
        # joined to the full off-axis and side records by flux().
        z=run(work,sys.executable,'-B','-c',
              'import finish_flux as f; f.circles(archive=True)'+
              ('; f.central()' if 'central' in groups else ''))
        assert z[:3]==(d/'proof/finish-circles.txt').read_text().splitlines()
        return z

def charts():
    z=chart_tables(('central','circles'))
    assert 'all 10 shifted barriers, distance >93, high moments <269' in z
    assert z==complete(E/'flux/proof/finish.txt','COVER OK a')
    print('137 observation jobs, paired charts, shifted barriers and rectangle cover passed')
