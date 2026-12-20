"""Exact coverage and comparison of the spatial logs, including partial jobs.
Only a full V record proves a rectangle. S (steering), MISS and whole-worker
status are irrelevant to the bound. Assert coverage of *every* original
target by V records, independently of the subdivisions that produced them.
"""
import hashlib,sys,resource,time,io
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
from collections import defaultdict,Counter
from contextlib import ExitStack
from enclosed_cells import validate,compile_as,MODES,REGIONS
from enclosed_refine import STRIDE,gaps
from balance_check import corrections
from enclosed_pair import source as paired
assert __debug__
def sha(data):return hashlib.sha256(data).hexdigest()
FILES=['htab.bin','k2tab.bin','enclosed.cpp','enclosed.h','far3.cpp','near3.cpp']
HASH=[f+' '+sha(Path(f).read_bytes()) for f in FILES]
MESH=Path('enclosed_mesh.zip')

def pack(path,items):
    jobs={}
    for p in items:
        f=Path(p)
        assert f.name not in jobs
        run,idx=f.stem.split('-')
        assert run=='spatial' or run.startswith('refine')
        if run!='spatial':jobs[run+'.zip']=Path(run+'.zip')
        jobs[f.name]=f
    with ZipFile(path,'w') as z:
        for k,p in sorted(jobs.items()):
            z.writestr(ZipInfo(k),p.read_bytes(),compress_type=ZIP_DEFLATED)
    print('packed',len(items),'members',sha(Path(path).read_bytes()))

def fields(t):
    name,r,R,k,a,b,n,tau,*cap=t.split()
    return name,k,tuple(map(float,(r,R,a,b))),n,cap

def inside(x,y):
    l,h,p,q=x
    r,R,a,b=y
    assert r<=l<h<=R and a<=p<q<=b,(x,y)

def read_member(key,mesh,log,control=False,extra=None,row_summary=None):
    # A member run on a prefix of its targets can end in a torn line.
    lines=log[:log.rfind(b'\n')+1].decode(errors='replace').splitlines()
    targets=list(map(fields,mesh.decode().splitlines()))
    assert [s.split()[1:3] for s in lines if s.startswith('build ')]==[['B',key]]
    assert all(h in lines for h in HASH)
    assert f'mesh {sha(mesh)} cells {len(targets)}' in lines
    assert any(s.startswith('LINK OK ') for s in lines)
    mode=key.split('_')[1]
    cmd,=[s.split() for s in lines if s.startswith(('g++ ','clang++ ')) and ' -o ' in s]
    assert cmd[:3] in (['clang++','-O3','-ffp-exception-behavior=maytrap'],
                       ['g++','-O2','-mno-fma'],['g++','-O3','-mno-fma'])
    simd=['-mavx512f','-mprefer-vector-width=512'] if cmd[3]=='-mavx512f' else []
    flags=['-std=c++17','-Wno-psabi','-ffp-contract=off','-mavx2']
    modeflags={'near':['-DNEAR'],'far':[],'cut':['-DRECUT']}[mode]
    if '-I.' in cmd:
        assert cmd[3:-3]==flags+modeflags+['-I.']
        assert cmd[-2]=='-o' and Path(cmd[-3]).name=='paired.cpp'
        assert 'enclosed_pair.inc '+sha(Path('enclosed_pair.inc').read_bytes()) in lines
        assert 'paired source '+sha(paired(mode)) in lines
    else:
        assert cmd[3:-1]==simd+flags+modeflags+['enclosed.cpp','-o']
    assert Path(cmd[-1]).name=='member'
    assert all(len(t)<1023 for t in mesh.splitlines())
    for s in lines:
        if not s.startswith('V '):continue
        v=s.split();i=int(v[1])
        assert 0<=i<len(targets)
        name,k,box,n,cap=targets[i]
        assert v[2]==name and v[5]==k and mode==compile_as(name)
        x=tuple(float.fromhex(v[j]) for j in (3,4,6,7))
        inside(x,box)
        assert int(v[8])>0 and float.fromhex(v[9])>0 and len(v)==10+len(cap)
        worst=F(0);where=None
        for j,(got,limit) in enumerate(zip(v[10:],cap)):
            value=F(float.fromhex(got));upper=F(int(limit),10000)
            if control and i==j==0:upper=F(0)
            assert F(0)<=value<upper,(key,i,j,got,limit)
            if extra is not None:
                value+=extra[i][j]
                assert value<upper,(key,name,i,j,got,limit,float(value),float(extra[i][j]))
            if row_summary is not None:
                index=(MODES[name],j)
                peak,gap=row_summary.get(index,(value,upper-value))
                row_summary[index]=max(peak,value),min(gap,upper-value)
            ratio=value/upper
            if ratio>worst:worst=ratio;where=(key,name,i,j,got,limit)
        yield i,x,int(v[8]),worst,where

def require_cover(box,cells):
    assert cells
    assert not list(gaps(box,cells)),(box,list(gaps(box,cells)))

def complete(key,mesh,log,control=False):
    cells=defaultdict(list);cost=0
    for i,x,n,_,_ in read_member(key,mesh,log,control):
        cells[i].append(x);cost+=n
    for i,t in enumerate(mesh.decode().splitlines()):
        require_cover(fields(t)[2],cells[i])
    return cost

def controls(key,mesh,log):
    for k in range(2):
        damaged=log.replace(b'\nV 0 ',b'\nX 0 ',1) if k==0 else log
        try:complete(key,mesh,damaged,k==1)
        except AssertionError:continue
        raise ValueError('bad control accepted')
    print('missing target and reduced first cap rejected')

def verify(paths,restricted=False):
    start=time.monotonic()
    with ZipFile(MESH) as z,ExitStack() as stack:
        logs={}
        for path in paths:
            archive=stack.enter_context(ZipFile(path))
            for name in archive.namelist():
                assert name not in logs
                logs[name]=archive
            print('archive',path,sha(Path(path).read_bytes()))
        keys=z.namelist()
        assert keys and len(keys)==len(set(keys))
        validate((key.split('_')[1],z.read(key).decode().splitlines()) for key in keys)
        bases={};required=set()
        errors={} if restricted else dict(corrections(z))
        for m,key in enumerate(keys):
            if restricted and not key.endswith('_cut'):continue
            required.add('spatial-'+str(m)+'.log')
            rows=z.read(key).decode().splitlines()
            assert len(rows)<STRIDE and int(key.split('_')[0])==m
            for i,t in enumerate(rows):bases[m*STRIDE+i]=fields(t)
        sources={'spatial':z}
        for f in logs:
            if f.endswith('.zip'):
                assert f.startswith('refine')
                sources[f[:-4]]=stack.enter_context(ZipFile(io.BytesIO(logs[f].read(f))))
        worst=F(0);where=None;calls=0
        footprint=defaultdict(list);counts=Counter();stats=Counter()
        failed=Counter();incomplete=[];primary=defaultdict(list);missed=set()
        assigned=defaultdict(set)
        maxima=defaultdict(F);leaves=Counter();row_summary={}
        for f in logs:
            if f.endswith('.zip'):continue
            assert f.endswith('.log')
            run,k=f[:-4].split('-');m=int(k)
            src=sources[run];key=src.namelist()[m];data=src.read(key);log=logs[f].read(f)
            assert int(key.split('_')[0])==m
            failed[f]=sum(s.startswith(b'MISS ') for s in log.splitlines())
            if not any(s.startswith(b'worker rc ') for s in log.splitlines()):incomplete.append(f)
            codes=[]
            for i,t in enumerate(data.decode().splitlines()):
                name,kind,box,n,cap=fields(t)
                code=m*STRIDE+i if run=='spatial' else int(n)
                bn,bk,bbox,_,bc=bases[code]
                assert (name,kind,cap)==(bn,bk,bc)
                inside(box,bbox)
                codes.append(code)
            if run=='spatial':
                missed.update(codes[int(s.split()[1])] for s in log.splitlines()
                              if s.startswith(b'MISS '))
            else:
                assigned[run].update(codes)
            delta=[]
            for label in codes:
                k0,k1=divmod(label,STRIDE)
                if keys[k0].endswith('_cut'):delta.append([0]*5)
                else:delta.append(errors[k0,k1])
            for i,x,n,score,spot in read_member(key,data,log,extra=delta,row_summary=row_summary):
                footprint[codes[i]].append(x)
                if run=='spatial':primary[codes[i]].append(x)
                calls+=n;counts[run]+=1
                region=MODES[bases[codes[i]][0]]
                leaves[region]+=1
                maxima[region]=max(maxima[region],score)
                if score>worst:worst=score;where=(f,spot)
            stats[run]+=1
            if f in ('spatial-0.log','spatial-80.log'):controls(key,data,log)
        assert stats['spatial']==len(required) and required<=logs.keys()
        for label,base in bases.items():
            try:require_cover(base[2],footprint[label])
            except AssertionError:
                print('missing',divmod(label,STRIDE))
                raise
        if not restricted:
            # Negative control on the union: remove every supplementary
            # record, then determine the exact failed and unvisited sets.
            holes={label for label,base in bases.items()
                   if any(gaps(base[2],primary[label]))}
            assert missed<=holes
            print('without supplements',len(holes),'uncovered targets including',
                  len(missed),'recorded primary misses and',len(holes-missed),'others')
            for run,labels in sorted(assigned.items()):
                redundant=Counter(code//STRIDE for code in labels-holes)
                print(run,'assigned',len(labels),'needed',len(labels&holes),
                      'also covered by primary',dict(sorted(redundant.items())))
        print('jobs',dict(stats),'leaves',dict(counts))
        print('targets missed by the subdivision search',sum(failed.values()),dict(+failed))
        print('members run on a prefix of their targets',len(incomplete),incomplete)
        print(len(required),'primary members',len(bases),'targets',calls,'evaluations on V lines including retries')
        for j,(_,_,names) in enumerate(REGIONS):
            if restricted and j<3:continue
            assert leaves[j]>0
            # The displayed margin is rounded down by integer division.
            num=(1-maxima[j])*10**15
            print('cover',names[0],leaves[j],'leaves, relative slack >=',num.numerator//num.denominator,'e-15')
            if not restricted:
                # Report absolute maxima as well. Indices 5..9 are the weighted rows.
                rows=10 if j<2 else 5
                assert {i for k,i in row_summary if k==j}==set(range(rows))
                room=min(row_summary[j,i][1] for i in range(rows))*10**15
                print('absolute slack >=',room.numerator//room.denominator,'e-15')
                # Uniform room for endpoint continuation, in both full Q tests.
                if j in (1,2):assert room>=10**9
                values=[row_summary[j,i][0]*10**12 for i in range(rows)]
                print('maxima in 1e-12 units, rounded up',
                      *[-((-v.numerator)//v.denominator) for v in values])
        print('max/cap',float(worst),'at',where)
        print('Q source',sha(Path('../runs/local_rows.txt').read_bytes()),'mesh',sha(MESH.read_bytes()))
    print('seconds',round(time.monotonic()-start,2),'peak KiB',resource.getrusage(0).ru_maxrss)
    print('RESTRICTED SOURCES ONLY OK' if restricted else 'END OK')

if __name__=='__main__':
    if sys.argv[1]=='pack':pack(sys.argv[2],sys.argv[3:])
    elif sys.argv[1]=='one':
        _,_,mesh,key,path=sys.argv
        with ZipFile(mesh) as z:data=z.read(key)
        log=Path(path).read_bytes()
        print('calls',complete(key,data,log))
        controls(key,data,log)
    elif sys.argv[1]=='restricted':verify(sys.argv[2:],True)
    else:verify(sys.argv[1:])
