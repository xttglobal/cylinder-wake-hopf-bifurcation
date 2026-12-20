"""Convert certified annular V rows to the initial bounds for the return.

One verified partition is enough. Each gap uses the two global caps of
the exterior comparison on I'. The final replay reads the packed spatial
archive. Pass --live for the working directory.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
import argparse, hashlib, math, os, io, re
from pathlib import Path
from zipfile import ZipFile
from return_rows import ROOT, RADII, ANGLES
if not __debug__: raise RuntimeError('assertions required')

def refine(edges,n):
    return [l+(h-l)*i/n for l,h in zip(edges,edges[1:]) for i in range(n)]+[edges[-1]]

def snapshot(path):
    # Use the exterior verifier's own deterministic container. The exact
    # cover and all prices are checked on rereading it below. The selection
    # of which partial jobs to save need not be trusted.
    from enclosed_check import pack,fields
    from enclosed_refine import STRIDE
    wanted=range(27,57)
    items=[]
    for p in Path('checks').glob('*.log'):
        m=re.fullmatch(r'(spatial|refine[0-9]+)-([0-9]+)',p.stem)
        if not m:continue
        run,j=m[1],int(m[2])
        if run=='spatial':
            if j not in wanted:continue
        else:
            with ZipFile(run+'.zip') as z:
                job=z.read(z.namelist()[j]).decode().splitlines()
                if not any(int(fields(t)[3])//STRIDE in wanted for t in job):continue
        if b'LINK OK ' in p.read_bytes():items.append(p)
    pack(path,items)

def table(archive,n):
    from enclosed_check import MESH,read_member,fields,inside
    from balance_check import corrections
    from enclosed_refine import STRIDE,gaps
    from enclosed_cells import parse
    from row_bounds import intersect
    from cover import K1,PI_HI,pieces,merge
    rads,angs=refine(RADII,n),refine(ANGLES,n)
    sq=[F(u)**2 for u in angs]
    rows=[[[0]*5 for _ in angs[:-1]] for _ in rads[:-1]]
    mesh=defaultdict(list)
    stats=Counter()
    def add(box,k,values):
        r,R,a,b=map(F,box)
        if R<=1800:return
        assert r<R<=6400 and 0<=a<b and k in (0,1)
        l,h=(a*a,b*b) if k==0 else (a*a*r*min(F('11.72'),F(11.72)),b*b*R*K1)
        assert h<=sq[-1] and len(values)==5 and 0<min(values)<=max(values)<=920
        for i in intersect(rads,r,R):
            for j in intersect(sq,l,h):
                rows[i][j]=list(map(max,rows[i][j],values))

    regions=['d250','d1000','d1000b','d2400','d4800']
    parents={}
    footprint=defaultdict(list)
    def collect(key,data,log,codes):
        lines=log[:log.rfind(b'\n')+1].splitlines()
        records=(s.decode().split() for s in lines if s.startswith(b'V '))
        delta=defaultdict(lambda:[F(0)]*10,
             {i:errors[divmod(code,STRIDE)] for i,code in codes.items()})
        for (i,x,*_),w in zip(read_member(key,data,log,extra=delta),records,strict=True):
            if i not in codes:continue
            assert len(w)==20 and i==int(w[1])
            code=codes[i]
            footprint[code].append(x)
            v=[math.ceil(1000*(F(float.fromhex(u))+delta[i][j]))
               for j,u in enumerate(w[15:20],5)]
            add(x,parents[code][1],v)
            stats['actual']+=1

    with ZipFile(MESH) as z:
        keys=z.namelist()
        assert len(set(keys))==len(keys)
        errors=dict(corrections(z))
        for m,key in enumerate(keys):
            data=z.read(key)
            boxes={}
            for i,t in enumerate(data.decode().splitlines()):
                name,k,box,_,cap=fields(t)
                if name not in regions:continue
                assert key==f'{m:03}_far'
                mesh[name,int(k)].append(parse(t)[2])
                if box[1]>1800:
                    assert cap[5:]==['9200']*5
                    assert i<STRIDE
                    boxes[i]=code=m*STRIDE+i
                    parents[code]=(box,int(k),name,cap)
            if not boxes:continue
            member=f'spatial-{m}.log'
            if archive:
                log=archive.read(member) if member in archive.namelist() else b''
            else:
                p=Path('checks',member)
                log=p.read_bytes() if p.exists() else b''
            if log and (archive or b'LINK OK ' in log):
                collect(key,data,log,boxes)
    refinements=([s for s in archive.namelist() if s.endswith('.zip')] if archive
                 else sorted(p.name for p in Path('.').glob('refine*.zip')))
    for filename in refinements:
        assert filename.startswith('refine')
        run=filename[:-4]
        src=io.BytesIO(archive.read(filename)) if archive else filename
        with ZipFile(src) as z:
            assert len(z.namelist())==len(set(z.namelist()))
            for m,key in enumerate(z.namelist()):
                data=z.read(key)
                codes={}
                for i,t in enumerate(data.decode().splitlines()):
                    name,k,box,n,cap=fields(t)
                    code=int(n)
                    if code not in parents:continue
                    orig,chart,tag,caps=parents[code]
                    assert (chart,tag,caps)==(int(k),name,cap)
                    inside(box,orig)
                    codes[i]=code
                if not codes:continue
                member=f'{run}-{m}.log'
                if archive:
                    if member not in archive.namelist():continue
                    log=archive.read(member)
                else:
                    path=Path('checks',member)
                    if not path.exists():continue
                    log=path.read_bytes()
                    if b'LINK OK ' not in log:continue
                collect(key,data,log,codes)
    for code,(box,k,_,cap) in parents.items():
        stats['primary']+=1
        for gap in gaps(box,footprint[code]):
            price=[]
            for x in cap[:5]:
                s=F(int(x),10)**2*(6400/F(gap[0]))**3
                price.append(min(920,1+math.isqrt((s.numerator-1)//s.denominator)))
            add(gap,k,price)
            stats['fallback']+=1
    def covers(names):
        iv=[]
        for name in names:
            ch=pieces(mesh[name,1],PI_HI)
            for x,y,ok,a,Q0,_ in pieces(mesh[name,0],None):
                if not ok or a>0:continue
                for u,v,good,t,_,_ in ch:
                    if good and max(u,x)<min(y,v) and t*t*K1*min(y,v)<=Q0*Q0:
                        iv.append((max(u,x),min(y,v)))
        return any(x<=1800 and y>=6400 for x,y in merge(iv))
    assert covers(regions) and not covers([s for s in regions if s!='d1000b'])
    for i,band in enumerate(rows):
        for j,vec in enumerate(band):
            if not min(vec):
                assert sq[j]>PI_HI**2*K1*rads[i+1]
                band[j]=[920]*5
                stats['empty']+=1
    print('exact parent cover, omitted d1000b rejected',dict(stats))
    header=['constexpr double '+k+'[] = {'+', '.join(map(str,e))+'};'
            for k,e in [('radii',rads),('angles',angs)]]
    header.append('constexpr int prices[][%d][5] = {'%(len(angs)-1))
    for band in rows:
        header.append('  {')
        for vec in band:
            header.append('    {'+', '.join(map(str,vec))+'},')
        header.append('  },')
    return ('\n'.join(header)+'\n};\n').encode()

def main():
    p=argparse.ArgumentParser()
    src=p.add_mutually_exclusive_group()
    src.add_argument('--archive',type=Path)
    src.add_argument('--snapshot',type=Path)
    src.add_argument('--live',action='store_true')
    p.add_argument('--refine',type=int,choices=(1,2,4),default=4)
    p.add_argument('--write',type=Path)
    args=p.parse_args()
    old=Path.cwd()
    os.chdir(ROOT)
    if args.snapshot:
        snapshot(old/args.snapshot)
        args.archive=args.snapshot
    if not args.live and not args.archive:
        args.archive=Path('runs/verified/return-input.zip')
    if args.archive:
        with ZipFile(old/args.archive) as archive:
            assert len(archive.namelist())==len(set(archive.namelist()))
            result=table(archive,args.refine)
    else:result=table(None,args.refine)
    os.chdir(old)
    print('return profile',len(result),'bytes',hashlib.sha256(result).hexdigest())
    if args.write:args.write.write_bytes(result)
    else:
        assert result==Path('data/verified_rows.h').read_bytes()
        print('PASS')
if __name__=='__main__':main()
