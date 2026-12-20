"""Construct smaller jobs where a first spatial pass left gaps.

The generated meshes are hints. enclosed_check.py verifies every resulting
leaf against the original mesh and tests closed rectangle coverage afresh.
"""
import math,sys
from collections import defaultdict
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
assert __debug__
STRIDE=100000
def gaps(box,cells):
    """Return rectangles still uncovered. All endpoints are binary64
    numbers, all decisions use only order, with no arithmetic tolerance."""
    r,R,a,b=box
    edges={r,R}
    for l,h,p,q in cells:
        assert r<=l<h<=R and a<=p<q<=b
        edges.update((l,h))
    x=sorted(edges)
    for u,v in zip(x,x[1:]):
        y=a
        for p,q in sorted((p,q) for l,h,p,q in cells if l<=u and h>=v):
            if p>y:yield u,v,y,p
            y=max(y,q)
        if y<b:yield u,v,y,b

def grid(a,b,d):
    n=math.ceil((b-a)/d)
    t=[a]+[a+(b-a)*i/n for i in range(1,n)]+[b]
    return zip(t,t[1:])

def steer(box):
    r,R,a,b=box
    # Near the corner of h_1 the radial derivative may jump by .003.
    for c in (1701.44,1701.72):
        if r<c<R:
            yield from steer((r,c,a,b))
            yield from steer((c,R,a,b))
            return
    if R<=1680:
        # Last three velocity bins before the 1680 break.
        for x,y in grid(r,R,.88 if a<.17 else 1.95):
            for u,v in grid(a,b,.017 if a<.17 else .05):
                tau=1.05e-8 if a<.17 else 6.0e-8
                yield x,y,u,v,tau,round(1070000*math.sqrt(1.05e-8/tau))
        return
    room=1+.34*max(0,1701.59-R)+.018*max(0,r-1701.59)+14*a*a
    for x,y in grid(r,R,(1.52 if r<1710 else 1.92)*room):
        for u,v in grid(a,b,(.016 if r<1710 else .0185)*room):
            tau=min(6.e-7,1.13e-8*room*room)
            pred=round(1030000*math.sqrt(1.13e-8/tau))
            yield x,y,u,v,tau,pred

def main():
    # For interrupted jobs pass names like spatial-17 or refine1-4.
    # Planned refinement rectangles are never used by the verifier.
    # Count them here only to avoid duplication while they are queued.
    tag=sys.argv[1]
    ended=set(sys.argv[2:])
    assert tag.startswith('refine') and not Path(tag+'.zip').exists()
    accepted=defaultdict(list)
    todo=set()
    for p in [Path('enclosed_mesh.zip')]+sorted(Path('.').glob('refine*.zip')):
        kind='spatial' if p.stem=='enclosed_mesh' else p.stem
        with ZipFile(p) as z:
            for m,key in enumerate(z.namelist()):
                mesh=z.read(key).decode().splitlines()
                def code(i):return int(i)+m*STRIDE if kind=='spatial' else int(mesh[int(i)].split()[6])
                f=Path('checks')/f'{kind}-{m}.log'
                data=f.read_bytes() if f.exists() else b''
                lines=data[:data.rfind(b'\n')+1].decode(errors='replace').splitlines()
                done=any(l.startswith('worker rc ') for l in lines) or f.stem in ended
                if f.stem in ended:ended.remove(f.stem)
                failed=set()
                for l in lines:
                    c=l.split()
                    if not c:continue
                    if c[0]=='MISS':failed.add(int(c[1]))
                    if c[0]=='V' and len(c) in (15,20):
                        accepted[code(c[1])].append(tuple(float.fromhex(c[j]) for j in (3,4,6,7)))
                for i,t in enumerate(mesh):
                    if done or i in failed:todo.add(code(i))
                    elif kind!='spatial':
                        c=t.split()
                        accepted[code(i)].append(tuple(float(c[j]) for j in (1,2,4,5)))
    assert not ended,ended
    jobs=defaultdict(list)
    with ZipFile('enclosed_mesh.zip') as z:
        lastkey=None
        for label in sorted(todo):
            m,i=divmod(label,STRIDE)
            key=z.namelist()[m];mode=key.split('_')[1]
            if i==0 or key!=lastkey:master=z.read(key).decode().splitlines()
            lastkey=key
            t,r,R,k,a,b,n,tt,*p=master[i].split()
            count=0
            for box in gaps(tuple(map(float,(r,R,a,b))),accepted[label]):
                if k=='0' and 1640<float(r)<2100 and float(a)<.65:cells=steer(box)
                elif t=='o7lo' and label==63*STRIDE+71:
                    # Last radial quarter of the tilted far bin. Successful
                    # neighbours used widths 4.45e7 and 36.2, tau ~4.5e-5.
                    l,h,alo,ahi=box
                    cells=[(x,y,u,v,1.9e-5,44000)
                           for x,y in grid(l,h,4.46e7) for u,v in grid(alo,ahi,36.21)]
                else:cells=[(*box,float(tt),int(n)*(3 if k=="0" and float(a)<3 else 2))]
                for x,y,u,v,tau,pred in cells:
                    line=' '.join(map(str,[t,x,y,k,u,v,label,tau,*p]))+'\n'
                    jobs[mode].append((pred,line))
                    count+=1
            if count:print('repair',m,i,count)
    num=total=0
    with ZipFile(tag+'.zip','w') as z:
        for mode,js in jobs.items():
            while js:
                lines=[];cost=0
                while js and (not lines or cost+js[0][0]/2<5800000):
                    pred,line=js.pop(0)
                    lines.append(line)
                    cost+=pred
                assert lines
                key=f'{num:03}_{mode}'
                print('batch',key,len(lines),cost)
                z.writestr(ZipInfo(key),''.join(lines),compress_type=ZIP_DEFLATED)
                total+=cost;num+=1
    print('total',num,total)

if __name__=='__main__':main()
