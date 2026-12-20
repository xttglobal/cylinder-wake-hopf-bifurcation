"""Extract only the target mesh and steering data. Verify coverage and all caps
independently of the values that produced this mesh. Run with assertions."""
from collections import defaultdict
from fractions import Fraction as F
from zipfile import ZipFile
from pathlib import Path
import hashlib
from row_bounds import radii,angles,intersect
from cover import pieces,merge,PI_HI,K1
assert __debug__
BRIDGE=F(float('1600.005'))
REGIONS=[
    (BRIDGE,F('1600.00501'),['ring']),
    (BRIDGE,6400,['n1+n1t','n2+n2t','n2b','d20','d20b','d80','d250','d1000','d1000b','d2400','d4800']),
    (6400,10**11,['o1','o2','o3','o4','o5p','o7lo']),
    (BRIDGE,1601,['ee_ring']),
    (1601,6400,['ee_ann']),
    (6400,107*10**13,['qe1','qe2','qe3'])]
MODES={t:j for j,(_,_,parts) in enumerate(REGIONS) for g in parts for t in g.split('+')}
Q={}
for line in open('../runs/local_rows.txt'):
    w=line.split()
    if w[:1]==['q']:
        r,R,a,b=map(F,w[1:5])
        i,j=radii.index(r),angles.index(a)
        assert R==radii[i+1] and b==angles[j+1] and (i,j) not in Q and len(w)==10
        Q[i,j]=list(map(int,w[5:]))
assert len(Q)==180==(len(radii)-1)*(len(angles)-1) and all(0<min(v)<=max(v)<=770 for v in Q.values())
assert radii[0]==1600 and radii[1]>=BRIDGE and radii[-1]==10**11
assert angles[0]==0 and min(min(Q[0,j]) for j in range(len(angles)-1))>=340
assert K1*10**11*PI_HI**2<angles[-1]**2
SQ=[a*a for a in angles]
EEDGES=[6400,10**6,10**8,10**11,10**12,10**13,107*10**13]
EPRICE=[12,112,39,60,80,142]
def prices(j,r,R,k,a,b):
    # Units of 1/10000. K is the exact closed binary64 interval.
    if j==0:return [1700,2380,1610,100,880]+[2810]*5
    if j==3:return [6]*5
    if j==4:return [24]*5
    if j==5:return [10*min(EPRICE[i] for i in intersect(EEDGES,r,R))]*5
    l,h=(a*a,b*b) if k==0 else (a*a*r*min(F('11.72'),F(11.72)),b*b*R*K1)
    assert 0<=l<h<=SQ[-1]
    limits=[Q[u,v] for u in intersect(radii,r,R) for v in intersect(SQ,l,h)]
    assert limits
    return [10*min(c) for c in zip(*limits)]+([9200]*5 if j==1 else [])

def compile_as(t):
    return 'near' if t=='ring' or t.startswith('n') else 'cut' if MODES[t]>=3 else 'far'

def parse(s):
    t,x,y,k,a,b,n,tau,*p=s.split()
    k=int(k)
    r,R,a,b=map(lambda v:F(float(v)),(x,y,a,b))
    j=MODES[t]
    assert REGIONS[j][0]<=r<R and k in (0,1) and 0<=a<b
    assert R<=max(F(float(REGIONS[j][1])),REGIONS[j][1]) and 2*R<3*r
    assert b<=F(3.1415926535897936) if k else b*b<=F('.063')*F('11.72')*r
    assert list(map(int,p))==prices(j,r,R,k,a,b)
    return t,k,(r,R,a,b),int(n)

def validate(streams):
    mesh=defaultdict(list)
    counts=defaultdict(int)
    for mode,lines in streams:
        for s in lines:
            t,k,cell,n=parse(s)
            assert compile_as(t)==mode
            mesh[t,k].append(cell)
            counts[mode]+=n
    for lo,hi,regions in REGIONS:
        iv=[]
        for g in regions:
            def chart(k):
                return pieces([c for t in g.split('+') for c in mesh[t,k]],None if k==0 else PI_HI)
            ch1=chart(1)
            for x,y,ok,a,Q0,_ in chart(0):
                if not ok or a>0:continue
                for u,v,good,t,_,_ in ch1:
                    if good and max(u,x)<min(y,v) and t*t*K1*min(y,v)<=Q0*Q0:
                        iv.append((max(u,x),min(y,v)))
        assert any(x<=lo and y>=hi for x,y in merge(iv)),(lo,hi,merge(iv))
        print('cover',regions[0],float(lo),float(hi))
    print('targets',sum(map(len,mesh.values())),'source predictors',dict(counts),sum(counts.values()))
    assert EEDGES[0]==6400 and EEDGES[-1]>=10**15 and max(EPRICE)<=150
    assert len(EPRICE)==len(EEDGES)-1 and EEDGES==sorted(set(EEDGES))
    print('Q bins',len(Q),'bound',max(max(row) for row in Q.values()),'in thousandths')

if __name__=='__main__':
    with ZipFile('enclosed_mesh.zip') as z:
        validate((key.split('_')[1],z.read(key).decode().splitlines()) for key in z.namelist())
    print('sha256',hashlib.sha256(Path('enclosed_mesh.zip').read_bytes()).hexdigest())
