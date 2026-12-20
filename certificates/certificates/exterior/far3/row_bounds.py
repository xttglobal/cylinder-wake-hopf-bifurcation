"""Run from tools/far3, with assertions. Local q and the effective q_e.
Read precisely the files used for the covers in whole.sh.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import resource,time,math
from fractions import Fraction as F
from bisect import bisect_left,bisect_right
from cover import covered,merge

def check_cover(files,lo,hi,g,aux=None):
    intervals=[]
    for group in files:
        iv,bad,n=covered(group.split('+'),g,aux,True)
        assert bad==0 and n>0
        intervals+=iv
    assert any(p<=lo and q>=hi for p,q in merge(intervals))
    for group in files:
        for name in group.split('+'):
            with open(name) as stream:
                for s in stream:
                    w=s.split()
                    if w[:1]!=['C']:continue
                    assert w[10]=='|' and len(w)>=16
                    r,R,a,b=(F(float(w[j])) for j in (1,2,4,5))
                    assert lo<=r<R<=hi and 0<=a<=b
                    rows=[F(x)+F(6,100000) for x in w[11:16]]
                    assert max(rows)<=F(w[6])+F(12,100000)
                    yield r,R,int(w[3]),a,b,rows,F(w[6])+F(6,1000000)

def args():
    a=[]
    for line in open('whole.sh').read().replace('\\\n',' ').splitlines():
        parts=line.split()
        if parts[:2]!=['python3','cover.py']:continue
        if '.77' not in parts:continue
        a.append(parts[parts.index('.77')+4:])
    assert len(a)==4
    return a
# Include both endpoints of each cell. Intersecting only at a common
# partition boundary need not be counted in both adjacent open parts.
def intersect(edges,l,u):
    return range(max(0,bisect_right(edges,l)-1),min(len(edges)-1,bisect_left(edges,u)))
radii=[1600,F('1600.0051'),F('1600.02'),F('1600.05'),F('1600.15'),1601,1605,1620,1680,1850,2600,4000,6400,20000,10**5,10**6,10**8,10**9,10**11]
angles=[0,1,2,3,5,10,20,40,100,500,10**8]
def profiles():
    allowed=F('.77')
    cells=[[[F(0)]*5 for a in angles[:-1]] for r in radii[:-1]]
    # Strip up through the first represented radius. Whole.sh checks
    # the overlapping radial bridge at 1600.005.
    cells[0]=[[F('.34')]*5 for a in angles[:-1]]
    sq=[a*a for a in angles]
    for n,files in enumerate(args()):
        l,h=(F(float('1600.005')),6400) if n<2 else (6400,10**11)
        count=0
        for r,R,k,a,b,v,full in check_cover(files,l,h,allowed,F('.92') if n<2 else None):
            assert k in (0,1)
            count+=1
            ll,hh=(a*a,b*b) if k==0 else (a*a*r*F('11.72'),b*b*R*F('11.745'))
            assert hh<=sq[-1]
            for i in intersect(radii,r,R):
                for j in intersect(sq,ll,hh):
                    cells[i][j]=[max(old,min(allowed,new,full)) for old,new in zip(cells[i][j],v)]
        print('covered pass',n,'cells',count)
    for i,row in enumerate(cells):
        for j,v in enumerate(row):
            if not min(v):
                assert angles[j]**2>F('3.142')**2*F('11.745')*radii[i+1]
                row[j]=[allowed]*5
    return cells
def main():
    start=time.time();cells=profiles()
    for i,row in enumerate(cells):
        for j,cell in enumerate(row):
            # Round q up to 0.001. This table defines q_k and beta.
            print('q',radii[i],radii[i+1],angles[j],angles[j+1],*[math.ceil(1000*v) for v in cell])
    edges=[6400,10**6,10**8,10**11,10**12,10**13,107*10**13]
    peak=[F(0)]*(len(edges)-1)
    for c in 'ab':
        files=['runs/'+c+'_qe'+str(i)+'.txt' for i in [1,2,3]]
        for r,R,_,a,b,v,e in check_cover(files,edges[0],edges[-1],F('.15')):
            for i in intersect(edges,r,R):peak[i]=max(peak[i],e)
    # 1e6..1e8 extracted directly from the two passes.
    mid=max(max(v) for v in cells[radii.index(10**6)])
    assert mid<=F('.28')
    # Above 1e11 use the transverse moment lemma with decreasing beta^2.
    # In that proof the bound .83 scales at least inversely with radius.
    def qf(factor,root):
        assert root**2>=F('.83')/factor and F('1.285')**2>F('1.65')
        return F('.15')+F('.08')*F('1.001')*(F('1.001')*F('1.285')+root)**2
    q=[F('.77'),F('.28'),F('.77'),qf(1,F('.912')),qf(10,F('.289')),qf(100,F('.092'))]
    # Above the certificate range the exterior-source tail is .126.
    peak.append(F('.126'));q.append(q[-1])
    ok=True
    for r,b,c in zip(edges,peak,q):
        v=F('.23')*b/(1-c)
        print('r',r,'exterior',float(b),'all',float(c),'effective',float(v))
        assert v<=F('.047')
        if v>F('.04'):ok=False
    assert not ok
    print('elapsed',time.time()-start,'peak KiB',resource.getrusage(0).ru_maxrss)
    print('END OK .047   CONTROL .040 NOT-OK')
if __name__=='__main__':main()
