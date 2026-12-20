"""A short list of full-kernel knots per worker. Keep proposals in a
temporary directory. Only their verified bounds are used downstream.
"""
import decimal as D, tempfile, subprocess, sys
def grid(first,last,step):
    return [str((D.Decimal(step)*i).exp()) for i in range(first,last+1)]
def blocks(start,n,stride):
    return [(i,i+stride) for i in range(start,n,stride)]
def panel(a,h,ns,kind,size=7):
    return [(str(a),str(h),[d+':'+kind for d in ns[i:j]]) for i,j in blocks(0,len(ns),size)]
radii=grid(-46,37,'.145')
jobs={'inside':sum((panel(a,'.3001',radii,'pair') for a in ('.3','.9','1.5')),[])}
jobs['innerbulk']=jobs['inside'][:16]+jobs['inside'][17:]
transverse=grid(-17,24,'.24')
def across():
    for i in range(6):
        seq=[d+(':rest' if j in (0,10,16) else ':cross') for j,d in enumerate(transverse,-17)]
        for j,k in blocks(0,len(seq),7):
            yield str((2*i+1)*D.Decimal('.365')),'.3651',seq[j:k]
jobs['across']=list(across())
jobs['acrossbulk']=jobs['across'][:10]+jobs['across'][11:]
jobs['anchor']=panel('4.79','.4101',[transverse[i+17] for i in (0,10,16)],'values')
lateral=[('2.175','.3751',0),('3.215','.6651',7),('4.55','.6701',21)]
jobs['side']=sum((panel(a,h,radii[skip:],'pair') for a,h,skip in lateral),[])
jobs['sidebulk']=[row for i,row in enumerate(jobs['side']) if i not in (5,29)]
# Member 29 on the widest arc left too little room in (2).
jobs['outer']=sum((panel(a,'.3351',radii[21:],'pair') for a in ('4.215','4.885')),[])
# At d=32.46 even the knot price on the 3.215 arc can exceed 24.25.
# Keep the original arc from i=-39 to -5. Replace it for i>=-4.
jobs['middle']=sum((panel(a,'.3326',radii[42:],'pair') for a in ('2.8825','3.5475')),[])
jobs['flanks']=jobs['side'][:17]+jobs['middle']+jobs['outer']
if __name__=='__main__':
    key,build,idx=sys.argv[1:]
    work=jobs[key]
    if idx=='count':
        print(key,len(work),sum(len(ds) for _,_,ds in work));sys.exit()
    a,h,ds=work[int(idx)]
    assert build in ('a','b')
    with tempfile.TemporaryDirectory(dir='../runs') as out:
        cmd=['sh','wake.sh',out,build,'10',a,h,*ds]
        print(*cmd,flush=True)
        subprocess.run(cmd,check=True)
