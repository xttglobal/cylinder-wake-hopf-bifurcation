"""Join the first-band correction to each original target, exactly."""
from fractions import Fraction as F
from pathlib import Path
from zipfile import ZipFile
import gzip,sys
from balance import source,sh
assert __debug__
P=list(map(F,['.081','.16','.016','.013','.014']))
def corrections(z,log='checks/balance.log.gz'):
    path=Path(log)
    data=path.read_bytes()
    rows=(gzip.decompress(data) if path.suffix=='.gz' else data).decode().splitlines()
    assert rows[0]=='program '+sh(source().encode())
    for name in ['enclosed_mesh.zip','enclosed.h','balance.inc','enclosed.cpp','far3.cpp','htab.bin','k2tab.bin']:
        assert name+' '+sh(Path(name).read_bytes()) in rows
    mesh=b''.join(z.read(k) for k in z.namelist() if not k.endswith('_cut'))
    assert 'mesh all-unrestricted '+sh(mesh)+' '+str(len(mesh.splitlines())) in rows
    assert any(' -ffp-contract=off ' in x for x in rows)
    results=[s.split() for s in rows if s.startswith('B ')]
    assert len(results)==len(mesh.splitlines()) and rows[-1].startswith('worker rc 0 ')
    assert rows[-2].startswith('END '+str(len(results))+' targets ')
    j=0;cnt=0;maxima=[F(0)]*10
    for m,key in enumerate(z.namelist()):
        if key.endswith('_cut'):continue
        for i,line in enumerate(z.read(key).decode().splitlines()):
            tag,r,R,k,a,b,n,tau,*caps=line.split()
            _,idx,count,effort,*values=results[j]
            assert int(idx)==j and int(count)>0 and len(values)*5==len(caps)*6
            j+=1;cnt+=int(count)
            W=min(F('.05'),(F(float(R))-1600)/64+F(1,2**40))
            assert 0<W<F(float(r))-1600
            q=[F(0)]*len(caps)
            for l,x in enumerate(values):
                row=(2 if l%6==5 else l%6)+(l//6)*5
                q[row]+=P[row%5]*W/1600*max(F(0),F(float.fromhex(x)))
            for l,x in enumerate(q):maxima[l]=max(maxima[l],x)
            yield (m,i),q
    assert j==len(results)
    print('first band',j,'targets',cnt,'angular cells','archive',sh(data))
    print('maximum separate corrections',*[float(x) for x in maxima])
if __name__=='__main__':
    with ZipFile('enclosed_mesh.zip') as z:
        for key,q in corrections(z,*sys.argv[1:]):pass
