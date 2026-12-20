"""Re-evaluate just the V records in one spatial archive member.

First use enclosed_check.py on the complete archive(s) to verify the
certified domains, the caps, the first-band corrections and the covers.
This additional replay is independent of the old steering searches.
"""
import io,os,resource,shutil,subprocess as sp,sys,tempfile,time
from pathlib import Path
from zipfile import ZipFile
from enclosed_pair import digest,source
assert __debug__

def batches(records,targets):
    """Steering weights update after V, reset after MISS and on tag changes."""
    batch=[]
    for line in records:
        c=line.split()
        if not c:continue
        if c[0]=='MISS' and batch:
            yield batch
            batch=[]
        if c[0]!='V':continue
        row=targets[int(c[1])]
        assert c[2]==row[0] and c[5]==row[3] and len(c)==len(row)+2
        # Position 6 in a mesh row is the ignored prediction, never a cap.
        text=' '.join(c[2:8]+['0',c[9]]+row[8:])+'\n'
        batch.append((text,c))
    if batch:yield batch

def main():
    start=time.monotonic()
    run,archive,mesh,htab,k2tab,*paths=sys.argv[1:]
    assert paths==['enclosed.cpp','enclosed.h','far3.cpp','near3.cpp','enclosed_pair.inc','enclosed_pair.py']
    m=int(os.environ.get('MEMBER','0'))
    with ZipFile(archive) as z:
        filename=f'{run}-{m}.log'
        record=z.read(filename)
        print(filename,digest(record))
        data=Path(mesh).read_bytes() if run=='spatial' else z.read(run+'.zip')
    with ZipFile(io.BytesIO(data)) as z:
        key=z.namelist()[m]
        mode=key.split('_')[1]
        data=z.read(key)
    lines=record[:record.rfind(b'\n')+1].decode(errors='replace').splitlines()
    assert any(l.startswith('build B '+key+' ') for l in lines)
    assert 'mesh '+digest(data)+' cells '+str(len(data.splitlines())) in lines
    for path in [htab,k2tab,*paths]:
        info=path+' '+digest(Path(path).read_bytes())
        print(info)
        if path in [htab,k2tab,*paths[:4]]:assert info in lines
    targets=[l.split() for l in data.decode().splitlines()]
    cmd=['clang++','-O3','-ffp-exception-behavior=maytrap'] if shutil.which('clang++') else ['g++','-O3','-mno-fma']
    cmd+=['-std=c++17','-Wno-psabi','-ffp-contract=off','-mavx2']
    cmd+={'near':['-DNEAR'],'cut':['-DRECUT'],'far':[]}[mode]
    with tempfile.TemporaryDirectory(dir='.') as where:
        tmp=os.path.relpath(where)
        exe=tmp+'/member'
        cpp=Path(tmp)/'paired.cpp'
        cpp.write_bytes(source(mode))
        cmd+=['-I.',str(cpp),'-o',exe]
        print(' '.join(cmd),flush=True)
        sp.run(cmd,check=True)
        leaves=calls=0
        for batch in batches(lines,targets):
            stdin=''.join(t for t,_ in batch).encode()
            result=sp.check_output([exe,htab,k2tab],input=stdin).decode().splitlines()
            assert len(result)==len(batch)+1
            assert result[-1].startswith(f'END {len(batch)} targets 0 missed ')
            for i,(_,ref) in enumerate(batch):
                got=result[i].split()
                assert got[:2]==['V',str(i)]
                # Only the line number and work including previous trials can differ.
                assert (got[2:8],got[9:])==(ref[2:8],ref[9:]),(filename,i,got,ref)
                leaves+=1;calls+=int(got[8])
        assert leaves>0 and leaves==sum(l.startswith('V ') for l in lines)
    print('seconds',round(time.monotonic()-start,2),'peak KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    print(filename,leaves,'V records match exactly in',calls,'calls')
if __name__=='__main__':main()
