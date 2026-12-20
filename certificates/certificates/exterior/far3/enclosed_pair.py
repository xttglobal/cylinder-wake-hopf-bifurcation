"""AVX2 version of one spatial job, with two halves per derivative vector."""
import os,sys,subprocess as sp,hashlib,time,resource,tempfile,shutil,re
from pathlib import Path
from zipfile import ZipFile
assert __debug__

def source(mode):
    file='near3.cpp' if mode=='near' else 'far3.cpp'
    engine=Path(file).read_text()
    i=engine.index('typedef double v8')
    j=engine.index('struct V{v8 lo,hi;};')
    assert engine[i:j]=="""typedef double v8 __attribute__((vector_size(64)));
typedef long m8 __attribute__((vector_size(64)));
static inline void vnan(v8 a,v8 b){m8 m=(a!=a)|(b!=b);long s=0;for(int i=0;i<8;i++)s|=m[i];if(s)feraiseexcept(FE_INVALID);} // a NaN is rejected by the flag test
static inline v8 vmin(v8 a,v8 b){vnan(a,b);return a<b?a:b;}
static inline v8 vmax(v8 a,v8 b){vnan(a,b);return a>b?a:b;}
static inline v8 vabs(v8 a){return a>0?a:-a;}
"""
    body=engine[:i]+Path('enclosed_pair.inc').read_text()+engine[j:]
    return Path('enclosed.cpp').read_text().replace('#include "'+file+'"',body).encode()

def digest(data):return hashlib.sha256(data).hexdigest()
if __name__=='__main__':
    a=time.monotonic()
    which,name,htab,k2tab,cpp,header,far,near,inc=sys.argv[1:]
    assert [cpp,header,far,near,inc]==['enclosed.cpp','enclosed.h','far3.cpp','near3.cpp','enclosed_pair.inc']
    assert which=='B'
    index=int(os.environ.get('MEMBER','0'))
    with ZipFile(name) as z:
        key=z.namelist()[index]
        i,mode=key.split('_')
        assert int(i)==index
        data=z.read(key)
    # TARGETS=n runs only the first n targets of the member (a worker stopped after target n-1)
    first=os.environ.get('TARGETS')
    run_data=data if first is None else b''.join(data.splitlines(True)[:int(first)])
    code=source(mode)
    cmd=['clang++','-O3','-ffp-exception-behavior=maytrap'] if shutil.which('clang++') else ['g++','-O3','-mno-fma']
    print('build',which,key,sp.check_output(cmd[:1]+['--version'],text=True).splitlines()[0])
    for path in [htab,k2tab,cpp,header,far,near,inc]:
        print(path,digest(Path(path).read_bytes()))
    print('mesh',digest(data),'cells',len(data.splitlines()))
    if first is not None:print('first',int(first),'targets')
    print('paired source',digest(code))
    with tempfile.TemporaryDirectory(dir='.') as where:
        tmp=os.path.relpath(where)
        exe=tmp+'/member'
        program=Path(tmp)/'paired.cpp'
        program.write_bytes(code)
        cmd+=['-std=c++17','-Wno-psabi','-ffp-contract=off','-mavx2']
        cmd+={'near':['-DNEAR'],'cut':['-DRECUT'],'far':[]}[mode]+['-I.',str(program),'-o',exe]
        print(' '.join(cmd),flush=True)
        sp.run(cmd,check=True)
        extern=sp.check_output(['nm','-u',exe],text=True)
        assert not re.search(r'\b(?:sin|cos|sincos|pow|log|log1p|exp|hypot)(?:@|\b)',extern),extern
        print('LINK OK',digest(Path(exe).read_bytes()),flush=True)
        run=sp.run([exe,htab,k2tab],input=run_data)
        print('worker rc',run.returncode,'seconds',round(time.monotonic()-a,2),'peak KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        sys.exit(run.returncode)
