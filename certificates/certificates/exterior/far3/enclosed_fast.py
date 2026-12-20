"""One member of the spatial comparison with enclosed elementary calls."""
import os,sys,subprocess as sp,hashlib,time,resource,tempfile,shutil,re
from pathlib import Path
from zipfile import ZipFile
assert __debug__
a=time.monotonic()
which,name,htab,k2tab,cpp,header,far,near=sys.argv[1:]
assert [cpp,header,far,near]==['enclosed.cpp','enclosed.h','far3.cpp','near3.cpp']
index=int(os.environ.get('MEMBER','0'))
with ZipFile(name) as z:
    key=z.namelist()[index]
    i,mode=key.split('_')
    assert int(i)==index
    data=z.read(key)
if which=='A':
    cmd=['g++','-O3','-mfma']
elif which=='B':
    cmd=['clang++','-O3','-ffp-exception-behavior=maytrap'] if shutil.which('clang++') else ['g++','-O3','-mno-fma']
    if 'avx512f' in Path('/proc/cpuinfo').read_text().split():cmd+=['-mavx512f','-mprefer-vector-width=512']
else:raise ValueError(which)
def digest(data):return hashlib.sha256(data).hexdigest()
print('build',which,key,sp.check_output(cmd[:1]+['--version'],text=True).splitlines()[0])
for path in [htab,k2tab,cpp,header,far,near]:
    print(path,digest(Path(path).read_bytes()))
print('mesh',digest(data),'cells',len(data.splitlines()))
with tempfile.TemporaryDirectory(dir='.') as tmp:
    exe=tmp+'/member'
    cmd+=['-std=c++17','-Wno-psabi','-ffp-contract=off','-mavx2']
    cmd+={'near':['-DNEAR'],'cut':['-DRECUT'],'far':[]}[mode]+[cpp,'-o',exe]
    print(' '.join(cmd),flush=True)
    sp.run(cmd,check=True)
    extern=sp.check_output(['nm','-u',exe],text=True)
    assert not re.search(r'\b(?:sin|cos|sincos|pow|log|log1p|exp|hypot)(?:@|\b)',extern),extern
    print('LINK OK',digest(Path(exe).read_bytes()),flush=True)
    run=sp.run([exe,htab,k2tab],input=data)
    print('worker rc',run.returncode,'seconds',round(time.monotonic()-a,2),'peak KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    sys.exit(run.returncode)
