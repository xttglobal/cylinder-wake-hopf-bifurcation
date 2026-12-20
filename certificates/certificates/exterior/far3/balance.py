"""Check the two different radial measures in the narrow circle band."""
from pathlib import Path
from zipfile import ZipFile
import sys,os,tempfile,subprocess as sp,time,hashlib,resource,shutil
assert __debug__
def source():
    h=Path('enclosed.cpp').read_text().split('#define main')[0]
    s=Path('far3.cpp').read_text().split('static void __attribute__((noinline)) evalc(')[0]
    f=Path('far3.cpp').read_text().split('  auto common=')[1].split('  I c[12];')[0]
    # strip=true, d=w fixed. Separate the regular terms from the singular ones.
    f=f.replace('src(K,ky,y,W,h,ri,P,ind);','''
    N ha[5],hb[5],Bsrc[2];
    for(int i=0;i<5;i++){
      ha[i]=i<2?h[i]:con(0,(N*)0);
      hb[i]=i<2?con(0,(N*)0):h[i];
    }
    src(K,ky,y,W,ha,ri,P,ind);src(K,ky,y,W,hb,ri,Bsrc,ind);
    ''')
    # Independent check at fixed physical angle. No density outside the angular integral.
    i=f.index('    for(int i=0;i<6;i++)out[i]')
    f=f[:i]+'''
    for(int i=0;i<6;i++){
      out[i]=(k[i][0]*P[0]+k[i][1]*P[1])*tw[i==5?2:i];
      out[i+12]=(k[i][0]*Bsrc[0]+k[i][1]*Bsrc[1])*tw[i==5?2:i];
    }
    if(NR>6){N f=gy*invN(gx);for(int i=0;i<6;i++){
        out[6+i]=out[i]*f;out[18+i]=out[12+i]*f;
    }}
  };
'''
    return h+s+Path('balance.inc').read_text().replace('/* common */','auto common='+f)

def sh(a):return hashlib.sha256(a).hexdigest()
if __name__=='__main__':
    path,header,inc,cpp,far,htab,k2tab=sys.argv[1:]
    assert (header,inc,cpp,far)==('enclosed.h','balance.inc','enclosed.cpp','far3.cpp')
    a=time.monotonic()
    data=source().encode()
    print('program',sh(data))
    for file in sys.argv[1:]:print(file,sh(Path(file).read_bytes()))
    with ZipFile(path) as z:
        key='all-unrestricted'
        mesh=b''.join(z.read(k) for k in z.namelist() if not k.endswith('_cut'))
    print('mesh',key,sh(mesh),len(mesh.splitlines()))
    cmd=['clang++','-O3','-ffp-exception-behavior=maytrap'] if shutil.which('clang++') else ['g++','-O3','-mno-fma']
    if 'avx512f' in Path('/proc/cpuinfo').read_text().split():cmd+=['-mavx512f','-mprefer-vector-width=512']
    with tempfile.TemporaryDirectory(dir='.') as where:
        tmp=os.path.relpath(where)
        program=Path(tmp)/'main.cpp'
        program.write_bytes(data)
        exe=tmp+'/member'
        cmd+=['-std=c++17','-Wno-psabi','-ffp-contract=off','-mavx2','-I.',str(program),'-o',exe]
        print(' '.join(cmd),flush=True)
        sp.run(cmd,check=True)
        status=sp.run([exe,htab,k2tab],input=mesh).returncode
        print('worker rc',status,'seconds',round(time.monotonic()-a,2),'peak KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        sys.exit(status)
