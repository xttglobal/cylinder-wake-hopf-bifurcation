"""One serial D4/D_R build, with its own failed comparison."""
import os,sys,re,resource,hashlib,time,subprocess as sp,shutil,tempfile
from pathlib import Path
assert __debug__
start=time.monotonic()
mode,cpp,main,header,head,body=sys.argv[1:7]
assert [cpp,main,header,head,body]==['d4_enclosed.cpp','d4c.cpp','../far3/enclosed.h','d4c_head.inc','d4c_body.inc']
assert Path(main).read_bytes()==Path(head).read_bytes()+Path(body).read_bytes()
if mode=='A':cmd=['g++','-O3']
elif mode=='B':cmd=['clang++','-O3','-ffp-exception-behavior=maytrap'] if shutil.which('clang++') else ['g++','-O2','-mno-fma']
else:raise ValueError(mode)
cmd+=['-ffp-contract=off','-std=c++17']
print('compiler',sp.check_output(cmd[:1]+['--version'],text=True).splitlines()[0])
print('serial build',mode,*cmd)
for path in [cpp,main,header,head,body,sys.argv[0]]:
    print(hashlib.sha256(Path(path).read_bytes()).hexdigest(),path)
os.environ.update(OMP_NUM_THREADS='1',NTH='64',QR='1.1',ZDEP='10',ETA='.5')
def used():
    print('seconds',round(time.monotonic()-start,2),'peak KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,flush=True)
with tempfile.TemporaryDirectory(dir='.') as d:
    exe=str(Path(d).resolve()/'d4')
    sp.run(cmd+['-o',exe,cpp],check=True)
    extern=sp.check_output(['nm','-u',exe],text=True)
    assert not re.search(r'\b(?:sin|cos|asin|sincos|pow|log|log1p|exp|hypot)(?:@|\b)',extern),extern
    print('LINK OK',hashlib.sha256(Path(exe).read_bytes()).hexdigest())
    used()
    args=[exe,'run','805.6']
    ctl=sp.run(args+['.05','0'],stdout=sp.PIPE,text=True)
    print('control',ctl.returncode,'\n'+'\n'.join(ctl.stdout.splitlines()[-3:]))
    assert ctl.returncode==1 and ctl.stdout.endswith('END NOT-OK\narithmetic flags 0\n')
    used()
    if sys.argv[7:]==['pilot']:sys.exit(0)
    assert len(sys.argv)==7
    p=sp.Popen(args+['.18','9'],text=True,stdout=sp.PIPE)
    lines=[]
    for line in p.stdout:
        lines.append(line)
        print(line,end='',flush=True)
    assert p.wait()==0 and lines[-2:]==['END OK\n','arithmetic flags 0\n']
    assert not any('FAIL' in s for s in lines)
    used()
    print('serial',mode,'PASS')
