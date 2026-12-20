"""Verify source10, source1800 and grad1600 for the two cuts and the inner circle (Section 11)."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from pathlib import Path
import math,hashlib,subprocess,sys,tempfile

def run(*cmd,reject=False):
    print('+',' '.join(map(str,cmd)),flush=True)
    proc=subprocess.run(list(cmd),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    msg=proc.stdout.decode()
    print(msg,end='',flush=True)
    if reject:
        assert proc.returncode==1 and msg.splitlines()[-1]=='REJECTED'
    else:
        assert proc.returncode==0 and msg.splitlines()[-1]=='PASS'
PINS = {
    'source10':'2036038e7a16050a9521eced361658017093cbba81945ec6ba7f04332104eafe',
    'source1800':'313f82c9c2fd79b0a995599749da4e5ac6a93d073d83547d973f325fa4354a4e',
    'grad1600':'05e6bb350cd7136dbbe2207a8104032555a0bc79c3fcefefa3d6895688f592c3',
}

def pin(path):
    path=Path(path)
    if path.stem in PINS:
        assert hashlib.sha256(path.read_bytes()).hexdigest()==PINS[path.stem]

def compare(name,data):
    expected=Path('runs',name+'.txt').read_bytes()
    assert hashlib.sha256(expected).hexdigest()==PINS[name]
    old,new=expected.splitlines(),data.splitlines()
    assert len(old)==len(new) and new[-1].startswith(b'# elapsed ')
    h,k=old[0].split(),new[0].split()
    for key in (b'cells',b'fine'):
        j=h.index(key)+1
        assert int(k[j])>int(h[j])
        h[j]=k[j]
    assert h==k and k[k.index(b'fine')+1]==b'12'
    mx={}
    control=False
    for row,(a,b) in enumerate(zip(old[1:-1],new[1:-1],strict=True),2):
        x,y=a.split(),b.split()
        tag=x[0].decode()
        assert tag in ('center','tile','grad')
        j=1 if tag=='center' else 5
        assert x[:j]==y[:j]
        ratio=mx.setdefault(tag,[0.]*9)
        for i,(v,w) in enumerate(zip(x[j:],y[j:],strict=True)):
            u,t=float(v),float(w)
            assert math.isfinite(u) and 0<=t<=u,(name,x[:j],i,t,u)
            if u: ratio[i]=max(ratio[i],t/u)
            if not control and t>.95*u:
                print('binary64 .95 witness, line, column, new and old',row,j+i+1,t,u)
                control=True
    assert control
    print(name,'pinned',PINS[name],len(new)-2,'data rows',flush=True)
    print(new[0].decode(),new[-1].decode(),flush=True)
    print('corrected sha256 excluding timing',hashlib.sha256(data.rsplit(b'# elapsed ',1)[0]).hexdigest())
    for tag,row in mx.items():print(tag,'max ratios',*row)
    print('all entries dominated, .95 control rejected',flush=True)

def table(base,name,flags):
    prog=base/name
    subprocess.run(['g++','-std=c++17','-O3','-ffp-contract=off',*flags,
                    'tools/source.cpp','-o',prog],check=True)
    compare(name,subprocess.check_output([prog,'12']))
def main():
    assert __debug__
    if sys.argv[1:] not in ([],['--tables']):
        assert len(sys.argv)==3 and sys.argv[1]=='--table' and sys.argv[2] in PINS
    Path('scratch').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir='scratch') as d:
        for name,flags in [('source10',[]),('source1800',['-DCUT=1800']),('grad1600',['-DGRADIENT'])]:
            if len(sys.argv)<3 or name==sys.argv[2]:table(Path(d),name,flags)
    if len(sys.argv)>1:
        print('PASS corrected tables')
        return
    for name,extra in [('source10',[]),('source1800',['cut=1800'])]:
        run(sys.executable,'tools/dual.py','trace','extended',*extra)
        run(sys.executable,'tools/source.py','runs/'+name+'.txt','extended',*extra)
    run(sys.executable,'tools/gradient.py','runs/grad1600.txt')
    run(sys.executable,'tools/lift_grad.py')
    run(sys.executable,'tools/source.py','runs/source1800.txt','extended','cut=1800','control',reject=True)
    run(sys.executable,'tools/gradient.py','runs/grad1600.txt','control',reject=True)
    print('PASS all source inputs on E')
if __name__=='__main__':main()
