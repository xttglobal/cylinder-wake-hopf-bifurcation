"""Check the complete merged traversals and all common scalar interfaces."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys
import tempfile
if not __debug__:
    raise RuntimeError('run with assertions')
sys.path.insert(0,'tools')
import meanscalar as fixed
import mean
D=Path('runs/verified')

def data(suffix):
    path=D/('mean-'+suffix)
    raw=path.read_bytes()
    print(path,hashlib.sha256(raw).hexdigest(),flush=True)
    return raw.decode()

def block(raw,code):
    # A log may hold appended attempts, each opened by '=== run start'.
    starts=list(re.finditer(r'^=== run start',raw,re.M))
    if starts:raw=raw[starts[-1].start():]
    assert not any(x in raw for x in ('Traceback','SAMPLE','Assertion','failed','--limit','--step','--start'))
    rows,n=(669,269576) if code else (542,215004)
    # stderr is merged into the buffered stdout. Remove only the known
    # completion message, even mid-number.
    if code:
        raw,count=re.subn(r'273153 cells [0-9]+\.[0-9]{2} cpu s\n','',raw)
        assert count==1
    lines=raw.splitlines()
    def one(text):
        assert lines.count(text)==1,text
        return lines.index(text)
    one(f'{rows} of {rows} radial intervals, {n} cells')
    i=one(f'adj {code} count {rows}')
    for j in range(9):
        z=lines[i+1+j].split()
        assert len(z)==21 and int(z[0])==j
        assert all(re.fullmatch(r'-?\d\.\d{15}e[+-]\d{2,4}',v) for v in z[1::2])
        assert all(re.fullmatch(r'\d\.\d{7}e[+-]\d{2,4}',v) for v in z[2::2])
    if code:
        k=one(f'incident {code} rows 669 cells 269576 tail 3577')
        assert i+10==k
        for j in range(10):
            z=lines[k+1+j].split()
            assert len(z)==13 and int(z[0])==j
            assert all(re.fullmatch(r'\d\.\d{12}e[+-]\d{2,3}',v) for v in z[1:])
        end=k+11
    else:end=i+10
    assert not any(re.match(r'^(adj |incident |[0-9] )',line) for line in lines[end:])
    return '\n'.join(lines[i:end])+'\n'

def rejected(raw,code):
    try:block(raw,code)
    except (ValueError,IndexError,AssertionError):return
    raise AssertionError('accepted partial traversal')

with tempfile.TemporaryDirectory(dir=D) as t:
    files=[]
    subprocess.run([sys.executable,'-B',str(D/'mean-side.py')],check=True)
    for name in ('base_spline','modeC','mean','mean_adj','mean_imag'):
        mean.pinned(name)
    for code,name in enumerate(('primal','real','imag')):
        raw=data(name+'.log')
        report=block(raw,code)
        rejected(raw.replace(' of ',' subset of '),code)
        rejected(raw[:raw.rindex(report.splitlines()[-1])],code)
        path=Path(t,name)
        path.write_text(report)
        files.append(path)
    primal,real,imag=files
    ends=Path(t,'endpoints')
    ends.write_text(data('transport.txt')+data('ends.txt'))
    ring=Path(t,'ring')
    ring.write_text(data('ring.txt'))
    ext=Path(t,'imaginary')
    ext.write_text(data('imaginary.txt'))
    fixed.solve(primal,real,ends,'1.2e-7',ring=ring)
    fixed.solve(primal,imag,ends,'1.36e-6',imag=ext,ring=ring)
    sys.stdout.flush()
    subprocess.run([sys.executable,'-B','tools/incscalar.py',real,imag,'--tight'],check=True)
    print('PASS fixed and incident mean, both phases, including traversal controls')
