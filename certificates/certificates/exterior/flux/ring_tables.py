"""Validate full-kernel wake worker records and emit compact price tables.
Usage: python3 -B ring_tables.py a out_pair out_long inside.log side.log across.log anchor.log
"""
from collections import Counter
import hashlib, pathlib, sys
from rings import jobs

# Preserve the worker indices. The three outer charts need fewer of
# the smallest distances once joined to the direct collar, wake §10.
def grid(name):
    for i,spec in enumerate(jobs[name]):
        if name=='flanks' and i in (12,13,29,38,39):continue
        yield spec

def key(a,h,d,k):
    return (float(a)/137,float(h)/137,float(d),k)
def required(spec):
    a,h,tokens=spec
    kinds={'pair':(2,), 'rest':(0,1,3), 'cross':(3,), 'values':(0,1)}
    for token in tokens:
        d,kind=token.split(':')
        for k in kinds[kind]:
            for tag in ['BOUND','TWO']+(['LONG'] if k==2 else []):
                yield (tag,*key(a,h,d,k))
def hashes():
    names=pathlib.Path('wake.sh').read_text().split('\ncp ')[1].split(' "$1"')[0].split()
    return {name:hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest() for name in names}
def parse(lines,build):
    entries={}
    inputs=hashes()
    active=False
    for line in lines:
        w=line.split()
        if not w:continue
        if w[:2]==['sh','wake.sh']:
            assert not active and w[3:5]==[build,'10'],line
            active=True
            todo=set(required((w[5],w[6],w[7:])))
            need=inputs.copy()
            full=False
        elif w[0]=='EXP_PART':
            assert active and w==['EXP_PART','0'] and not full and not need, (w,need)
            full=True
        elif w[0] in ('TWO','LONG','BOUND'):
            assert active and full and len(w)==11
            idx=(w[0],*map(float,w[1:4]),int(w[4]))
            assert idx not in entries and idx in todo,idx
            todo.remove(idx)
            assert all(0<float(v)<1.e4 for v in w[5:])
            entries[idx]='BOUND '+' '.join(w[1:])+'\n'
        elif w[:2]==['END','OK']:
            assert active and not todo and full
            active=False
        elif len(w)==2 and len(w[0])==64:
            assert active and need.pop(w[1])==w[0],w
        else:
            assert w[0] not in ('PROBE','Traceback','END'),line
    assert not active and entries
    return entries
def main(build,pair,second,*logs):
    expected=set()
    prices={}
    assert len(logs)==4
    for name,file in zip(('inside','flanks','across','anchor'),logs):
        want=Counter(idx for spec in grid(name) for idx in required(spec))
        assert max(want.values())==1 and not expected.intersection(want)
        expected.update(want)
        with open(file) as f:actual=parse(f,build)
        assert actual.keys()==want.keys(),(name,len(actual),len(want),list(actual.keys()^want.keys())[:2])
        prices.update(actual)
        print(name,'records',len(actual))
    # Pair table has both derivatives and all value anchors. The second
    # table uses LONG (b=2.4) in place of the derivative pair.
    for file,use in [(pair,lambda tag,k:tag=='TWO'),
                     (second,lambda tag,k:tag=='LONG' or tag=='TWO' and k==1)]:
        rows=[v for (tag,a,h,d,k),v in sorted(prices.items()) if use(tag,k)]
        pathlib.Path(file).write_text(''.join(rows))
        print(file,len(rows),hashlib.sha256(pathlib.Path(file).read_bytes()).hexdigest())
if __name__=='__main__':main(*sys.argv[1:])
