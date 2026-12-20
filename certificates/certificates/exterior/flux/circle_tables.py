"""Check origins, four chart covers and exact inputs of the barrier runs.

From tools/flux: python3 -B circle_tables.py a ../runs/orbit_a.log ../runs/cross_a.log ../runs/circles_a.txt
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import hashlib
import pathlib
import sys
from ring_tables import hashes, key

# 8020eec, before adding separate b=2 and longitudinal output.
BOUND_ONLY = '8c08edeb394e0249f812a2539d9b0712170d0833bf578cf29990009fe1391736'

def extract(build, lines, orbit):
    inputs=hashes()
    records=[]
    seen=set()
    step,width,d,rows = ((.5,.35),(.2501,.1751),(60,1600),range(4)) if orbit else (
                        (.4,.25),(.2001,.1251),(800,4800),[3])
    j=idx=None
    done=0
    marked=False
    for line in lines:
        w=line.split()
        if not w:continue
        if w[:2]==['===','sh']:
            assert w[2]==('orbit.sh' if orbit else 'cross.sh') and w[4]=='e'+build
            idx=int(w[5])
        elif w[:4]==['===','python3','-B','replay_cross.py']:
            assert build=='b' and not orbit
            idx=int(w[4])
        elif w[0] in ('First','Second'):
            assert idx in range(11) and j is None
            j=int(w[0]=='Second')
            assert j==done%2 and (idx,j) not in seen
            seen.add((idx,j))
            assert float(w[1])==idx*step[j]
            pending={key(w[1],width[j],d[j],k) for k in rows}
            need=inputs.copy()
        elif len(w)==2 and len(w[0])==64:
            assert j is not None
            expected=need.pop(w[1])
            assert expected==w[0] or (w[1]=='wake_check.py' and w[0]==BOUND_ONLY)
        elif w[0]=='EXP_PART':
            assert j is not None and not marked and w==['EXP_PART','1'] and not need
            marked=True
        elif w[0]=='BOUND':
            assert marked and len(w)==11 and all(0<float(x)<1.e4 for x in w[5:])
            pending.remove((*map(float,w[1:4]),int(w[4])))
            records.append(line)
        elif w[0]=='END':
            assert w==['END','OK'] and marked and not pending
            done+=1
            marked=False
            j=None
        elif w[0]=='BOTH':
            assert w==['BOTH','OK'] and done%2==0 and j is None
            idx=None
        else:
            assert w[0] not in ('PROBE','Traceback')
    assert done==22 and idx is None and len(seen)==22
    return records

def main(build, first, second, prices):
    assert build in ('a','b')
    a,b=[pathlib.Path(f).read_text().splitlines(True) for f in (first,second)]
    rows=extract(build,a,True)+extract(build,b,False)
    assert len(rows)==110
    data=''.join(rows).encode('ascii')
    assert data==pathlib.Path(prices).read_bytes()
    print(build,len(rows),'BOUND',hashlib.sha256(data).hexdigest())
    for new in (['' if l.startswith('BOUND ') else l for l in b],
                ['EXP_PART 0' if l.startswith('EXP_PART ') else l for l in b]):
        try:extract(build,new,False)
        except AssertionError:pass
        else:raise AssertionError('control accepted')
    print('missing prices and full kernel rejected')

if __name__=='__main__':main(*sys.argv[1:])
