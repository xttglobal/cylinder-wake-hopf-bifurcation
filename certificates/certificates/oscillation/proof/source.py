"""The three first-harmonic trial meshes have identical inner source fields."""
from pathlib import Path
from time import monotonic
import numpy as np
import base

def read_all():
    rows=[s.split() for s in Path('proof/source.txt').read_text().splitlines()
          if s.startswith('strip ')]
    assert [int(r[1]) for r in rows]==list(range(165))
    assert Path('proof/source.txt').read_text().splitlines()[-1]=='COMPLETE 165 source strips'
    return [r[2] for r in rows]
def path(i):return 'runs/v-power-'+str(i)+'.npz'
def get(i,ids):
    with np.load(path(i)) as z:a,B=z['knots'],z['B']
    assert B.shape==(len(a)-1,12,197)
    assert base.digest(a,B)==ids[i]
    return list(map(base.rat,a)),B
def run(stop=165):
    t=monotonic()
    S=base.stored()
    for i in range(stop):
        z,B=base.radial(S,i,True)
        a=np.asarray(z,float)
        assert list(map(base.rat,a))==z
        np.savez(path(i),knots=a,B=B)
        print('strip',i,base.digest(a,B),'seconds %.3f'%(monotonic()-t),flush=True)
    if stop==165:print('COMPLETE 165 source strips')
    else: print('SAMPLE')
if __name__=='__main__':
    import sys
    run(*map(int,sys.argv[1:]))
