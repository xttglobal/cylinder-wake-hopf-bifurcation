"""Partition large verified arrays along the radial axis for transfer."""
import numpy as np
from pathlib import Path
def save(name,bx,bt,A,R):
    for i in range(0,len(A),64):
        np.savez(f'runs/v-{name}-{i}.npz',bx=bx,bt=bt,A=A[i:i+64],R=R[i:i+64])
def read(name):
    with np.load(f'runs/v-{name}-0.npz') as z:
        bx,bt=z['bx'],z['bt']
    chunks=[]
    for i in range(0,len(bx)-1,64):
        with np.load(f'runs/v-{name}-{i}.npz') as z:
            assert np.array_equal(z['bx'],bx) and np.array_equal(z['bt'],bt)
            chunks.append((z['A'],z['R']))
    return bx,bt,*map(np.concatenate,zip(*chunks))
if __name__=='__main__':
    for name in ('sep1','sep2'):
        with np.load(f'runs/v-{name}.npz') as z:save(name,z['bx'],z['bt'],z['A'],z['R'])
