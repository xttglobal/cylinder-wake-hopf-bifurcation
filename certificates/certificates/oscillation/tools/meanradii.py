"""Radii and multiplier comparisons at the fixed mode centres, Section 15."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q

import numpy as np

import meantrace
import overlap
import patchbound

def radii():
    for side in ('U','Z'):
        adj = side=='Z'
        with np.load('runs/sharp'+side+'_data.npz') as f:
            d = dict(f)
        with np.load('runs/patch'+side+'_data.npz') as f:
            c = dict(f)
        print(side)
        total,rest=patchbound.bound(d,c,adj,localized=True)
        A,tr,outer,Douter,tail,Dtail=meantrace.measure(adj)
        if adj:
            assert A<Q('.470') and tr<Q('.00003157')
            assert outer<Q('.000230') and Dtail<Q('.00000580')
            assert rest<Q('.00000927') and total<Q('.00003437')
        else:
            assert A<Q('1.729')
            assert outer<Q('.000018') and tail<Q('.00000351')
            assert rest<Q('.00001139') and total<Q('.00006261')
        print('remaining V',float(rest),'quadrupled constant stress control')
        c['acc'][0,0]*=4
        bad,other=patchbound.bound(d,c,adj,localized=True)
        assert bad>Q('.00004' if adj else '.000065') and other>rest
    m=overlap.products()
    assert patchbound.up(m[1])<Q('.1982')**2
    a,b=Q('.00006261'),Q('.00003437')
    r=overlap.bound(m,a,b)
    control=overlap.bound(m,2*a,2*b)
    assert r<Q('2.275e-7')<Q('6.36e-7')<control
    print('harmonic',float(r),'control',float(control))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    radii()
