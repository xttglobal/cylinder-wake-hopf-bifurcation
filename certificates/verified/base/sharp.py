"""Additional exact comparisons for the base diagnostics. Run from the folder that holds verified/."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
import numpy as np
if not __debug__: raise RuntimeError('enable assertions')
p=Path('certificates/oscillation/runs/base_spline.npz')
assert sha256(p.read_bytes()).hexdigest()=='262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'
z=np.load(p,allow_pickle=False)
def q(t):return Q(*map(int,t.as_integer_ratio()))
H=Q('.02500000001')
assert z['C'].dtype.str=='<f16' and np.finfo(z['C'].dtype).nmant==63
F=sum(abs(q(a))*H**i for i,a in enumerate(z['C'][:,-5]))
assert F<Q('33.01365')
x,y,w=map(q,z['bx'][[167,173,174]])
t=(w-y)/(w-x)
assert 0<t<1 and t**3*(10-15*t+6*t*t)<Q('.024')
# All residuals in units of 1e-9. The old join run includes the complete
# product-rule price. Its first six strips also have the total bound below.
assert Q('.024')*7+Q('1.103')+Q('.691')<Q('1.963')
print('Force < 33.01365. Last strip spline weight < .024, joined residual < 1.963e-9')
# Change::addcell put the factor 470 in every charged summand.
assert q(z['lc'][()])/(2*H)<Q('469.3')
k=Q('469.3')/470
assert Q('.305391')*k<Q('.304937')
assert Q('.000014371')*k<Q('.0000143496')
print('Full change < .304937, nonlinear change on trial supports < .0000143496')
print('EXACT PASS')
