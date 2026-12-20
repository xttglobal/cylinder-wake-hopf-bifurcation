"""Feed the exact stored dyadics. Each pair is a signed mantissa and binary exponent."""
import numpy as np
import struct,sys,hashlib
from pathlib import Path
from fractions import Fraction as Q
if not __debug__:raise RuntimeError('need assertions')
f=Path('../../certificates/oscillation/runs/base_spline.npz')
assert hashlib.sha256(f.read_bytes()).hexdigest()=='262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'
z=np.load(f,allow_pickle=False)
assert z['data'].shape==(7,2295) and z['data'].dtype.str=='<f16'
assert np.array_equal(z['globals'],z['C'][:,-5:]) and z['lc']==23.465
h=np.longdouble('.02500000001')
x=Q(*map(int,h.as_integer_ratio()))
assert abs(x-Q('.02500000001'))<Q(1,2**70)
def send(y):
    m,d=map(int,y.as_integer_ratio())
    assert d>0 and d&(d-1)==0 and abs(m)<2**64
    sys.stdout.buffer.write(struct.pack('<Qii',abs(m),1-d.bit_length(),1 if m<0 else 0))
assert sum(abs(Q(*map(int,a.as_integer_ratio())))*Q(3,2)**i for i,a in enumerate(z["C"][:,-5]))<35
send(h)
for y in z['data'].flat:send(y)
