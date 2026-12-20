"""Read the seven doubled-disc comparisons only. The defect sample is inadmissible as BASE or DERIV."""
if not __debug__: raise RuntimeError('Replay requires assertions enabled')
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
with np.load('runs/base_spline.npz') as f: sha=str(f['flow_sha256'])
assert sha=='988432a9b2d23a8209e9886bc8984a57d26dadf65a0c976c75b3a3e7ee820d36'
lines=[s.split() for s in Path('runs/join.log').read_text().splitlines() if s.startswith('JOIN ')]
assert [int(a[1]) for a in lines]==list(range(167,174))
for _,i,value,digest in lines:
    assert digest==sha and 0<Q(value)*Q('1.000000001')<Q('.000239')
    print('join',i,value)
