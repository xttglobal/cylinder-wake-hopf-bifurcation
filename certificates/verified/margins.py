"""Slack in the narrow comparisons. See verified/README.md for prerequisites."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from pathlib import Path

import numpy as np
import chain
import doublecheck
import meanoutput
import meantrace
import overlap
import pairing
import patchbound
import tight

if not __debug__:
    raise RuntimeError('enable assertions')

def margin(key,price,cap,slack):
    assert isinstance(price,F) and 0<price<F(cap)-F(slack)<F(cap),key
    print(key,'below',cap,'by more than',slack)

def lift():
    path=Path(__file__).resolve().parents[1]/'certificates/exterior/serial/checks/serial-check.log'
    row,=[s for s in path.read_text().splitlines() if s.startswith('exact maxima ')]
    d4,dr=map(F,row.split()[2:])
    margin('D4',d4,'805.6','.0059480')
    margin('DR',dr,'.18','.0000048126')

def patches():
    patchbound.angular=chain.inner_trace
    meantrace.schur=chain.directed_schur
    for side,cap,slack in [('U','.00003467','5.2968e-9'),('Z','.00002262','6.8045e-9')]:
        with np.load('runs/sharp'+side+'_data.npz') as d, np.load('runs/patch'+side+'_data.npz') as c:
            with redirect_stdout(StringIO()):
                u,_=patchbound.bound(dict(d),dict(c),side=='Z',localized=True,
                    G=tight.G,M=tight.M,S=tight.S,t=tight.t,ds=tight.ds)
        margin('patch '+side,u,cap,slack)

def harmonic():
    with redirect_stdout(StringIO()), np.load('runs/doubleC_data.npz') as d:
        x,y,r,_,_=doublecheck.bounds(dict(d))
    margin('double before shifting centre',r,'3.922e-9','1.5859e-12')
    shift=pairing.norm(x+F('5.024e-8'),y+F('1.67052e-7'))
    assert shift<F('4.82157e-13')
    margin('double including centre shift',r+shift,'3.922e-9','1.1037e-12')
    # modes.products emits directed binary64 upper endpoints. Require
    # canonical round trips for all eight before repeating overlap.bound.
    key='pp zz hh hp hz curl(h)z pd curl(p)d '
    line,=[s for s in Path('proof/fixed.txt').read_text().splitlines() if s.startswith(key)]
    m=list(map(float,line[len(key):].split()))
    assert len(m)==8 and line==key+' '.join(map(repr,m))
    with redirect_stdout(StringIO()):
        radius=overlap.bound(m,tight.a,tight.b)
    margin('mprod.radius',radius,'1.161e-7','3.5664e-12')

def mean():
    with redirect_stdout(StringIO()):
        # Install exactly the enclosed products of the full response chain.
        chain.mean()
        e0,h0,e1,h1,_=tight.changes()
        s=tight.share
        args=dict(a=tight.a,b=tight.b,u=F('5.893e-6'),w=F('6.412e-6'))
        r=meanoutput.trial(**args,holder=s*h1+(1-s)*h0)
        i,o=meanoutput.coefficients(**args,energy=s*e1+(1-s)*e0)
    margin('hTail',r+i*F('.019')+o*F('.35')*F('1.85'),'4.16094e-7','6.527e-14')

lift()
patches()
harmonic()
mean()
print('PASS strict margins')
