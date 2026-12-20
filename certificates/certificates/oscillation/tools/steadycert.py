"""Scalar interface with Sections 3 and 4, using the pinned C records."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q
import json
import bridge, frozen, splitsteady


def inputs(paths,sha):
    records={k:[] for k in ['BASE','BASE-CONTROL','DERIV','DERIV-CONTROL']}
    names={'e%d'%i for i in range(111,127)}
    cells=[]
    for path in paths:
        with open(path) as stream:
            for line in stream:
                key,_,value=line.strip().partition(' ')
                assert key!='SAMPLE', 'partial record'
                if key in records:
                    records[key].append(value)
                if key in names and ' change ' in line and ' spline ' in line:
                    cells.append(line)
    assert sha==frozen.FLOW
    assert records['BASE-CONTROL']==records['DERIV-CONTROL']==[sha]
    def bound(key,**caps):
        raw,=records[key]
        row=json.loads(raw,parse_float=Q)
        assert row['flow']==sha
        assert all(0<=row[k]*Q('1.000000000001')<Q(v) for k,v in caps.items())
    bound('BASE',rho='6.154e-10',rho_w='4.256e-9',m='6.578e-9',F='33.014',env='.990',me='1.001e-10')
    bound('DERIV',rho='3.87e-10',rho_w='5.17e-9',m='1.028e-7',me='4.01e-9',transport='43.72')
    ma=splitsteady.annulus(cells)
    print('Steady inputs on C, annular upper bound',float(ma))
    assert bridge.slopes('.0016') and not bridge.slopes('.0021')
    frozen.centre_check()
    assert frozen.test(33)<Q('.0016') and frozen.test(29)>Q('.0018')
    assert not splitsteady.box('24.25','1.33e-8','8.7e-7',ma='1e-8')
    print('Steady comparison controls rejected')
