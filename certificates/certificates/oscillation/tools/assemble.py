"""Check coverage and replay scalar comparisons from successful full runs.

This reads the finite calculation records. Recomputing those records from
the coefficients (REPLAY.md) is the full replay.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse, contextlib, hashlib, io, json, math
from types import SimpleNamespace
from fractions import Fraction
import numpy as np
import shared, flow, fem, separate, jetcheck, closing, steadycert
import refine, response

GRIDS=(
    dict(gx=.4,hT=.35,hr=4,rmax=150,hx=.075,ht=.15),
    dict(hx=.0375,ht=.15,hT=.35,gx=.4,hr=5,rmax=1100,gw=.05,rw=3000,
         wall=(1.6,.0125,.45,3.1416,.075)),
)

def coverage(rows,sha):
    pairs={(k,p) for k in range(1,13) for p in 'eo'}
    assert len(rows)==len(pairs) and {(r['k'],r['par']) for r in rows}==pairs, 'coverage'
    assert all(r['flow']==sha for r in rows), 'shared hash'

def records(paths,sha,trials,digest,steady):
    rows,base,ctrl,jet,responses=[],[],[],[],[]
    for path in paths:
        with open(path) as f:
            for line in f:
                key,_,s=line.strip().partition(' ')
                if key=='BASE': base.append(json.loads(s))
                if key=='BASE-CONTROL': ctrl.append(s)
                if key=='JET': jet.append(s.split())
                if key=='SEPARATED': rows.append(json.loads(s))
                if key=='RESPONSE': responses.append(json.loads(s))
    assert len(base)==1 and base[0]['flow']==sha and ctrl==[sha]
    assert jet==[[sha,*trials,digest]]
    if steady:
        assert len(responses)==1
        response.validate(responses[0],sha,trials)
    caps=dict(rho=3e-9,rho_w=1e-7,m=1e-8,me=2e-6,env=1.,F=33.1,change=.32,tail=.000025)
    assert all(0<=base[0][k]<=u for k,u in caps.items())
    print('N1',base[0])
    coverage(rows,sha)
    for bad,reason in [(rows[:-1],'coverage'),(rows[:-1]+[dict(rows[-1],flow='')],'shared hash')]:
        try: coverage(bad,sha)
        except AssertionError as e: assert str(e)==reason
        else: raise ArithmeticError('incomplete or mixed evidence accepted')
    print('Dropped parity and changed flow rejected')
    return {(r['k'],r['par']): r for r in rows}

def price(Fl,rows):
    print('k stream  rows   upper <=     target >=    (12 covers all larger k)')
    for k in range(1,13):
        bx,bt=fem.grid(Fl,**GRIDS[k==1])
        eta,th,c,gl,loss=separate.parameters(k)
        om=k*closing.FREQ
        de,kap=fem.rates(om,Fl.lam,eta,th)
        if k==1: de=fem.rates(om,Fl.lam,eta,1.)[0]
        F=SimpleNamespace(bx=bx,bt=bt,kap=kap,lam=Fl.lam)
        C=SimpleNamespace(c=c,eta=eta,de=de,loss=loss)
        for par in 'eo':
            r=rows[k,par]
            q=int(k==1 and par=='e')
            assert (r['nx'],r['nt'],r['p'],r['nz'])==(len(bx)-1,len(bt)-1,7,112)
            assert r['kap']==kap and r['delta']==de and r['q']==q
            assert r['fill'] is (k==1)
            assert r['gamma']>=0 and r['a']==.2 and r['mass']==.15
            assert r['sigma']==q*closing.SIGMA
            with contextlib.redirect_stdout(io.StringIO()):
                bound=separate.bounds(F,C,k,om,gl,r['gamma'],r['sigma'],r['a'],r['mass'])
            if q: assert r['control']>bound
            # The printed pair is itself sufficient, even after decimal rounding.
            U=math.ceil(Fraction(r['upper'])*10**6)
            L=math.floor(Fraction(min(bound,r['target']))*10**6)
            assert 0<=U<L
            print('%2d   %s    %4d   %.6f      %.6f'%(k,par,r['rows'],U/1e6,L/1e6))

def run(base,data,logs,steady=False,mode=None):
    if not __debug__: raise RuntimeError('assertions must be enabled')
    shared.check(base)
    with np.load(base) as f: sha=str(f['flow_sha256'])
    with open(data,'rb') as f: raw=f.read()
    with np.load(io.BytesIO(raw)) as f: d=dict(f)
    assert str(d.pop('flow_sha256'))==sha
    trials=list(d.pop('trials'))
    assert len(trials)==2
    rows=records(logs,sha,trials,hashlib.sha256(raw).hexdigest(),steady)
    if steady: steadycert.inputs(logs,sha)
    price(flow.Base(base),rows)
    assert d['kap']==rows[1,'e']['kap']
    jetcheck.full(d)
    if mode:
        import portable, inverse
        trial=portable.read(mode[0],data,mode[1])
        inverse.check(d,rows,trial)
        print('Portable mode records and scalar comparisons PASS')
    refine.check(d,rows[1,'e'])
    try: closing.check(shift=True)
    except AssertionError as e: assert str(e)=='crossing bracket'
    else: raise ArithmeticError('misplaced bracket accepted')
    print('CONDITIONAL scalar comparisons and coverage PASS',sha)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--steady',action='store_true',help='also require the annulus and derivative records for the steady comparison')
    p.add_argument('--mode',nargs=2,metavar=('ARCHIVE','RECORD'))
    p.add_argument('base')
    p.add_argument('data')
    p.add_argument('logs',nargs='+')
    run(**vars(p.parse_args()))
