"""One group of angular witnesses with a shared proposal factorization.
The verifier receives actual coefficients, checks matching traces, builds
all quadrature rules and bounds every panel before emitting a row.
"""
import hashlib,sys,os,time,resource
from pathlib import Path
import numpy as np
from chart_flow import make,derivative_cache
from family_probe import chart
from wake_check import check
from bundle import propose,weight,kap
from ktable import scaled_table
from rings import jobs
from ring_tables import grid,hashes
def specs():
    for group in ('inside','flanks','across','anchor'):
        for spec in grid(group):yield group,[spec]
    for g,t,w,d,kind in [('orbit',(.5,.35),(.2501,.1751),(60,1600),'all'),
                         ('cross',(.4,.25),(.2001,.1251),(800,4800),'cross')]:
        for i in range(11):
            yield g,[(str(t[j]*i),str(w[j]),[str(d[j])+':'+kind]) for j in range(2)]
rows={'pair':[2,3],'all':[0,1,2,3,4],'rest':[0,1,4],'cross':[4],'values':[0,1]}
def compute(index,sup,K,so,partial=False):
    group,series=list(specs())[index]
    exp=int(group in ('orbit','cross'))
    assert exp==int(os.environ['EXP_PART'])
    start=time.monotonic()
    if exp:print('=== sh',group+'.sh','scratch','ea',index-(115 if group=='orbit' else 126))
    for num,(a,h,tokens) in enumerate(series):
        if exp:print(['First','Second'][num],a)
        else:print('sh wake.sh scratch a 10',a,h,*tokens)
        for name,value in hashes().items():print(value,name)
        print('EXP_PART',exp,flush=True)
        F=make(sup,*chart(10),float(a)/137,float(h)/137)
        cache={}
        for token in tokens:
            d,kind=token.split(':')
            d=float(d);rr=np.array(rows[kind]);alpha,half=F['gamma']
            den=weight(d,(alpha+half)*np.sqrt(kap*(1600+d)))[rr]*.998
            t=time.monotonic()
            c,p=propose(F['X'],F['Y'],alpha,half,d,5,rr,den,cache)
            print('proposal elapsed',round(time.monotonic()-t,3),flush=True)
            A=dict(X=F['X'],Y=F['Y'],gamma=F['gamma'],d=d,rows=rr,den=den,co=c,p=p)
            check(F,A,K,so)
            print('elapsed',round(time.monotonic()-start,3),'peak KiB',resource.getrusage(0).ru_maxrss,flush=True)
            del A,c,p
            if partial:
                print('TIMING ONLY');return
        print('END OK',flush=True)
    if exp: print('BOTH OK')
if __name__=='__main__':
    i=int(sys.argv[1])
    assert hashlib.sha256(Path('jet.npz').read_bytes()).hexdigest()=='0b33e16fe6e46a65aeb591b29f3431a89eb477fb89eeac8e11145c1cd8d20e18'
    if sys.argv[-1]=='timing':compute(i,sys.argv[2],scaled_table(),sys.argv[3],True)
    else:
        assert len(sys.argv)==4
        derivative_cache(sys.argv[2])
        compute(i,sys.argv[2],scaled_table(),sys.argv[3])
