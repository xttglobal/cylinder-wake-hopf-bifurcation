"""Fresh interval replay for the direct b=2 pair in Section 10.
Run once with s and once with a. The pilot argument is a smaller a case.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
import copy
import resource
import time

import refsup
import rig

def control(s):
    bad=copy.copy(s)
    bad.o=dict(s.o,lamx=80.,stream=0)
    bad.only=[4]
    try:
        bad.build(2.)
    except SystemExit as exc:
        if getattr(bad,'bad',(None,))[0]!=4:
            raise
        print('CONTROL lambda 80 REJECTED',exc,flush=True)
        return
    raise AssertionError('wrong lambda failed to invalidate cell bound')

def require_counts(case, dimension, excess, chk2):
    if case != 'pilot' and dimension != {'s':76504,'a':82794}[case]:
        raise SystemExit('unexpected test dimension')
    if excess != 0 or not chk2:
        raise SystemExit('INCONCLUSIVE')

def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('case',choices=('a','s','pilot'))
    case=arg.parse_args().case
    start=time.monotonic()
    par='s' if case=='s' else 'a'
    r=100. if case=='pilot' else 6400.
    opt='eta=.25 al=.5 tv=.0625 tw=.0625 tube=1 extended=1 stream=1 sym=1'
    if par=='a':
        opt+=' tails=g0,0;v0,0 yt=4 circ=2'
    print('rig.py',par,r,1e6,2,opt,flush=True)
    s=rig.Rig(par,r,1e6,rig.opts(opt.split()),F=refsup.Fresh())
    assert s.lam==23.465 and s.nt==(2 if par=='a' else 0)
    print('cells',s.nx,s.ny,'interior columns',s.ncut,'edges and vertices',
          s.ne,'dim W',s.nw+s.nt,'setup',round(time.monotonic()-start,1),flush=True)
    control(s)
    excess=s.excess(2.)
    print('b 2 excess',excess,'check 2',s.chk2,s.info,'elapsed',
          round(time.monotonic()-start,1),'peak MiB',
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,flush=True)
    require_counts(case, s.nw+s.nt, excess, s.chk2)
    print('PASS',case,'R',r,'b 2 on E')

if __name__=='__main__':
    main()
