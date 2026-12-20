"""Exercise the full-run count predicate on the stored eliminations."""
if not __debug__:
    raise RuntimeError('assertions must be enabled')

from ast import literal_eval
from pathlib import Path
from replay_near import require_counts

for case in ('s','a'):
    rows=Path(f'runs/replay6400{case}.txt').read_text().splitlines()
    setup,=[line for line in rows if line.startswith('cells ')]
    n=int(setup.split('dim W ')[1].split()[0])
    fronts,=[line for line in rows if line.startswith('fronts ')]
    full,block=map(literal_eval,fronts[7:].split(' negative W block '))
    require_counts(case,n,full['neg']-n,block['neg']==0)
    for args in ((n-1,0,True),(n,-1,True),(n,1,True),(n,0,False)):
        try:
            require_counts(case,*args)
        except SystemExit as exc:
            assert str(exc)==('INCONCLUSIVE' if args[0]==n else 'unexpected test dimension')
        else:
            raise AssertionError((case,args))
    print('inertia',case,n,'wrong dimension, both nonzero excesses and bad test block rejected')
