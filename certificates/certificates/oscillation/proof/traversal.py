"""Independently send each malformed report through each public consumer."""
from pathlib import Path
from unittest.mock import patch
import tight
if not __debug__:
    raise RuntimeError("enable assertions")

def test():
    sources = {s:Path(f'runs/mean-change-{s}.log') for s in 'UZ'}
    read = Path.read_text
    for f in (tight.changes,tight.mean):
        f()
        for side,src in sources.items():
            good = read(src).splitlines()
            sample = read(Path(f'runs/sample-{side}.log')).splitlines()
            assert sample[-1].split()[:3]==['SAMPLE',side,'60']
            errors = {'sample':sample, 'truncated':good[:-1],
                      'missing setup':good[:2]+good[3:], 'extra':good+good[-1:]}
            for k,name in enumerate(('side','completed','expected','trial','patch'),1):
                marker = good[-1].split()
                marker[k] = '0'
                errors[name] = good[:-1]+[' '.join(marker)]
            for name,bad in errors.items():
                def read_bad(p,*args,**kw):
                    return '\n'.join(bad)+'\n' if p==src else read(p,*args,**kw)
                with patch.object(Path,'read_text',read_bad):
                    try:
                        f()
                    except AssertionError as err:
                        assert str(err)==('incomplete report' if len(bad)!=7 else 'invalid completion')
                    else:
                        raise AssertionError((f.__name__,side,name,'accepted'))
            print(f.__name__,side,'rejects',', '.join(errors))

if __name__=='__main__':
    test()
