"""Check each incomplete report against a valid report for the other side."""
from pathlib import Path
from tempfile import TemporaryDirectory
from tight import changes

if not __debug__:
    raise RuntimeError('assertions must be enabled')

def test():
    full={s:Path(f'runs/mean-change-{s}.log') for s in 'UZ'}
    changes(full)
    with TemporaryDirectory(dir='runs') as d:
        bad=Path(d)/'bad.log'
        for side,path in full.items():
            def reject(label,rows,reason):
                bad.write_text('\n'.join(rows)+'\n')
                try:
                    changes({**full,side:bad})
                except AssertionError as exc:
                    if str(exc)!=reason:
                        raise
                    print(side,label,'REJECTED',reason)
                    return
                raise AssertionError((side,label,'accepted'))
            sample=Path(f'runs/sample-{side}.log').read_text().splitlines()
            assert sample[-1].split()[:3]==['SAMPLE',side,'60']
            reject('sample',sample,'invalid completion')
            rows=path.read_text().splitlines()
            reject('truncated',rows[:-1],'incomplete report')
            reject('missing setup',rows[:2]+rows[3:],'incomplete report')
            for k,name in enumerate(('side','completed','expected','trial','patch'),1):
                marker=rows[-1].split()
                marker[k]='0'
                reject(name,rows[:-1]+[' '.join(marker)],'invalid completion')

if __name__=='__main__':
    test()
