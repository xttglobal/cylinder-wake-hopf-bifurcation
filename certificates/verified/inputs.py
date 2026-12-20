"""Check the external arrays or fill missing ones on a clean proof checkout."""
from argparse import ArgumentParser
from hashlib import file_digest
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil

def read(name):
    data={}
    for line in name.read_text().splitlines():
        digest,relative=line.split('  ',1)
        p=Path(relative)
        if p.is_absolute() or '..' in p.parts or p in data:
            raise ValueError(relative)
        data[p]=digest
    return data

def check(name,h):
    with name.open('rb') as f:
        if file_digest(f,'sha256').hexdigest()!=h:
            raise ValueError(f'wrong input digest for {name}')

def inputs():
    c=Path('certificates')
    o=c/'oscillation'
    fr=read(Path('SHA256SUMS'))
    ar={p:h for p,h in fr.items() if c in p.parents and p.suffix=='.npz'}
    tr=read(o/'proof/inputs.sha256')
    if len(ar)!=18 or len(tr)!=41:
        raise ValueError('unexpected input count')
    rep=read(o/'REPORTS.sha256')
    regen=read(o/'REGENERATE.sha256')
    legacy={Path('runs')/f'sep2C_{part}.npz' for part in ('cell','coef')}
    if (len(rep)!=16 or not rep.items()<=tr.items() or len(regen)!=30 or
        regen.items()-tr.items()!={(p,regen[p]) for p in legacy}):
        raise ValueError('inconsistent trial manifests')
    extra={}
    for p,h in tr.items():
        dst=o/p
        if dst in ar:
            if ar[dst]!=h:
                raise ValueError(f'conflicting array pins for {dst}')
        elif p.parent==Path('runs') and p.suffix=='.npz':
            extra[dst]=h
        else:
            check(dst,h)
    if len(extra)!=28:
        raise ValueError('unexpected extra arrays')
    return ar,extra

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--release',type=Path,help='top folder (holding verified/) containing the release arrays')
    parser.add_argument('--trials',type=Path,help='runs directory containing the trial arrays')
    args=parser.parse_args()
    ar,extra=inputs()
    pending=[]
    for dst,h in sorted((ar|extra).items()):
        if os.path.lexists(dst):
            check(dst,h)
            continue
        source=args.release if dst in ar else args.trials
        if source is None:
            raise FileNotFoundError(f'missing {dst}, supply '+('--release' if dst in ar else '--trials'))
        src=source/(dst if dst in ar else dst.name)
        if not src.is_file():
            raise FileNotFoundError(src)
        pending.append((dst,src,h))
    # The temporary copies isolate the inputs from future producer writes.
    # No destination is created before the last copy has passed.
    if pending:
        with TemporaryDirectory(dir='verified',prefix='inputs-') as tmp:
            for i,(_,src,h) in enumerate(pending):
                stage=Path(tmp)/str(i)
                shutil.copyfile(src,stage)
                check(stage,h)
            for i,(dst,_,_) in enumerate(pending):
                dst.parent.mkdir(parents=True,exist_ok=True)
                os.link(Path(tmp)/str(i),dst)
    print('Verified 18 release and 28 trial arrays, including all 16 report inputs')
    print('Installed',len(pending),'missing arrays')
    print('PASS')

if __name__=='__main__':
    main()
