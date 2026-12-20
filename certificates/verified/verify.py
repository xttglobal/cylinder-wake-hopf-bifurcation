"""From the folder that holds verified/, run python3 -I -B verified/verify.py"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import sys

INDEX = '297f2d039029ee956b362c638cbe6213cf6b092135521f6823919531fa09b21d'

def replay(r):
    r.check_files(INDEX)
    r.base()
    r.linear()
    r.spatial()
    r.flux()
    r.charts()
    r.trial_data()
    r.separation()
    r.scalars()
    r.side()
    print('PASS Theorem A numerical records and scalar implications')

def main():
    if not __debug__ or not sys.flags.isolated or not sys.dont_write_bytecode:
        raise SystemExit('use python3 -I -B verified/verify.py with assertions')
    here=Path('verified')
    assert (here/'verify.py').samefile(__file__), 'start in the folder that holds verified/'
    index=(here/'PINS.sha256').read_bytes()
    assert sha256(index).hexdigest()==INDEX, 'proof manifest does not match verifier'
    code=(here/'records.py').read_bytes()
    assert sha256(code).hexdigest()+'  verified/records.py' in index.decode().splitlines()
    from types import ModuleType
    r=ModuleType('records')
    exec(compile(code,'verified/records.py','exec'),vars(r))
    # In particular, no cached mesh libraries, imported bytecode, generated
    # binaries, or unsaved trials can be selected merely by being present.
    root=Path.cwd()
    with TemporaryDirectory(dir=here,prefix='replay-') as tmp:
        stage=Path(tmp).resolve()
        manifest=here/'PINS.sha256'
        (stage/here).mkdir()
        (stage/manifest).write_bytes(index)
        for p in r.pins(manifest):
            dest=stage/p
            dest.parent.mkdir(parents=True,exist_ok=True)
            if p.suffix in ('.npz','.npy','.bin'):
                dest.symlink_to(p.resolve(strict=True))
            else:
                shutil.copyfile(p,dest)
        try:
            os.chdir(stage)
            replay(r)
        finally:
            os.chdir(root)

if __name__=='__main__':
    main()
