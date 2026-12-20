"""Reconstruct PINS.sha256 on stdout from the pinned Git checkout and input arrays."""
from hashlib import file_digest
from pathlib import Path
import subprocess
import sys

if not __debug__ or not sys.flags.isolated or not sys.dont_write_bytecode:
    raise SystemExit('use python3 -I -B verified/index.py with assertions')
sys.path.insert(0,str(Path(__file__).parent))
from inputs import inputs

def inventory():
    v=Path('verified')
    assert (v/'index.py').samefile(__file__)
    listing=subprocess.check_output(['git','ls-files','-z','--','.']).decode('ascii')
    files={Path(p) for p in listing.split('\0') if p}
    assert v/'index.py' in files
    individual={v/k for k in ('PINS.sha256','verify.py','verify.log','controls.log')}
    files.difference_update(individual)
    ar,tr=inputs()
    external=ar|tr
    assert len(external)==46 and not files.intersection(external)
    files.update(external)
    for p in sorted(files):
        assert p.is_file() and not p.is_symlink() and '\n' not in str(p),p
        with p.open('rb') as f:
            h=file_digest(f,'sha256').hexdigest()
        if p in external:
            assert h==external[p],p
        print(h,'',p)

if __name__=='__main__':
    inventory()
