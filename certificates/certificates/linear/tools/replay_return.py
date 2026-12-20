"""Rebuild the annular return table from data/return_rows.h and check both T's."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from pathlib import Path
import hashlib
import subprocess
import sys
import tempfile
from replay_source import run


BOX = 'c25ef728e06a00dce5e1bb91b857e4d4d6ac7a6bf33df07756b8cb296c90476b'
LOCAL = 'c6e67adfd2f2d601a3e9a93a5e457f2c1a66d914d568f8aaf22a80faa012f421'


def main():
    assert __debug__
    assert set(sys.argv[1:]) <= {'--boxes','--direct'}
    boxes = '--boxes' in sys.argv
    flags = ['-DBOX_RETURN'] if boxes else []
    fine = '8' if boxes else '10'
    header = Path('data/return_rows.h').read_bytes()
    assert hashlib.sha256(header).hexdigest() == '3021d12d32432a4ad0cb4fce0034fd97c3826d40cd0b366e83c402f22d34bfe8'
    Path('scratch').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir='scratch') as d:
        exe = Path(d)/'return'
        out = Path(d)/'return.txt'
        subprocess.run(['g++','-std=c++17','-O3','-ffp-contract=off','-Idata',
                        '-DCUT=1800','-DRETURN_PROFILE',*flags,'tools/source.cpp','-o',exe],check=True)
        data = subprocess.check_output([exe,fine])
        out.write_bytes(data)
        lines = data.splitlines(keepends=True)
        assert lines[-1].startswith(b'# elapsed ')
        digest = hashlib.sha256(b''.join(lines[:-1])).hexdigest()
        print('boxes8' if boxes else 'return10',digest,lines[-1].decode().strip(),flush=True)
        if '--direct' not in sys.argv:
            assert digest == (BOX if boxes else LOCAL)
        cmd = (sys.executable,'tools/source.py',out,'extended','cut=1800','boxes' if boxes else 'local')
        run(*cmd)
        run(*cmd,'control',reject=True)
    print('PASS return table and reduced controls')


if __name__=='__main__':
    main()
