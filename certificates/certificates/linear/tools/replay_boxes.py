"""Rebuild the return stencil and polar rows, then verify their use at cut 1800.

The compressed file excludes only the nondeterministic timing line. A separate
step checks its digest before evaluating it with the signed lift and trace
sums. Both steps are short enough to run individually on one core.
"""
from pathlib import Path
import argparse, gzip, hashlib, os, subprocess, sys, tempfile
from replay_source import run
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
PROFILE=Path('data/verified_rows.h')
STORED=Path('runs/verified/boxes-rows.gz')
PROFILE_PIN='441f32c6ed3e9f10326fb0b3e4473fd3c3ae8a0cbc02ca3c9f8747199160d001'
RAW_PIN='e9c6dfad4975a13ca11da5940681db4c2435de6ea7dde4519093c3c01652e993'
def sha(data):return hashlib.sha256(data).hexdigest()

def generate(folder,profile,fine):
    hdr=profile.read_bytes()
    print('header',sha(hdr),flush=True)
    if profile==PROFILE:assert sha(hdr)==PROFILE_PIN
    (folder/'return_rows.h').write_bytes(hdr)
    binary=folder/'boxes'
    flags=['-std=c++17','-O3','-ffp-contract=off','-DRETURN_PROFILE','-DBOX_RETURN','-DCUT=1800']
    cmd=['g++',*flags,'-I',folder,'tools/source.cpp','-o',binary]
    print('+',' '.join(map(str,cmd)),flush=True)
    subprocess.run(cmd,check=True)
    result=subprocess.run([binary,str(fine)],capture_output=True)
    print(result.stderr.decode(),end='',flush=True)
    result.check_returncode()
    data,seconds=result.stdout.rsplit(b'# elapsed ',1)
    print('timing',seconds.decode().strip())
    print(data.splitlines()[0].decode(),len(data.splitlines()),'lines')
    print('profile sha256 excluding timing',sha(data))
    assert data.startswith(b'# layers ') and len(data.splitlines())>4000
    return data

def main():
    p=argparse.ArgumentParser()
    p.add_argument('step',choices=('stencil','boxes','boxescontrol'))
    p.add_argument('--profile',type=Path,default=PROFILE)
    p.add_argument('--fine',type=int,default=8)
    p.add_argument('--write',type=Path)
    p.add_argument('--read',type=Path,default=STORED)
    args=p.parse_args()
    Path('scratch').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir='scratch') as base:
        folder=Path(os.path.relpath(base))
        if args.step=='stencil':
            data=generate(folder,args.profile,args.fine)
            if args.write:
                args.write.write_bytes(gzip.compress(data,mtime=0))
                return
            assert sha(data)==RAW_PIN and data==gzip.decompress(STORED.read_bytes())
            print('PASS')
            return
        data=gzip.decompress(args.read.read_bytes())
        print('profile',sha(data),flush=True)
        if args.read==STORED:assert sha(data)==RAW_PIN
        raw=folder/'boxes.txt'
        raw.write_bytes(data)
        control=args.step=='boxescontrol'
        run('python3','tools/source.py',raw,'extended','cut=1800','boxes',
            *(['control'] if control else []),reject=control)
        print('PASS'+(' negative control rejected' if control else ' return'))
if __name__=='__main__':main()
