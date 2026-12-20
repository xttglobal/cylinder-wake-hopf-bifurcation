"""Require rejection of three specific perturbations of the shared field."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import subprocess, re
archive='data/base_spline.npz'
digest='262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'
for name in ('branch','variation','transport'):
    cmd=['bash','tools/transport.sh',archive] if name=='transport' else ['python3','tools/'+name+'.py',archive,digest]
    result=subprocess.run(cmd+['--control'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    out=result.stdout
    print(name,out,flush=True)
    assert result.returncode==1 and 'Traceback' not in out and 'file '+digest in out
    assert out.splitlines()[-1]==('OUTSIDE or unproved' if name=='branch' else 'REJECTED')
    if name=='branch':
        assert 'control True' in out and 'failures 935' in out and float(re.search(r'worst \(([^,]+)',out)[1])>1
    if name=='variation':
        assert 'slope x2 True' in out and float(re.search(r'R 6400 volume, circle, global, local (\S+)',out)[1])>11.603
    if name=='transport':
        assert float(re.search(r'spline annulus \[\s*(\S+)',out)[1])>1000
print('All three mathematical controls rejected.')
