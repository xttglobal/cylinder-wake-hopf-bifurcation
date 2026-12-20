"""Trace the inputs shared between the steady and observation calculations.

From flux, python3 -B link_inputs.py ../../oscillation/runs/base_spline.npz ../runs/exterior_a/density.bin ../runs/exterior_b/density.bin
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import hashlib
from pathlib import Path
import sys
import circle_tables

C='262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'
# Three pinned lines in the source table report.
near={
 'source10.txt':'2036038e7a16050a9521eced361658017093cbba81945ec6ba7f04332104eafe',
 'source1800.txt':'313f82c9c2fd79b0a995599749da4e5ac6a93d073d83547d973f325fa4354a4e',
 'grad1600.txt':'05e6bb350cd7136dbbe2207a8104032555a0bc79c3fcefefa3d6895688f592c3'}
def sha(name):
    return hashlib.sha256(Path(name).read_bytes()).hexdigest()

def log(name):
    return Path('../runs',name+'.log').read_text().splitlines()

def verify(lines,files):
    for name,digest in files.items():
        assert lines.count(digest+'  '+name)==1, name

def source(digests):
    assert digests==near

def main(candidate,da,db):
    import ray_mass
    assert __debug__ and sha(candidate)==C
    source({file:sha(file) for file in near})
    print('C',C)
    print('near tables',*near)
    basic={f:sha(f) for f in ('flow.npz','jet.npz')}
    print('reference, jet',*basic.values())
    q={f:sha(f) for f in ('../runs/local_rows.txt','../tpc/d4c.cpp','incidents.cpp','sweep.inc')}
    # The recorded incident calculation predates the standalone driver guard.
    cpp=Path('incidents.cpp').read_bytes()
    assert cpp.endswith(b'#endif\n') and cpp.count(b'#ifndef INC_NO_DRIVER\n')==1
    assert Path('recorded/incidents.cpp').read_bytes()==cpp[:-7].replace(b'#ifndef INC_NO_DRIVER\n',b'')
    old=sha('recorded/incidents.cpp')
    p={'prices.txt' :sha('prices.txt')}
    tenths=Path('prices.txt').read_text().split()
    assert len(tenths)==120
    for build,jet,incident,harmonic,exterior,density in (
            ('a','direct','a','a','direct',da),
            ('b','replay','b','b','replay',db)):
        print('build',build)
        lines=log('jet_C_'+jet)
        assert 'reference '+basic['flow.npz']+' candidate '+C in lines
        assert lines[-2:]==['END OK','CONTROL half table NOT-OK']
        lines=log('incident_'+incident)
        if old+'  incidents.cpp' in lines:
            verify(lines,basic|near|q|{'incidents.cpp':old})
        else:
            verify(lines,basic|near|q)
        assert 'CONTROL NOT-OK as required' in lines and any(
            l.startswith('END OK shells 0 to 18 ') for l in lines)
        lines=log('harmonic_'+harmonic)
        verify(lines,basic)
        assert 'prices tenths '+' '.join(tenths) in lines and lines[-1]=='END OK'
        assert 'CONTROL 10 rejected for constant mode' in lines
        verify(log('exterior_'+exterior),basic|q|p)
        d={'../runs/exterior_'+build+'/density.bin':sha(density)}
        print('density',*d.values())
        ray_mass.run(density)
        verify(log('side_direct_'+build),q|p|d)
        table='../runs/circles_'+build+'.txt'
        verify(log('compare_'+build),q|p|d|{table:sha(table)})
        circle_tables.main(build,'../runs/orbit_'+build+'.log',
                           '../runs/cross_'+build+'.log',table)
    # A table from a different cut cannot fill the same slot.
    try:source(near|{'source1800.txt':sha('source10.txt')})
    except AssertionError:print('REJECT swapped cut')
    else:raise AssertionError('swapped cut accepted')
    print('LINKS OK')

if __name__=='__main__':main(*sys.argv[1:])
