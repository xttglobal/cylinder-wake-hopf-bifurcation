"""Require the complete mesh runs before accepting the scalar consequences."""
import hashlib, re, sys
from pathlib import Path
import numpy as np
import base, conform
from common import rat, trans, mp

def log(name):
    z=Path('proof/'+name+'.txt').read_text().splitlines()
    assert z and not any('SAMPLE' in v or 'Traceback' in v for v in z)
    return z

def completions(name,shape,runs,ids):
    z=log(name)
    assert [s for s in z if s.startswith('COMPLETE')]==[
        f'COMPLETE {n} {m} {n*m} cells' for n,m in shape]
    assert [s.split()[1] for s in z if s.startswith('PASS ')]==runs
    assert z[-1].startswith('PASS '+runs[-1]+' ')
    assert [s for s in z if s.startswith('trial ')]==[
        'trial runs/'+k+' '+sha for k,sha in ids]
    print('checked',name,*shape)

def fixed():
    with np.load('runs/jetC_data.npz') as z:
        trials=list(zip(('jetCu','jetCz'),z['trials'],strict=True))
    sharp=[]
    for k,s in zip('UZ',[(927,99),(594,102)],strict=True):
        with np.load('runs/sharp'+k+'_data.npz') as z:
            sharp.append(('sharp'+k,str(z['sha'])))
        completions('change-'+k,[s],['changes-'+k],sharp[-1:])
    completions('distance',[(1109,99),(815,102)],['distance-U','distance-Z'],sharp)
    completions('fixed',[(536,49)]*3,['compression','products'],trials)
    z=log('output')
    with open('runs/mean.npz','rb') as h: sha=hashlib.file_digest(h,'sha256').hexdigest()
    assert z[-1]=='COMPLETE 535 116 62060' and 'mean trial, source hash '+sha in z
    print('checked output mean',sha)
    z=log('control')
    assert all(sum(s.startswith(f'{fn} {k} rejects sample,') for s in z)==1
               for fn in ('changes','mean') for k in 'UZ')
    assert [int(s.split()[1]) for s in z if s.startswith('rule ')]==[8,15,17,18,20,25]
    print('checked quadrature and controls')

def base_mesh(name,n,m):
    z=log('base-'+name)
    assert re.fullmatch(r'COMPLETE '+name+r' [0-9a-f]{64}',z[-1])
    assert [s for s in z if s.startswith('mesh ')]==[
        f'mesh {name} {n} {m} mode {not name.startswith("sep")}']
    x,t,A,R=base.read(name)
    assert (len(x),len(t))==(n+1,m+1) and A.shape==R.shape+(11,11)
    assert R.shape==(n,m,14 if name.startswith('sep') else 12) and R.min()>=0
    assert x[0]==t[0]==0 and t[-1]==np.pi and min(np.diff(x))>0 and min(np.diff(t))>0
    assert trans(mp.exp,rat(x[-1]))[0] > (17000 if name.startswith('sep') else 154000)
    print('checked base',name,n,m,z[-1].split()[-1])

def trials():
    conform.trials()
    for name,n,m in [('jet',536,49),('U',766,51),('Z',652,55)]:
        base_mesh(name,n,m)
        for run in (name,'double' if name=='jet' else 'patch'+name):
            z=log('test-'+run)
            assert [s for s in z if s.startswith('COMPLETE')]==[z[-1]]
            assert z[-1]==f'COMPLETE {run} {n} {m} {n*m}'
            print('checked',run,n,m)

def separation():
    for name,n,m in [('sep1',464,50),('sep2',160,31)]:base_mesh(name,n,m)
    import rotate
    rotate.poincare()
    rows=rotate.rows()
    assert len(rows)==24
    import response2
    with np.load('runs/jetC_data.npz') as z:
        assert z['kap']==rows[1,'e']['kap']==rows[1,'o']['kap']
    assert response2.KAP==rows[2,'e']['kap']==rows[2,'o']['kap']
    counts={}
    for (k,par),row in rows.items():
        n,m=(464,50) if k==1 else (160,31)
        name='sep-'+str(k)+par
        z=log(name)
        mesh,=[v.split() for v in z if v.startswith('mesh ')]
        assert list(map(int,mesh[1:3]))==[n,m]
        p=int(mesh[4])
        assert 4<=p<=7
        key=n,m,p,par
        if key not in counts:counts[key]=conform.check(*key)
        tree,=[v.split() for v in z if v.startswith('nodes ')]
        assert int(tree[1])==2*n*m-1
        assert int(tree[5])==(counts[key] if k!=12 else (n*(p-1))*(2*m*(p-1)))
        assert z[-2].startswith('COMPLETE ') and z[-1].startswith('seconds ')

if __name__=='__main__':
    if sys.argv[1:]:
        for k in sys.argv[1:]:{'fixed':fixed,'trials':trials,'separation':separation}[k]()
        print('SAMPLE selected gates only')
    else:
        fixed()
        trials()
        separation()
        print('PASS all oscillation mesh gates')
