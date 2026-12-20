"""Crossing and cubic comparisons on the crossing interval. See Section 6."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
from fractions import Fraction as Q

import numpy as np

from localize import lc,H0,T0,x,y,u,v,main,rootkap,restrict,bracket
from refine import gap
from pairing import lam
import patchbound
import overlap
import meanoutput as m

G,M = Q('4.2e-9'),Q('1.092e-7')
S,t,ds = Q('.026'),Q('.000597'),Q('.000195')
a,b = Q('.00003467'),Q('.00002262')
ur,zr = Q('5.89e-6'),Q('6.41e-6')
share = Q('.15')


def crossing(d):
    assert M==Q('.35')*Q('3.12e-7')<Q('2e-6')
    for key in ('P','B'):
        assert sum(Q(float(d[key][i,j].real)) for i,j in [(0,2),(2,0)])>main
    def bound(s,t):
        return restrict(d,s,t,G,gap=gap,adjoint_pair=True)
    t0=Q('.00402')
    p,r,q=bound(Q('.028'),t0)
    e=p-r*(q/gap-Q('.00004018')-Q('.00003437'))/main
    assert 0<e<t<Q('.003')<p
    l,h=Q('23.4639607'),Q('23.4639762')
    _,wl,wr=bracket(l,h,t)
    assert Q('8.5560509')<wl<wr<Q('8.5560587')
    assert max(lc-l,h-lc)<S*H0 and max(lam-l,h-lam)<ds*H0
    old=max(lam-Q('23.463916'),Q('23.464021')-lam)/H0
    assert ds<share*old and t<share*t0
    print('crossing, left null vector bound at the zero using B, and old, frequency endpoints',*map(float,(e,p,wl,wr)))
    C,Y=Q('.00000684'),Q('.000466')
    disc=Q('.2761')
    assert S+Q('.01')/H0<disc
    p=Q('.110')
    for i in range(2):
        p0=p
        p=bound(disc,p0)[0]
        assert p<p0
    _,ru,rz=bound(S,t)
    A,F=ru/gap,rz/gap
    inner=Q('.034')+Q('1.27')*A/rootkap+Q('12.7')*F+92*A*F
    outer=Q('1.1e-12')+Q('9e-6')*A/rootkap+Q('3.2e-6')*F+A*F/rootkap
    loss=bound(S,Q(1))[0]/(1-t)
    assert p<Q('.007159') and loss<Q('.01139')
    fixed=(1+Q('.03901')/lc)*T0*p/Q('.01')
    g=Q('23.49')*T0*(inner*C+outer*Y)/(main*(1-loss))
    assert fixed<Q('.00089630') and g<Q('.00061204')
    e=fixed+g
    assert e<Q('.001509')<fixed+2*g
    assert u>0 and v>0
    for X,U,lo,hi in [(x,u,'.09567','.09870'),(y,v,'.39844','.40147')]:
        assert Q(lo)<(X+U*(2*l-lc))/lc-e<(X+U*(2*h-lc))/lc+e<Q(hi)
    print('disc, loss, fixed, variable, total',*map(float,(p,loss,fixed,g,e)))


def modes():
    for side,limit,rest in [('U',a,ur),('Z',b,zr)]:
        with np.load('runs/sharp'+side+'_data.npz') as f:
            d=dict(f)
        with np.load('runs/patch'+side+'_data.npz') as f:
            c=dict(f)
        def price():
            return patchbound.bound(d,c,side=='Z',localized=True,G=G,M=M,S=S,t=t,ds=ds)
        print(side)
        x,y=price()
        print('remainder',float(y),'quadrupled constant stress control')
        c['acc'][0,0]*=4
        z,w=price()
        assert x<limit<z and y<rest<w
    data=overlap.products()
    x=overlap.bound(data,a,b)
    bad=overlap.bound(data,2*a,2*b)
    assert x<Q('1.16097e-7')<bad
    print('harmonic, control',float(x),float(bad))


def changes(records=None):
    from pathlib import Path
    upper=[]
    for side,limits in [('U',('2.169e-7','1.195e-7','9.643e-7','6.038e-7','1.62e-8')),
                        ('Z',('6.297e-7','2.342e-7','9.311e-7','3.470e-7','1.27e-8'))]:
        path='runs/sharp'+side
        report=Path('runs/mean-change-'+side+'.log') if records is None else records[side]
        lines=report.read_text().splitlines()
        n,m={'U':(927,99),'Z':(594,102)}[side]
        assert len(lines)==7, 'incomplete report'
        with np.load(path+'_data.npz') as data, np.load('runs/patch'+side+'_data.npz') as patch:
            assert bool(data['adj'])==bool(patch['adj'])==(side=='Z')
            assert data['grid']==patch['grid'] and data['sha']==patch['sha']
            sha,corrected=str(data['sha']),str(patch['corrected'])
            assert lines[0]=='trial '+path+' '+sha
            assert lines[1]==f'shape {n} {m}'
            assert lines[-1]==f'COMPLETE {side} {n} {n} {sha} {corrected}', 'invalid completion'
        setup,elapsed=map(str.split,lines[2:4])
        assert len(setup)==2 and setup[0]=='setup' and Q(setup[1])>=0
        assert len(elapsed)==5 and elapsed[0]=='elapsed' and elapsed[2:4]==['peak','KiB']
        assert Q(elapsed[1])>=0 and int(elapsed[4])>0
        u,v=map(str.split,lines[4:6])
        assert len(u)==11 and len(v)==7
        assert u[0]=='parts' and u[4]=='combined' and u[6:8]==['higher','V'] and u[9]=='control'
        assert v[:2]==['L4','dual'] and v[5]=='combined'
        caps=list(map(Q,limits))
        assert Q(u[10])>Q('.026000001')
        assert all(0<Q(val)*Q('1.000000001')<cap for val,cap in zip([u[1],v[2],u[5],v[6],u[8]],caps,strict=True))
        upper.append(caps)
    print('both changes and phase controls verified')
    return [sum(x) for x in zip(*upper)]

def mean():
    e0,h0,e1,h1,_=changes()
    assert (e1,h1)==(m.energy,m.holder)
    d=dict(a=a,b=b,u=Q('5.893e-6'),w=Q('6.412e-6'))
    assert ur+share*Q('1.62e-8')<d['u'] and zr+share*Q('1.27e-8')<d['w']
    e=share*e1+(1-share)*e0
    h=share*h1+(1-share)*h0
    r=m.trial(**d,holder=h)
    i,o=m.coefficients(**d,energy=e)
    p=m.incident(**{k:d[k] for k in 'abu'})
    x=r+i*Q('.019')+o*Q('.35')*Q('1.85')
    assert x<Q('4.16094e-7')<2*x
    scale=10**6*Q('1.006057')
    assert scale*i<Q('16.40676') and scale*o<Q('.00627786') and p<Q('.00820960')
    assert scale*i<Q('16.41')<2*scale*i and scale*o<Q('.00628')<2*scale*o
    assert p<Q('.00821')<2*p
    room=m.room()+(1+Q('.00602')/Q('.99398'))*(Q('.9005')-Q('.4161')-Q('.1161'))
    print('fixed, variable coefficients, room',*map(float,(x,scale*i,scale*o,p,room)))
    assert Q('.9809')<room<Q('.9811')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    with np.load('runs/jetC_data.npz') as d:
        crossing(d)
    modes()
    mean()
