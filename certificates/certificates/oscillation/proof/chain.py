"""Exact scalar consequences. Inputs are the caps certified by the mesh replays."""
from fractions import Fraction as F
from pathlib import Path
import importlib.util,json
import numpy as np
import gmpy2 as mp
from common import trans,Q,up,rat
from rotate import root,envelope
from jetcheck import orders,stresses
import closing,localize,pairing,portable,patchbound,meantrace,meanchange
import refine,inverse,side,tight,meanoutput

_spec=importlib.util.spec_from_file_location("directed_modes","proof/modes.py")
modes=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(modes)
if not __debug__: raise RuntimeError('assertions required')

def exact(x): return F(float(x))
def show(label,*vals): print(label,*map(float,vals))
def caps(values,limits):
    assert all(0<x<F(y) for x,y in zip(values,limits,strict=True))
def jet(d):
    # Treat sums as exact dyadic sums even for the two leading coefficients.
    rr,dr,vv,dv=[[[exact(z) for z in row] for row in d[key]] for key in ('rr','dr','vv','dv')]
    guard=F('1.0000001')
    w=[exact(x)*guard for x in d['weights']]
    caps(w[:3],('12.7','1.27','.034'))
    caps(w[6:],('3.2e-6','9e-6','1.1e-12'))
    v=[]; r=[];low=[];ref=[]
    for k,key in enumerate(('P','B')):
        full=[(a+b)*guard for a,b in zip(vv[k],dv[k],strict=True)]
        v.append(sum(full))
        low.append((vv[k][0]-dv[k][0])/guard-full[1]-full[3])
        pos=full[2]+full[4]+full[5]
        assert low[k]>F('.98') and pos<low[k]*F('.99') and (k or pos<F('.0036'))
        coeff={};fees=F(0)
        r.append(sum((a+b)*guard for a,b in zip(rr[k],dr[k],strict=True)))
        ref.append(sum((rr[k][i]+dr[k][i])*guard for i,(_,j) in enumerate(stresses) if not j))
        for i,(a,b) in enumerate(stresses):
            for j,(m,n) in enumerate(orders):
                z=d[key][i,j]
                A,B=coeff.get((a+m,b+n),(0,0))
                coeff[a+m,b+n]=A+exact(z.real),B+exact(z.imag)
                fees+=guard*(rr[k][i]*dv[1-k][j]+dr[k][i]*(vv[1-k][j]+dv[1-k][j])
                             +F('1e-8')*rr[k][i]*vv[1-k][j])+F('1e-135')
        A,B=coeff.pop((0,1))
        rest=fees+sum(pairing.norm(x,y) for x,y in coeff.values())
        show(key+' low, positive, leading Re and Im, other and fees',low[k],pos,A,B,rest,fees)
        assert A>F('1.67e-5')
        if not k: assert A*A+B*B<F('1.68e-5')**2 and rest<F('3.7e-7')
    l,T=map(F,(closing.LC,closing.T))
    K=F(root(rat(d['kap']))[0])
    assert K>F('.186') and exact(d['lam'])==l
    R=F('5.1e-9')
    for frozen,rad,limits in [
            (0,'.014',('.000410','.000760','3.31e-6')),
            (0,'0',('.000236','.000457','1.76e-6')),
            (1,'.014',('.000149','.000270','7.9e-7')),
            (1,'0',('.000121','.000189','3.7e-7'))]:
        h=F(rad)
        J=F('.000025' if h else '.000010')
        if frozen:
            A=l*F('1e-7');O=l*F('2e-6')
            u=A*w[0]+O*w[6]+J*w[4]
            z=(A*w[1]+O*w[7]+J*v[1])/K
            y=A*w[2]+O*w[8]+J*w[3]
        else:
            A=l*(F('2e-7')+h*F('2e-5'));O=l*(F('2e-6')+h*F('1e-4'))+J
            u=A*w[0]+O*w[4]
            z=(A*w[1]+O*v[1])/K
            y=A*w[2]+O*w[3]
        perturb=[(a+R*b)*guard for a,b in zip((u,z),v)]
        reference=[(ref[k]+perturb[k]+T*w[k+4]/K)*guard/low[k] for k in range(2)]
        totals=[(r[k]+perturb[k])*guard for k in range(2)]+[(y+R*v[0]*v[1])*guard]
        show(('frozen' if frozen else 'affine')+' '+rad+' refs and residuals',*reference,*totals)
        caps(reference,('.0128','.0054'));caps(totals,limits)
    closing.check()
    closing.local()
    localize.check(d)
    inverse.border(d)
    # rotate.finish(1,'e') supplies .090; refine.cutoff is not used here.
    assert F('.090')**2-F('.0128')**2-F('.0054')**2>refine.gap**2
    real,disc=F('.6251'),F('.9752')
    width=max(l-F('23.44'),F('23.49')-l)
    assert width<real*localize.H0 and width+F('.014')<disc*localize.H0<=F('.03901')
    refine.eleventh(d,real,disc)
    pairing.check(d,json.loads(Path(portable.RECORD).read_text()))

def inner_trace(bx,mass,V):
    # Only the trace of this routine is consumed, the multiplier comes
    # from directed_schur. The factor 10 is the degree-nine endpoint norm.
    lo,hi=map(F,trans(mp.log,Q(1600)))
    i,=[i for i,(a,b) in enumerate(zip(bx,bx[1:])) if exact(a)<lo<hi<exact(b)]
    h=exact(bx[i+1])-exact(bx[i])
    trace=10*patchbound.up(mass[i])*patchbound.sqrt(1/(1600*h))
    show('trace',trace)
    return None,trace
def directed_schur(bx,mass,deg):
    return modes.schur(bx,np.array([up(rat(y)**2) for y in mass]),deg)

def patch():
    w=envelope(154000)
    assert w[0]**2+w[1]**2<Q('.005')**2
    assert Q('.123')**2*154000*Q('.15')>(8*Q('2.32'))**2
    show('velocity at and beyond 154000',F(root(w[0]**2+w[1]**2)[1]))
    K=localize.rootkap;pi2=F('6.28')
    hn=patchbound.harmonic(10000)
    assert (F('7.38')+2*hn)/pi2/K**2+(1/pi2/K**2+1600/K)/10001<12**2
    patchbound.angular=inner_trace
    meantrace.schur=directed_schur
    trial=[]
    for k,name in enumerate(('U','Z')):
        with np.load('runs/sharp'+name+'_data.npz') as z:d=dict(z)
        with np.load('runs/patch'+name+'_data.npz') as z:c=dict(z)
        def price(**kw):
            return patchbound.bound(d,c,k==1,localized=True,**kw)
        print('initial',name)
        u,r=price()
        caps([u,r],[('.00006261','.00001139'),('.00003437','.00000927')][k])
        trial.append(u-r)
        print('tight',name)
        def final():return price(G=tight.G,M=tight.M,S=tight.S,t=tight.t,ds=tight.ds)
        u,r=final()
        show('correction',r)
        print('quadruple control')
        c['acc'][0,0]*=4
        z,s=final()
        assert u<(tight.a,tight.b)[k]<z and r<(tight.ur,tight.zr)[k]<s
        v=[patchbound.up(a)+patchbound.up(b) for a,b in zip(d['vv'],d['dv'],strict=True)]
        S,t,ds=pairing.S,pairing.t,meanchange.ds
        high=localize.modulus(complex(d['scale']))*(2*S*ds*v[3]+S*t*v[4]+t*t*v[5])
        show('higher V',high)
        assert high<F(('1.62e-8','1.27e-8')[k])
    assert trial[1]<F('.00002510')
    patchbound.phase(*trial)

def mean():
    # Enclosed by proof/output and proof/modes. Frozen narrow product
    # caps enter the unreduced rational comparison in tight.mean().
    def products():
        return tuple(F(x)+meanoutput.tail*F(t) for x,t in zip(
            ('.0113400177','.00023143135','.00025471970'),('.000018','.000230','.000230')))
    meanoutput.products=products
    tight.mean()
    side.check()
    X,_=side.cubic()
    caps([X[1]],['.0043420920'])
    assert X[0]>F('.0015649494')
    # Illustrate the energy conclusion also at the coarser stated endpoints.
    r=F('.000282')/F('.186')
    E=(F('1.803')-r)**2/(4*F('.0453862')),(F('1.804')+r)**2/(4*F('.0158556'))
    show('energy using coarser endpoints',*E)
    assert F('17.8762')<E[0]<E[1]<F('51.3997')
if __name__=='__main__':
    with np.load(portable.JET) as z:d=dict(z)
    jet(d)
    patch()
    tight.crossing(d)
    mean()
    print('PASS exact scalar consequences')
