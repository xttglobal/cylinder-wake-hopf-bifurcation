"""Common-file separation and exclusion tests. See Section 14."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np
import time,sys,resource,json
from mpmath import iv
import cert2,meshcert,joint,offmesh,shared
import flow,fem,closing

def parameters(k):
    eta,th,c=(.45,1.,.45) if k==12 else (.35,.5,.3)
    gl,loss=(.026,.0075) if k==1 else (.010,.008 if k==12 else .004)
    return eta,th,c,gl,loss

def bounds(F,C,k,om,gradloss,gamma,sigma,a,mass):
    # Use the actual dyadic parameters used by the cell verifier.
    iv.prec=130
    m=iv.mpf
    l,kap,c,eta,de,w,A,B=map(m,(F.lam,F.kap,C.c,C.eta,C.de,om,a,mass))
    d=iv.sqrt(1+de**2)
    assert 1<=k<=12 and F.lam==closing.LC and w==m(k*closing.FREQ)
    assert (k==1 and 0<sigma<=.1) or sigma==0
    if k==1:
        h=m('.03901')
        rad=m('.014')
        dn=m('.000382')+m('.10343')*h+m('.0012501')
        change=d*dn
        theta=m('.023')
    else:
        h=m('.02501')
        rad=m(0)
        dn=m('.002511')*k
        change=de*dn
        theta=m('.008')
    ec=m('2e-7')+rad*m('2e-5')
    ey=m('2e-6')+rad*m('1e-4')
    Dc=l*ec*m('66.5')/iv.sqrt(iv.sqrt(8*kap))
    D=h/(l-h)+Dc
    W=h*m('.32')+l*ey
    M=W+dn/iv.sqrt(kap)
    gl=d*D+theta
    loss=change+(d*W)**2/(4*theta)
    assert gl<gradloss and loss<C.loss
    assert F.bx[-1]>9.741 and F.bx[0]==0 and F.bt[-1]==np.pi
    d0,d1,d2,_=offmesh.bounds(17000)
    N=l*d0+de*l*d1/2+(de*l)**2*(1+d2)/(4*eta)+c*kap+m(C.loss)-de*w
    assert N<0
    c0=c-m(gamma)-d*Dc
    target=c0 if k==12 else (c0-d*m(sigma))/(1+((m(sigma)+D)/A)**2+(M/B)**2)
    print('k',k,'D,M',float(D.b),float(M.b),'loss,gradloss',float(loss.b),float(gl.b),
          'offmesh',float(N.b),'sigma',sigma,'target',target,flush=True)
    return float(target.a)*(1-1e-12)

def run(base,prefix,k,par='eo',sigma=closing.SIGMA,a=.2,mass=.15,prepare=False,onlycells=False,
        nz=112,p=7,**grid):
    ks=(k,) if isinstance(k,int) else tuple(k)
    assert ks and all(isinstance(i,int) and 1<=i<=12 for i in ks)
    assert len(set(ks))==len(ks) and par in ('e','o','eo')
    t0=time.time()
    shared.check(base)
    Fl=flow.Base(base)
    bx,bt=fem.grid(Fl,**grid)
    coef=prefix+'_coef.npz'
    cell=prefix+'_cell.npz'
    if prepare:
        meshcert.run(base,prefix,**grid)
    for path in (coef,cell):
        with np.load(path) as f,np.load(base) as b:
            sha=str(b['flow_sha256'])
            assert str(f['flow_sha256'])==sha
            assert np.array_equal(f['bx'],bx) and np.array_equal(f['bt'],bt)
    passed=[]
    for k in ks:
        passed.extend(one(k,par,Fl,bx,bt,p,cell,coef,nz,onlycells,sigma,a,mass,sha))
    print('elapsed %.1fs peak %.4f GiB'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
    assert onlycells or len(passed)==len(ks)*len(par) and all(passed)

def one(k,par,Fl,bx,bt,p,cell,coef,nz,onlycells,sigma,a,mass,sha):
    t0=time.time()
    eta,th,c,gl,loss=parameters(k)
    om=k*closing.FREQ
    kap=fem.rates(om,Fl.lam,eta,th)[1]
    F=fem.Fem(Fl,bx,bt,par[0],kap,p=p,chunk=64)
    C=fem.Cells(F,om,eta=eta,th=th,c=c,loss=loss,safety=.001,
                rotation=1. if k==1 else None)
    g,o=cert2.cells_rig(F,C,cell,om,ND=-1,nz=nz,adapt=True,gradloss=gl,fill=k==1)
    print('mesh',F.nx,F.nt,'rows',len(C.rows),'gamma',g,'elapsed',time.time()-t0,flush=True)
    assert not C.bad and g>=0
    passed=[]
    for stream in par:
        F.par=stream
        F.number()
        q=int(k==1 and stream=='e')
        goal=bounds(F,C,k,om,gl,g,sigma if q else 0.,a,mass)
        if onlycells:continue
        print('START k',k,'stream',stream,'a,b',a,mass,'goal',goal,flush=True)
        sweep=joint.Sweep(F,C,om*1j,a,mass,coef,static=k==12)
        mat=sweep.run()
        val=joint.upper(mat,q)*sweep.tab.inflate*(1+1e-12)
        if q:
            ctl=joint.upper(mat,0)*sweep.tab.inflate
            print('simple exclusion control',ctl,flush=True)
            assert ctl>goal
        passed.append(val<goal)
        print('RESULT k',k,'stream',stream,'q',q,'upper',val,'target',goal,
              'PASS' if passed[-1] else 'FAIL','elapsed',time.time()-t0,flush=True)
        if passed[-1]:
            record=dict(flow=sha,k=k,par=stream,q=q,sigma=sigma if q else 0.,
                        nx=F.nx,nt=F.nt,p=p,nz=nz,rows=len(C.rows),gamma=float(g),fill=k==1,
                        a=a,mass=mass,kap=F.kap,delta=C.de,upper=float(val),target=goal)
            if q: record['control']=float(ctl)
            print('SEPARATED',json.dumps(record,sort_keys=True,allow_nan=False),flush=True)
        del sweep,mat
    return passed

if __name__=='__main__':run(**eval('dict(%s)'%sys.argv[1]))
