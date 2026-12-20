"""Directed cell projection, matrix verification and Poincare constants."""
from common import *
from math import comb
import base,sys,time,resource,fem,flow,closing
def bernstein():
    # P_j(2x-1), elevated from degree j to 10.
    def a(j,k):
        return Q(sum((-1)**(j-i)*comb(j,i)**2*comb(10-j,k-i)
                     for i in range(j+1) if 0<=k-i<=10-j),comb(10,k))
    return np.array([[bpair(a(j,k),a(j,k)) for k in range(11)] for j in range(11)]).transpose(0,2,1).copy()
def parameters(k):
    eta,th,c=(.45,1.,.45) if k==12 else (.35,.5,.3)
    gl,loss=(.026,.0075) if k==1 else (.010,.008 if k==12 else .004)
    return eta,th,c,gl,loss
def get(k,p,par,fill=True):
    start=time.monotonic()
    assert 1<=k<=12 and 4<=p<=7 and par in ('e','o')
    bx,bt,A,T=base.read('sep1' if k==1 else 'sep2')
    Fl=flow.Base(base.base)
    eta,th,c,gl,loss=parameters(k)
    om=k*closing.FREQ
    de,kap=fem.rates(om,Fl.lam,eta,th)
    if k==1: de=fem.rates(om,Fl.lam,eta,1.)[0]
    assert Fl.lam==closing.LC
    F=fem.Fem(Fl,bx,bt,par,kap,p=p,q=9,chunk=64)
    et,ce,delta,ka,w,la,lm=map(rat,(eta,c,de,kap,om,F.lam,loss))
    lim=1-et-ce-rat(gl)
    K=np.array([box(x) for x in (ce*ka-delta*w+lm,delta**2*la**2/(4*et),delta*la/2,la)])
    nx,nt=F.nx,F.nt
    assert A.shape==(nx,nt,14,11,11) and T.shape==A.shape[:3] and T.min()>=0
    data=np.empty((nx,nt,3))
    assert api('cellmax',1,5,'cells')(nx*nt,bernstein(),A,T,K,data)==nx*nt
    assert np.isfinite(data).all()
    C=fem.Cells(F,om,eta=eta,th=th,c=c,loss=loss,safety=.001+gl,
                rotation=1. if k==1 else None,upper=data[:,:,2])
    assert not C.bad and C.de==de and C.kap==kap
    print('partition',len(C.cells),'seconds',time.monotonic()-start)
    C.el=[None]*(nx*nt)
    row=[]
    seen=np.zeros((nx,nt),np.int64)
    C.pc={}
    C.poly={}
    z,w,p0=rule(18)
    lg,lgn=leg(18),legnorm(18)
    xx=list(map(rat,bx))
    tt=list(map(rat,bt))
    def area(a,b):
        return box(a*b*ANGLE[0],a*b*ANGLE[1])
    inv=lambda a,b:box(1/(a*b*ANGLE[1]),1/(a*b*ANGLE[0]))
    cells=np.array([[area(r-l,v-u) for u,v in zip(tt,tt[1:])] for l,r in zip(xx,xx[1:])])
    r2=[trans(mp.exp,2*a)[0] for a in xx]
    moments=api('moments',3,12,'cells')
    verify=api('verifyrows',2,5,'cells')
    top=Q(0)
    order=0
    high=0
    for i0,i1,j0,j1,kind,tau,ob,zb in C.cells:
        seen[i0:i1,j0:j1]+=1
        ids=(np.arange(i0,i1)[:,None]*nt+np.arange(j0,j1)).ravel()
        d=rat(data[i0:i1,j0:j1,2].max())
        if kind==0:
            assert d<=0
            for j in ids:C.el[j]=[]
            continue
        e=i0*nt+j0
        assert kind in (1,2)
        mx,mt=map(int,C.mxt[e]) if kind==2 else (0,0)
        assert kind==1 or len(ids)==1
        order=max(order,mx,mt)
        assert order<=7
        a,b=xx[i1]-xx[i0],tt[j1]-tt[j0]
        # Cell remainder: int |v-Pv|^2 <= mu int |grad v|^2 with the projection constant M'(m) (C.MUP, proof/projpoinc.py),
        # not the constrained eigenvalue M(m) (C.MU), which exceeds M'(m) for m >= 2 (Section 14.1 of the paper).
        mu=max(a*a/rat(C.MUP[mx]),(b*ANGLE[1])**2/rat(C.MUP[mt]))
        if max(mx,mt)>=2: high+=1
        cap=lim/mu-d
        if fill: tau=float(cap*Q(999999,1000000))
        assert 0<rat(tau)<=cap
        region=np.array([area(a,b),inv(a,b)])
        par0=np.array([box(x) for x in (1/rat(tau),rat(ob),rat(zb.real),rat(zb.imag))])
        n=2*(1+mx)*(1+mt)
        mat=np.empty((n,n,2))
        price=np.empty(1)
        assert moments(len(ids),mx,mt,K,lg,lgn,w,ids,A,data,cells,region,par0,mat,price)==len(ids)
        val,V=np.linalg.eigh((mat[:,:,1]-mat[:,:,0])*.5)
        pos=val>0
        Y=np.ascontiguousarray(V[:,pos]*np.sqrt(val[pos]/region[0,1]))
        Z=np.ascontiguousarray(V[:,~pos]*np.sqrt(-val[~pos]))
        cost=np.empty(1)
        r=Y.shape[1]
        assert verify(n,r,region,mat,Y,Z,cost)==n
        top=max(top,(rat(cost[0])+rat(price[0]))/(ka*r2[i0]))
        rr=list(range(len(row),len(row)+r))
        for j in ids:C.el[j]=rr
        if kind==2:
            C.pc[e]=(1,1,*np.split(Y,2))
            row.extend([(0.,0.)]*r)
        else: row.extend(Y.T)
    assert (seen==1).all() and all(a is not None for a in C.el)
    C.w,C.e,C.rows=np.ones(len(row)),np.array(row),range(len(row))
    C.gamma=up(top)
    print('remainder constant projection MUP, cells of degree >= 2',high)
    print('cells',k,par,'order',order,'rows',len(row),'gamma',C.gamma,
          'seconds %.2f peak %.3f GiB'%(time.monotonic()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
    assert C.gamma<1e-5
    return F,C,om,A,T
if __name__=='__main__':
    for k in sys.argv[1:]:get(int(k),7,'e')
