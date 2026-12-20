"""Bound T, T0 and the Y_e source dual norm. See Section 11.
Supply the complete profile from source.cpp. Executed with assertions.
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys,time
import numpy as np
import gmpy2
import ball as bl
from ball import LD,B
import patches,tube,flowb
from strip import hull
from replay_source import pin
from positive import norm,sum_up,add_up

CUT=1800 if __name__=='__main__' and 'cut=1800' in sys.argv[2:] else 1600
SL=1+1e-9
lam=23.4900000001
def read(name):
    pin(name)
    with open(name) as fh:
        head=next(fh)
        assert head.startswith('# layers')
        assert ('cut' not in head and CUT==1600) or head.split()[-2:]==['cut',str(CUT)]
        line=next(fh).split();assert line[0]=='center'
        A=np.array(line[1:],float).reshape(3,3)
        V=np.array([list(map(float,s.split()[1:11])) for s in fh if s.startswith('tile ')])
    # Covers everything beyond 10^40, also in the derivative estimate.
    A+=1e-12
    assert np.isfinite(V).all() and np.isfinite(A).all() and A.min()>0
    assert V[:,4:].min()>=0
    y=[];angles=[]
    edge=2.
    for p in np.unique(V[:,0]):
        part=V[V[:,0]==p];q=part[0,1]
        assert edge==p and np.all(part[:,1]==q) and q>=p and (p==CUT or p<q)
        assert part[0,2]==0 and np.all(part[:-1,3]==part[1:,2]) and part[-1,3]>=bl.PI.hi()/SL
        assert (B(LD(part[-1,3]))-bl.PI).lo()>0 and (part[:,3]>part[:,2]).all()
        y.append((p,q,np.r_[part[:,2],part[-1,3]],(part[:,4:7]+part[:,7:]+1e-12)*SL))
        angles.extend(part[:,2]);edge=q
    assert y[-1][0]==y[-1][1]==CUT
    if CUT==1800:
        print(head.strip(),'P only, center and derivative',A[:,0]*SL,flush=True)
        with open(name) as fh:
            rows=[s.split() for s in fh if s.startswith('tile ') and float(s.split()[2])<=1600]
        inner=np.array([z[1:] for z in rows],float)
        assert inner.shape[1]==11 and np.array_equal(inner[:,:10],V[V[:,1]<=1600])
        assert inner[-1,1]==1600 and inner[:,10].min()>0
        change=max(2*A[2,0],(inner[:,4]+inner[:,7]).max()+1e-12)*SL
        gradient=max(A[2,0],inner[:,10].max()+1e-12)*SL
        print('on disc r<=1600 change',change,'gradient',gradient)
        assert change<1.22e-5 and gradient<5.85e-7
        return A*SL,y,np.unique(angles)
    # In class e every source layer used the long-range derivative
    # estimate for W. For the potential gradient use r/(r-R)<1.001.
    ge=1.001*np.max(y[-1][3][:,2])/1600
    ye=norm(*A[:2,2])*SL+2*ge
    te=(33.4571*ye+np.sqrt(2*np.pi)*1600*ge)*SL
    print('class e derivative on disc',ge,'Y0',ye,'te',te)
    assert ge<5.1e-14 and te<3.66e-6
    print(head.strip(),'center and derivative',A,flush=True)
    return A*SL,y,np.unique(angles)

def grids(F,T):
    # Narrow dyadic bands around profile boundaries reduce the effect
    # of covering them twice. Exact overlap checked below, independently.
    x0=np.log([q[0] for q in T])
    y0=np.unique(np.concatenate([q[2] for q in T]))*F.nth/np.pi
    dy=2**-24;dx=2**-23
    t0=np.rint(y0/dy)*dy;x0=np.rint(x0/dx)*dx
    extra=np.r_[np.linspace(0,F.nth,257),t0-dy,t0+dy]
    x,t=patches.grid([F],x0[-1]+dx,np.r_[x0-dx,x0+dx],extra)
    assert x[0]==0 and t[0]==0 and t[-1]==F.nth
    assert np.all(np.diff(x)>0) and np.all(np.diff(t)>0)
    return x,t
def hb(A):return hull(A.lo().min((0,2)),A.hi().max((0,2)))
def trig(t,F):
    K=B(t)*bl.PI/LD(F.nth);lo,hi=K.lo()[:-1],K.hi()[1:]
    H=hull(lo,hi)
    return lo,hi,bl.fun(gmpy2.sin,H,1),bl.fun(gmpy2.cos,H,1),(K[1:]-K[:-1]).hi()
def pack(z,lo,hi):
    p,q,c,v=z
    i=np.searchsorted(c,lo,side='left')-1;j=np.searchsorted(c,hi,side='right')-1
    i=np.maximum(0,i);j=np.minimum(len(v)-1,j)
    assert (j>=i).all()
    return np.stack([np.max(v[a:b+1],0) for a,b in zip(i,j)])
def bulk(F,D,A,T):
    x,t=grids(F,T)
    net=patches.Nets(F,x,t)
    lo,hi,S,C,dy=trig(t,F)
    R=bl.expb(B(x))
    assert R.lo()[-1]>CUT and R.hi()[-2]<CUT
    tabs=[pack(z,lo,hi) for z in T]
    total=np.zeros(3)
    for e,(a,b) in enumerate(zip(x[:-1],x[1:])):
        vals=[tab for (p,q,_,_),tab in zip(T[:-1],tabs) if R.hi()[e+1]>=p and R.lo()[e]<=q]
        if R.lo()[e]<=2:vals.append(np.broadcast_to(2*A[2],tabs[0].shape))
        V=np.maximum.reduce(vals)
        X=hull(a,b);E=bl.expb(-X)
        H=net.jet(e)
        P=H[1,0]+((X*LD(2)-LD(1))*E*S)[None,:,None]
        Q=H[0,1]-((X*LD(2)+LD(1))*E*C)[None,:,None]
        delta=D.bound(a,b,lo,hi)/F.lam*SL
        # Jensen on each tensor net. Integrals of Bernstein weights
        # over the unit interval equal the reciprocal of their count.
        def average_square(B0):
            v=B0.a().transpose(0,2,1).reshape(-1,len(dy))
            return sum_up(v*v)/len(v)
        W=np.sqrt(average_square(P)+average_square(Q))+delta
        total=add_up(total,(b-a)*sum_up((W*W*dy)[:,None]*(V*V)))
    circ=tabs[-1]
    h=lam*(Q.a().max((0,2))+norm(P.a().max((0,2)),Q.a().max((0,2)))+2*delta)[:,None]*circ
    M=2*sum_up(dy[:,None]*h); H2=2*sum_up(dy[:,None]*(h*h))
    return lam*np.sqrt(2*total)*SL,M*SL,H2*SL

def lift(F,D,project=False):
    # Integrate the squared norm of the trace-free matrix of the
    # constant lift. X is a log radius, and the integration is physical.
    end=.693148
    x,t=patches.grid([F],end,np.linspace(0,end,257),np.linspace(0,F.nth,769))
    assert bl.expb(B(LD(end))).lo()>2
    net=patches.Nets(F,x,t)
    lo,hi,S,C,dy=trig(t,F)
    if project:
        from project_lift import correction
        adj=list(correction(x,lo,hi))
    v=np.zeros(2);maxw=0
    for e,(a,b) in enumerate(zip(x[:-1],x[1:])):
        X=hull(a,b);E=bl.expb(-X);R=bl.expb(X)
        H=net.jet(e)
        p=hb(H[1,0])+(X*LD(2)-LD(1))*E*S
        q=hb(H[0,1])-(X*LD(2)+LD(1))*E*C
        d=D.bound(a,b,lo,hi)*E.hi()/F.lam*SL
        w1=q*E+B(np.zeros_like(d),d);w2=-p*E+B(np.zeros_like(d),d)
        maxw=max(maxw,norm(w1.a(),w2.a()).max())
        u=R-LD(1);f=LD(1)-u
        # chi is decreasing on the support. Clip to [1,2].
        def cut(r):
            s=B(LD(min(2.,max(1.,r))))-LD(1)
            return LD(1)-s*s*s*(LD(10)-s*(LD(15)-s*LD(6)))
        chi=hull(cut(R.hi()).lo(),cut(R.lo()).hi())
        xp=-LD(30)*u*u*f*f;xpp=-LD(60)*u*f*(LD(1)-u*LD(2))
        for k,(m,n) in enumerate(((S,C),(-C,S))):
            # m is the angular factor of psi_a/r and n=m'.
            l1=chi*n;l2=-(chi+R*xp)*m
            L=hull(23.439999999,23.490000001)
            u11=xp*n-L*l1*(C+w1*LD(2))
            u22=-xp*n-L*l2*(-S+w2*LD(2))
            u12=xp*m-L*(l1*(-S+w2)+w1*l2)
            u21=-(xp*LD(2)+R*xpp)*m-L*(l2*(C+w1)+w2*l1)
            diag=u11-u22
            if project:
                z,rt,tr=adj[k]
                diag=diag-z[e]
                u12=u12-rt[e]
                u21=u21-tr[e]
            val=.5*np.square(diag.a())+np.square(u12.a())+np.square(u21.a())
            v[k]=add_up(v[k],2*(b-a)*R.hi()*R.hi()*sum_up(dy*val))
    assert maxw<1.5
    return np.sqrt(v)*SL,maxw
def evaluate(name,control,extended=False,local=False,boxes=False):
    start=time.time()
    F=flowb.Flow();D=tube.Tube(extended)
    assert F.lam==23.465
    A,T,_=read(name)
    print('reference',F.hash,'tube',D.pin)
    B0,M,H2=bulk(F,D,A,T)
    if CUT==1800:
        # Two conclusions for P only. Reflection symmetry forces a2=0.
        print('columns P, P with a2=0')
        B0,M,H2=(v[[0,0]] for v in (B0,M,H2))
        A=A[:,[0,0]];A[1,1]=0
    np.set_printoptions(precision=15)
    print('bulk',B0,'mass',M,'square integral',H2,flush=True)
    l,w=lift(F,D,project=boxes)
    print('lift factors',l,'max w on lift',w,flush=True)
    m=M/np.sqrt(2*np.pi)
    # Harmonic sum through N, plus the L2 remainder.
    N=100
    # Parseval pays the small common weight once across *all* modes.
    floor=1/(4*(N+1))
    coeff=.5*bl.ld(gmpy2.log(gmpy2.mpfr(CUT))).hi()+.75+.5*sum_up(1/np.arange(1,N+1))-(2*N+1)*floor
    C=np.sqrt(coeff*m*m+H2*floor)
    c1,c2,p1,p2=(33.24,324.9,28.5,104) if CUT==1600 else (33.31,333.22,28.47,108.78)
    S=norm(c1*A[0],c2*A[1])
    P=norm(p1*A[0],p2*A[1])
    L=norm(l[0]*A[0],l[1]*A[1])+1800*A[2]
    print('circle',C,'constant',S,'projection',P,'lift',L)
    plain=(np.sqrt(S*S+C*C+2*P*C)+B0+L)*SL
    Q=norm(14.*A[0],100.2*A[1]) if boxes else S
    if boxes:print('collar projection',Q)
    cross=P*C
    if boxes:
        assert CUT==1800 and A[1,1]==0
        cross[1]=min(cross[1],(19*M[1]+2*C[1])*A[0,1])
        print('constant and circle product',cross)
    total=(np.sqrt(S*S+C*C+2*cross+L*L+2*L*(Q+.61*m))+B0)*SL
    print('triangle',plain,'localized',total,'elapsed %.2f'%(time.time()-start))
    target=np.array([.0125,.0658,.00015792])
    if CUT==1800:
        target=np.array([.00818,.00627])
        assert (total<np.array([.00794,.00571])).all()
    if local or boxes:
        assert CUT==1800 and extended
        target=np.array([.00337,.00169] if boxes else [.00551,.00360])
        if control:target[:]*=.5 if boxes else .99
        print('annular row factors, localized target',target)
        if control:assert (total>target).all()
        if not (total<target).all():raise SystemExit('REJECTED')
        print('PASS')
        return
    if CUT==1600:
        assert (total<np.array([.01144,.06252,.000029])).all()
        assert (plain<np.array([.01194,.06449,.000029])).all()
    if control:
        target[:2]/=2
        if CUT==1600:target[2]/=8
    print('target',target)
    if not ((total<=target).all() and (plain<=target).all()):raise SystemExit('REJECTED')
    print('PASS')
if __name__=='__main__':
    opts=sys.argv[2:]
    evaluate(sys.argv[1],'control' in opts,'extended' in opts,'local' in opts,'boxes' in opts)
