"""An enlarged spatial Chebyshev panel for a moving angular chart.
Coordinates of the witness are xi and theta. Physical angle is theta+gamma.
The angular approximation covers the full range of this sum.
"""
from flowcert import *
def ninth(x):
    y=x*x; y=y*y
    return y*y*x
from family_probe import chart
import sys
def derivative_cache(file):
    F=Flow()
    x,y,A=suprema(F)
    X=np.stack([A[i+9,j] for i,j in orders],2)
    Y=np.stack([A[i,j+9] for i,j in orders],2)
    np.savez(file,x=x,y=y,X=X,Y=Y)
    print('suprema',X.shape,flush=True)
def reflect(a):
    # Fold from [-2pi,2pi] into [0,pi], with derivative sign.
    h=a.m<0
    z=B(np.where(h,-a.m,a.m),a.r)
    k=z.m>np.pi
    v=2*PI-z
    z=B(np.where(k,v.m,z.m),np.where(k,v.r,z.r))
    assert z.lo().min()>0 and z.hi().max()<np.pi
    return z,np.where(h^k,-1.,1.)
def angles(yn,a,b):
    # The folded image has at most one turning point.
    assert -6.284<a<b<6.284 and b-a<2
    l,h=np.minimum(abs(np.array([a,b])),2*np.pi-abs(np.array([a,b])))
    u,v=min(l,h),max(l,h)
    if a<=1.e-12 and b>=-1.e-12:u=0.
    if (a<=np.pi+1.e-12 and b>=np.pi-1.e-12) or (a<=-np.pi+1.e-12 and b>=-np.pi-1.e-12):v=np.pi
    return (yn[:-1]<=v+1.e-11)&(yn[1:]>=u-1.e-11)
def srcgrid(xn,yn,sx,sy,X,Y,a,h,tol):
    # Dyadic endpoints except at log 2, log R1, log R2 and the reflection axes.
    # Reserve the oscillation over the gamma range even on very short cells.
    x,_=pick_grid(xn,sx.max(axis=(1,2)),X[X<=np.log(6400)],tol)
    xx=np.abs(x[1:]-x[:-1])+1.e-12
    im=[(xn[:-1]<=u+1.e-12)&(xn[1:]>=l-1.e-12) for l,u in zip(x[:-1],x[1:])]
    tx=np.stack([sx[i].max(0) for i in im])
    ty=np.stack([sy[i].max(0) for i in im])
    factor=1.00001/(2**17*362880)
    M=sy.max(axis=(0,2))
    y=[Y[0]]; arcs=[]; errors=[]
    def rec(l,u):
        # Tiny unequal padding avoids coincident knot samples on symmetry axes.
        v=l+a-h-2.e-10;w=u+a+h+1.e-10
        mask=angles(yn,v,w)
        cy=factor*ninth(w-v+1.e-11)
        if M[mask].max()*cy>tol and u-l>max(.0001,.55*h):
            m=(l+u)/2
            rec(l,m);rec(m,u);return
        assert abs(y[-1]-l)<1.e-13
        y.append(u);arcs.append((v,w))
        # Interpolate in theta last to keep the x error amplified only by 5.
        errors.append(5*factor*ninth(xx[:,None])*tx[:,mask].max(1)+cy*ty[:,mask].max(1))
    for l,u in zip(Y[:-1],Y[1:]):rec(l,u)
    return x,np.array(y),np.array(arcs),np.stack(errors,1)
def sampling(F,x,arcs):
    r=roots(9)
    theta=B(arcs[:,0,None])+(B(arcs[:,1,None])-B(arcs[:,0,None]))*r
    angle,sg=reflect(theta)
    for a,(i,j) in zip(sample(F,on_cells(knot_ball(x),9),angle),orders):
        yield a if j==1 else a*sg[None,:,None,:]
def jetmax(x,arcs):
    z=np.load('jet.npz')
    xx,y,T=z['x'],z['t']*np.pi/11,z['limit']
    assert x[0]==xx[0] and x[-1]<xx[-1]
    Q=np.stack([T[(xx[:-1]<=u+1.e-11)&(xx[1:]>=l-1.e-11)].max(0) for l,u in zip(x[:-1],x[1:])])
    return np.stack([Q[:,angles(y,l,u)].max(1) for l,u in arcs],1)
def make(file,X,Y,a,h,tol=.0001):
    z=np.load(file,allow_pickle=False)
    x,y,arcs,err=srcgrid(z['x'],z['y'],z['X'],z['Y'],X,Y,a,h,tol)
    print('grid',len(x)-1,len(y)-1,'half angle',h,'err',err.max((0,1)),flush=True)
    jets=jetmax(x,arcs)
    print('over jet',np.max(err/(jets+tol*6),axis=(0,1)),flush=True)
    A=dct(9);co=[];F=Flow()
    for l,t in enumerate(sampling(F,x,arcs)):
        v=A@t@A.T
        c=v.m.astype(float)
        err[:,:,l]+=((np.abs(v.m-c).astype(float)+v.r).sum(axis=(-1,-2))+1.e-20)*1.000001
        co.append(c)
    return dict(x=x,y=y,arcs=arcs,gamma=np.array([a,h]),co=np.stack(co,axis=2),err=1.000001*err,jet=jets,X=X,Y=Y)
if __name__=='__main__':
    start=time.time()
    if sys.argv[1]=='sup':derivative_cache(sys.argv[2])
    else:
        x,y=chart(int(sys.argv[3]))
        f=make(sys.argv[1],x,y,float(sys.argv[4])/137,float(sys.argv[5])/137)
        np.savez(sys.argv[2],**f)
    print('seconds',time.time()-start,'peak KiB',resource.getrusage(0).ru_maxrss)
