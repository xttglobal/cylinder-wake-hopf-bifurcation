"""Seven coarse consequences of the source enclosure used in Section 13."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np,sys
def run(path):
    with open(path,'rb') as f:
        n,m=map(int,np.fromfile(f,float,2))
        assert (n,m)==(215,679)
        r=np.fromfile(f,float,n+1);t=np.fromfile(f,float,m+1)
        v=np.fromfile(f,float).reshape(n,m,4)
    assert r[0]==1 and r[-1]==1600 and t[0]==0 and abs(t[-1]-np.pi)<1.e-14
    R=r[1:,None]*(1+1.e-12);L=r[:-1,None]*(1-1.e-12)
    # The squared velocity, gradient, and squared radius-weighted
    # gradient all contribute dr/r. The trapezoid rule is an
    # upper bound for a convex integrand, including the two sides.
    area=(R-L)*(1/L+1/R)*(np.diff(t)+2.e-12)
    w,g=v[:,:,0]/L,v[:,:,1]/L**2
    assert min(area.min(),w.min(),g.min())>0
    i=R[:,0]>=1500
    out=1.00001*np.r_[np.sqrt(np.sum(area*v[:,:,0]**2)),np.sum(area*v[:,:,1]),
              np.sqrt(np.sum(area*v[:,:,1]**2)),w[i].max(),g[i].max()]
    trace=1.00001*np.sqrt(np.sum(2*v[-1,:,0]**2*(np.diff(t)+2.e-12)))
    mass=1.00001*np.sum(2*(R-L)*v[:,:,0]*(np.diff(t)+2.e-12))
    print('source',*out)
    print('L1, trace',mass,trace)
    assert 0<mass<7500 and 0<trace<10
    assert np.all(out<[15,390,810,.051,.0028])
    assert not np.all(out<[14,390,810,.051,.0028])
    print('control 14 rejected')
    print('END OK')
if __name__=='__main__':run(sys.argv[1])
