"""An exact candidate tolerance D[i,j] for 23.465 r |w0(lambda)-w_ref|.
All breakpoints and values are binary64, interpreted exactly. The floats
used to DESIGN this input prove nothing about membership of a flow.
Use this script directly only to design a new table, not on replay."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np, hashlib, os
PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../data/tube.npz')
PIN = 'd12a2b6a9b6e12e98816626cb47c39d324588e9f8021f5fa363f7167b40450b8'
EXTENDED = 'c3925c3491571b8de107027275a006fa903e2cd6c2b7ba86657ea849b41455bf'
class Tube:
    def __init__(s,extended=False):
        path = os.path.join(os.path.dirname(PATH),'extended.npz') if extended else PATH
        s.pin = EXTENDED if extended else PIN
        assert hashlib.sha256(open(path,'rb').read()).hexdigest() == s.pin
        z = np.load(path,allow_pickle=False)
        s.x,s.y,s.d = (z[k] for k in ('x','y','d'))
        assert np.all(np.diff(s.x)>0) and np.all(np.diff(s.y)>0) and s.d.shape == (len(s.x)-1,len(s.y)-1)
        assert np.isfinite(s.d).all() and s.d.min()>0
    def bound(s,x0,x1,y0,y1):
        assert x0>=s.x[0] and x1<=s.x[-1] and np.min(y0)>=s.y[0] and np.max(y1)<=s.y[-1]
        a=s.d[(s.x[:-1]<=x1)&(s.x[1:]>=x0)].max(0)
        return np.array([a[(s.y[:-1]<=b)&(s.y[1:]>=a0)].max() for a0,b in zip(y0,y1)])
if __name__ == '__main__':
    import cert,flowb
    x=np.arange(0,9.01,1/16)
    y=np.r_[0.,np.geomspace(.0002,np.pi,200)]
    def sub(t):return np.linspace(t[:-1],t[1:],5).T.ravel()
    X,Y=sub(x),sub(y)
    F=flowb.Flow(); G,f=cert.C.flow()
    a=F.derivs(X,Y); b=cert.C.derivs(G,f,X,Y)
    d=F.lam*.025/(25-F.lam)*np.hypot(a[1]-b[1],a[2]-b[2])
    r=np.exp(X)[:,None]
    # Allow for curvature of the branch, especially near a zero of its derivative.
    D=1.19*d + .0013 + .0025*np.sqrt(r)*np.exp(-2*r*Y**2)
    D=np.ceil(D.reshape(len(x)-1,5,len(y)-1,5).max((1,3))*65536)/65536
    x[0]=y[0]=-.001; y[-1]=3.15
    np.savez(PATH,x=x,y=y,d=D)
    print(hashlib.sha256(open(PATH,'rb').read()).hexdigest(),D.shape,D.min(),D.max())
