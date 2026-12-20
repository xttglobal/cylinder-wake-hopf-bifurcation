"""Nested dissection of the moment mesh. The ordering uses supports only.
The returned permutation is checked independently at the inertia call."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np

def separators(nx, ny):
    # index of the last cut in each coordinate separating two adjacent cells
    # within the same rectangle. Rank the cuts by depth and alternate the
    # coordinates at equal sizes. A simultaneous cut may be used in many boxes.
    def ranks(n, flag):
        stack = [(0,n)]
        r = np.zeros(n+1, int)
        while stack:
            a,b = stack.pop()
            if b-a < 2: continue
            m = (a+b)//2
            r[m] = 2*(b-a) + flag
            stack.extend([(a,m),(m,b)])
        return r
    return ranks(nx,1), ranks(ny,0)

def meshorder(s, W=False):
    """Last separator touched by any part of the support. All global
    columns (vortex) come last. W=True restricts to the test-field block."""
    rx,ry = separators(s.nx,s.ny)
    labels = np.full(s.ne+s.nw+s.nt,-1,int)
    def put(I, val):
        keep = I>=0
        np.maximum.at(labels,I[keep],np.broadcast_to(val,I.shape)[keep])
    put(s.ex, rx[:,None,None,None])
    put(s.ey, ry[None,:,None,None])
    put(s.vx, np.maximum(rx[:,None],ry[None,:]))
    def support(b,t,r):
        # A degree k spline indexed i meets the cells from knot i up to
        # knot i+k+1. Take the greatest rank strictly inside this support.
        k=s.o['k']; start=np.searchsorted(b,t)
        a,z=start[:-k-1],start[k+1:]
        return np.array([r[i+1:j].max(initial=0) for i,j in zip(a,z)])
    wx,wy=support(s.bx,s.tx,rx),support(s.by,s.ty,ry)
    put(np.where(s.iw<0,-1,s.ne+s.iw),np.maximum(wx[:,None],wy[None,:]))
    labels[s.ne+s.nw:]=max(rx.max(),ry.max())+1
    assert np.all(labels>=0)
    return np.argsort(labels[s.ne if W else 0:],kind='stable').astype(np.int64)
