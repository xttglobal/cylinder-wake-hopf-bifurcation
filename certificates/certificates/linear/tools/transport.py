"""Relative first parameter derivative of the outer base flow. See Section 5."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
import resource
import sys
import time
import numpy as np
import branch
import patches
import realwake as rw
from ball import B, LD, PI, expb

ALPHA = np.array([1, .5085, 5.2205, 6.4201, 5.8808])
K = 1.1*33.1*33.1*np.array([.002836, .000545, .004296, .027554, .004296])
SL = 1+1e-8
SHA = '262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'


def spline(G, dc, dw, du, sample=False, control=False):
    x, knots = patches.grid([G], G.bx[-1])
    assert np.array_equal(x,G.bx)
    assert knots[0] == 0 and knots[-1] == G.nth and x[-1] == G.bx[-1]
    r = expb(B(x))
    ix = np.where(r.hi()[1:] >= 1600)[0][0]
    assert r.hi()[ix] < 1600
    x = x[ix:]
    t = (B(knots[1:])*PI/LD(G.nth)).hi()
    sn = np.minimum(np.minimum(1, t),((LD(G.nth)-B(knots[:-1]))*PI/LD(G.nth)).hi())
    gap = np.minimum(2, .5*t*t)
    nets = [patches.Nets(G, x, knots, k) for k in range(1, len(G.u))]
    print('spline grid', ix, len(x)-1, len(t), 'orders', len(nets), flush=True)
    smooth = np.zeros(5)
    inner = np.zeros(5)
    outer = np.zeros(5)
    signed=0.
    T=(B(knots[:-1])[:,None]+(B(knots[1:])-B(knots[:-1]))[:,None]
       *B(np.arange(13))[None,:]/LD(12))/LD(G.nth)
    for i in range(len(x)-1):
        if sample and i not in (0, 14, 15, 35, len(x)-2):
            continue
        q = np.zeros((5,len(t)))
        j = x[i]>=G.bx[167]
        if j: remainder=dt=0.
        for k, net in enumerate(nets, 1):
            jet = net.jet(i, order=2)
            w = k*patches.power(.02500000000001,k-1)
            if control and k == 1:
                w *= 1024
            if j:
                if k==1:
                    first=(dc*(1-T))[None,:,:]-jet[0,0]
                    dt=(-dc/PI-jet[0,1]).a().max((0,2))
                else:
                    remainder=remainder+w*jet[0,0].a().max((0,2))
                    dt=dt+w*jet[0,1].a().max((0,2))
            for z, index in zip(q, [(1,0),(0,1),(1,1),(2,0),(0,2)]):
                z += w * jet[index].a().max((0,2))
        px, pt, pxt, pxx, ptt = q
        a, b, d = pxt+pt, pxx+px, ptt+px
        u, v = pt+sn*px, sn*pt+px
        e = a+sn*(b+d)
        f = 2*sn*a+b+sn*sn*d
        g = 2*sn*a+sn*sn*b+d
        lo, hi = r.lo()[ix+i], r.hi()[ix+i+1]
        S = 1+23.49*hi*gap
        V = np.sqrt((1+1/lo)*S/lo)
        D = (1+1/lo)
        upper = np.array([u*V,v*D,patches.norm(e,f)*V*D,g*V*V,e*V*D]).max(1)*SL
        if lo <= 6400:
            inner = np.maximum(inner,upper/(K/np.sqrt(hi)))
        if hi >= 6400:
            outer = np.maximum(outer,upper/(.02*ALPHA+K/np.sqrt(hi)))
        if j:
            p=first.a().max((0,2))+remainder+dw
            signed=max(signed,np.max(np.maximum(0,(-first).hi().max((0,2)))+remainder+dw))
            X=rw.CP*p
            A=rw.CP*(dt+du)
            Bx=2*rw.CP*(px+du)+(rw.CPP+rw.CP)*p
            E=A+sn*(Bx+X)
            F=2*sn*A+Bx+sn*sn*X
            G2=2*sn*A+sn*sn*Bx+X
            jf=np.array([sn*X*V,X*D,patches.norm(E,F)*V*D,G2*V*V,E*V*D])
            smooth=np.maximum(smooth,jf.max(1)*SL/(.02*ALPHA))
    print('spline annulus',inner,'exterior',outer,flush=True)
    return inner,outer,smooth,signed


def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    start = time.monotonic()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('file')
    p.add_argument('--sample',action='store_true')
    p.add_argument('--control',action='store_true')
    a = p.parse_args()
    G = branch.structure(a.file,SHA)
    A,W,lam,c,dc,aa,sf,ds=rw.read(a.file,G)
    harm,dw,du=rw.harmonic(A)
    pkt,jp,jr=rw.packet(A,W,lam,c,dc,aa,sf,ds)
    inner,outer,js,neg=spline(G,dc,dw,du,a.sample,a.control)
    wake=(harm+pkt+1e-12)*SL/(.02*ALPHA)
    join=js+(jp+1e-12)*SL/(.02*ALPHA)
    # W_0' <= 0. Use the one-sided stream differences for row 1.
    join[1]=max(js[1]+(jr+1e-12)*SL/(.02*ALPHA[1]),
                (neg*rw.CP*(1+rw.T*rw.T)+jp[1]+1e-12)*SL/(.02*ALPHA[1]))
    print('exterior sum',wake,'smooth join',js,'packet join',(jp+1e-12)*SL/(.02*ALPHA),'negative',neg)
    far=np.maximum(outer,wake)+join
    print('combined join',join,'all far',far)
    print('elapsed %.2f s, peak %d MiB'%(time.monotonic()-start,
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024))
    if not (np.all(inner < 5) and np.all(outer < 10.9) and np.all(far < 8.2)):
        raise SystemExit('REJECTED')
    if not a.sample: assert np.max(far)<8.2 and np.max(inner)<3.555094
    assert not a.control
    print('SAMPLE' if a.sample else 'PASS')


if __name__=='__main__':
    main()
