"""One-sided stress bound at the crossing, including the join to uniform flow."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
from fractions import Fraction as Q
import hashlib
import math
import resource
import time

from gmpy2 import mpq
import numpy as np

import fem
import jetcheck
import meshcert
import offmesh
import portable
import refine
import shared
import twomesh
from closing import LC
from localize import lc, H0, rootkap, orders, stresses, modulus
from pairing import S, t, G, lam, s0

iv = offmesh.iv
BASE = '262dc8e1493f38cca4c8ffa02f351a08e0d9d06aa3f090b8f89d21190bd894f4'


def uniform(bx, bt):
    """M,E,M sin,M cos,0,sin,cos and five zero lambda derivatives."""
    assert max(np.diff(bx).max(), np.diff(bt).max()) < .19
    A = np.zeros((12,len(bx)-1,len(bt)-1,11,11))
    R = np.zeros(A.shape[:3])
    L = meshcert.restrict(mpq(0),mpq(1),11,True)

    def series(b, angular):
        coeff = []
        for a, z in zip(b[:-1], b[1:]):
            mid = (iv.mpf(float(a))+iv.mpf(float(z)))/2
            h = float(z-a)/2
            if angular:
                mid *= iv.pi/iv.mpf(float(np.pi))
                p, q = iv.sin(mid), iv.cos(mid)
                x, y = float(p.mid), float(q.mid)
                assert abs(p-x) < 1e-14 and abs(q-y) < 1e-14
                cycle = [(x,y),(y,-x),(-x,-y),(-y,x)]
            else:
                p, q = iv.exp(-mid), iv.exp(mid)
                x, y = float(p.mid), float(q.mid)
                assert abs(p-x) < x*1e-14 and abs(q-y) < y*1e-14
                cycle = [(x,y),(-x,y)]
            c = np.array([np.array(cycle[k%len(cycle)])*h**k/math.factorial(k)
                          for k in range(11)])
            coeff.append(L@c)
        return np.array(coeff).transpose(2,0,1)

    M, E = series(bx, False)
    sn, cs = series(bt, True)
    A[0,:,:,:,0], A[1,:,:,:,0] = M[:,None], E[:,None]
    A[5,:,:,0,:], A[6,:,:,0,:] = sn, cs
    A[2], A[3] = [M[:,None,:,None]*a[None,:,None,:] for a in (sn,cs)]
    R[0], R[1] = M[:,0,None]*1e-12, E[:,0,None]*1e-12
    R[2:4] = 3*R[0]
    R[5:7] = 1e-12
    return A, R


def evaluate(base, path, adj, sample=False):
    start = time.monotonic()
    with open(base, 'rb') as f:
        assert hashlib.sha256(f.read()).hexdigest() == BASE
    C = shared.check(base)
    if not sample:
        sha0, scale, distance = twomesh.compare(path, adj)
    bx, bt, f, x, sha = twomesh.trial(path, adj)
    if not sample:
        assert sha0 == sha
    edge, = np.flatnonzero(bx == C.bx[165])
    assert 154000 < iv.exp(iv.mpf(float(bx[edge]))) < 155000
    assert bx[edge+1]-bx[edge] > .150001
    f.bx, f.bt, f.hx, f.ht = bx, bt, np.diff(bx), np.diff(bt)
    with np.load(portable.JET) as j:
        f.kap = float(j['kap'])
    f.lam = LC
    assert f.kap == fem.rates(8.5561, LC, .35, .5)[1] and Q(f.kap)>rootkap**2
    els = [0, 1, 50, edge-1] if sample else None
    a, b = meshcert.surrogates(C, bx[:edge+1], bt, mode=True, els=els)
    c, d = uniform(bx[edge:], bt)
    A = np.concatenate((a,c), axis=1)
    D = np.concatenate((b,d), axis=1)
    del a, b, c, d
    E = jetcheck.Eval(f,A,D)
    rr, dr = np.zeros((2,len(stresses)))
    vv, dv = np.zeros((2,len(orders)))
    w = np.array([float(S**i*t**j) for i,j in orders])
    inner = outer = omitted = first = 0.
    for i in (els+[edge, f.nx-1] if sample else range(f.nx)):
        R, er, V, ev, sp, l2 = E.strip(i).cols(x,adj)
        rr += np.sum(abs(R)**2, axis=1)
        dr += er**2
        vv += np.sum(abs(V)**2, axis=1)
        dv += ev**2
        m = w@l2
        if E.rmin < 1600*jetcheck.up:
            inner += f.hx[i]*E.xmax*.5*(w@sp).max()**2
        if np.exp(E.xmax)*jetcheck.up > 1600:
            outer += m@m
        if i >= edge:
            omitted += m@m
        if i == edge:
            u = V.reshape(6,3,-1)[:,1:].reshape(6,-1)
            first = w@(np.linalg.norm(u, axis=1)+ev)/E.k
        if i%100 == 0 or sample:
            print('strip', i, 'time', round(time.monotonic()-start,2), flush=True)
    print('time', time.monotonic()-start, 'peak KiB',resource.getrusage(0).ru_maxrss)
    if sample:
        print('sample only', np.sqrt(rr[0]), np.sqrt(omitted), first)
        return
    grid = hashlib.sha256(bx.tobytes()+bt.tobytes()).hexdigest()
    return dict(sha=sha, grid=grid, adj=adj, scale=scale, distance=distance,
                rr=np.sqrt(rr), dr=np.sqrt(dr), vv=np.sqrt(vv), dv=np.sqrt(dv),
                weights=[inner**.5, outer**.5, omitted**.5, first])


def bound(data):
    adj = bool(data['adj'])
    wh = sum(offmesh.bounds(154000)[-1][:2])
    assert iv.mpf('.0049') < wh < iv.mpf('.005')
    assert Q('2.32')**2*rootkap > 1 and Q('.123')**2*154000*Q('.15') > (8*Q('2.32'))**2
    def up(x):
        assert x >= 0
        return Q(float(x))*Q('1.0000001')+Q('1e-120')
    inn, out, om, first = map(up, data['weights'])
    def norms(k):
        return [up(x)+up(y) for x,y in zip(data[k+k], data['d'+k])]
    r, v = norms('r'), norms('v')
    assert len(r) == len(stresses) and len(v) == len(orders)
    def price(a, ords):
        return sum(x*S**i*t**j for x,(i,j) in zip(a,ords))
    stress = price(r, stresses)
    V = price(v, orders)
    h = S*H0
    nonlin = Q('.000025')*(h/Q('.04'))**2
    tail = (h/lc)**3/(1-h/lc)
    factor = 1/rootkap if adj else Q(1)
    flow = (lc*G*inn + lc*Q('2e-6')*out)*factor + nonlin*V/rootkap + tail*V
    join = lc*Q('.005')*(om*factor+Q('.123')*first)
    residue = stress+flow+join
    ds = max(lam-Q('23.463916'), Q('23.464021')-lam)/H0
    assert abs(s0)+ds < S
    moving = ds*(v[1]+2*S*v[3])+t*(v[2]+S*v[4]+t*v[5])
    scale = modulus(complex(data['scale']))
    distance = Q(float(data['distance']))
    assert Q('.98') < scale < Q('1.02') and 0 < distance < Q('.001')
    result = distance+scale*(moving+residue/refine.gap)
    for name,val in [('stress',stress),('flow',flow),('join',join),('residue',residue),
                     ('moving',moving),('distance',distance),('radius',result)]:
        print(name, float(val))
    return result, distance+scale*moving


def replay(path, adj, limit):
    with np.load(path) as f:
        d = dict(f)
    assert bool(d['adj']) == adj
    r, trial = bound(d)
    assert r < Q(limit)
    # A trial with twice the measured constant stress must miss this target.
    d['rr'][0] *= 2
    print('doubled stress control')
    assert bound(d)[0] > Q(limit)
    return trial


def phase(u,z):
    # Original portable errors without the complementary corrections
    # and positive t-degree bound are checked in pairing.py.
    a = (u+Q('.00005562'))/Q('.979986')
    b = (z+Q('.00004018'))/Q('.979986')
    def compare(c):
        return (1+c*a)*(1+c*b)*Q('1.00584')-1
    print('normalization factors',float(a),float(b),'D relative',float(compare(1)),
          'double change control',float(compare(2)))
    assert compare(1) < Q('.00602') < compare(2)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('base', nargs='?')
    p.add_argument('path', nargs='?')
    p.add_argument('--primal', action='store_true')
    p.add_argument('--sample', action='store_true')
    args = p.parse_args()
    if args.base is None:
        z = replay('runs/sharpZ_data.npz',True,'.000143')
        u = replay('runs/sharpU_data.npz',False,'.000166')
        phase(u,z)
        raise SystemExit
    assert args.path is not None
    data = evaluate(args.base,args.path,not args.primal,args.sample)
    if data is not None:
        np.savez(args.path+'_data.npz', **data)
        bound(data)
