"""Compare a refined mode at the fixed centre with the portable trial in V."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
from fractions import Fraction as Q
import hashlib
from types import SimpleNamespace

import numpy as np
from gmpy2 import mpq

import cert2
import fem
import portable
from closing import H, LC

S = float((Q('23.46396844')-Q(LC))/Q(H))
Z, W, RQ = cert2.quad(8)
assert RQ < 1e-8
NODES = tuple(mpq(float(z)) for z in Z)
SHAPES = cert2.shapes(7)[0]


def number(bx, bt):
    assert bx[0] == bt[0] == 0. and bt[-1] == np.pi and bx[-1] <= 20
    for b in bx, bt:
        assert b.dtype == np.float64 and 1e-5 < np.diff(b).min() <= np.diff(b).max() < 1
    f = SimpleNamespace(nx=len(bx)-1, nt=len(bt)-1, par='e', p=7)
    assert f.nx <= 1000 and f.nt <= 100
    fem.Fem.number(f)
    return f


def trial(path, adj):
    with np.load(path+'_00.npz') as u:
        bx, bt = u['bx'], u['bt']
    f = number(bx, bt)
    x = np.empty((f.N+1, 6), complex)
    with np.load(portable.JET) as data:
        kap = data['kap']
    for i, name in enumerate(portable.ORDERS):
        with np.load(path+'_'+name+'.npz') as u:
            assert int(u['p']) == 7 and bool(u['adj']) == adj and u['kap'] == kap
            assert np.array_equal(bx, u['bx']) and np.array_equal(bt, u['bt'])
            assert u['x'].dtype == np.complex128 and u['x'].shape == (f.N+1,)
            x[:, i] = u['x']
    assert abs(x).max() < 1e10 and not x[-1].any()
    sha = hashlib.sha256(memoryview(x).cast('B')).hexdigest()
    print('trial', path, sha, flush=True)
    return bx, bt, f, x, sha


def moments(b, breaks, nodes=NODES, shapes=SHAPES):
    """Exact shape evaluation in dyadic coordinates on every intersection."""
    out = np.zeros((len(breaks)-1, 3, len(nodes), len(shapes)))
    ids = np.searchsorted(b, breaks[:-1], side='right')-1
    B, U = [[mpq(float(x)) for x in a] for a in (b, breaks)]
    for m, i in enumerate(ids):
        if i == len(b)-1:
            assert U[m] >= B[-1]
            ids[m] = 0
            continue
        assert B[i] <= U[m] < U[m+1] <= B[i+1]
        h = B[i+1]-B[i]
        z = [(U[m]-B[i]+(U[m+1]-U[m])*x)/h for x in nodes]
        for j, a in enumerate(shapes):
            c = a
            scale = h if j in (1,3) else mpq(1)
            for d in range(3):
                for k, y in enumerate(z):
                    v = 0
                    for value in reversed(c):
                        v = v*y+value
                    out[m,d,k,j] = float(v*scale)
                c = [k*w for k,w in enumerate(c) if k]
                scale /= h
    return ids, out


def centre(c):
    y = c[..., 0] + S*(c[..., 1] + S*c[..., 2])
    a = abs(c[..., 0]) + abs(S)*(abs(c[..., 1]) + abs(S)*abs(c[..., 2]))
    return y, a


def fixed(adj):
    bx, bt, data, powers = portable.read()
    c = (data[int(adj), :, 0] + 1j*data[int(adj), :, 1])*np.ldexp(1., powers)
    ix, it = [6*np.arange(len(b)-1)[:, None]+portable.LOCAL for b in (bx, bt)]
    return bx, bt, centre(c[:, ix[:, None, :, None], it[None, :, None, :]].transpose(1,2,3,4,0))


class Basis:
    def __init__(self, bx, bt, x, t, c):
        self.i, self.r = moments(bx, x)
        self.j, self.t = moments(bt, t)
        self.c = c

    def fields(self, a, b):
        r = self.r[a:b,None]
        t = self.t.swapaxes(-1,-2)
        y, m = (v[self.i[a:b,None], self.j] for v in self.c)
        def deriv(i, j):
            u, v = r[:,:,i], t[:,j]
            return u@y@v, abs(u)@m@abs(v)
        x, xt = deriv(1,0)
        z, zt = deriv(0,1)
        p, pt = deriv(2,0)
        q, qt = deriv(0,2)
        return ((x,xt), (z,zt), (p+q,pt+qt))


def compare(path, adj):
    bx, bt, f, u, sha = trial(path, adj)
    c = centre(u[:,[0,1,3]][f.gm[:,:64].reshape(f.nx, f.nt, 8, 8)])
    del u
    ax, at, d = fixed(adj)
    x, t = np.union1d(ax,bx), np.union1d(at,bt)
    old, new = Basis(ax,at,x,t,d), Basis(bx,bt,x,t,c)
    print('intersection', len(x)-1, len(t)-1, flush=True)
    # E^(-2x) is bounded by (1+x/65536)^(-131072) on the entire cell.
    r = 1+x[:-1]/65536
    for _ in range(17):
        r *= r
    wt = np.diff(t)[:,None,None]*np.outer(W,W)
    hx = np.diff(x)
    def blocks(limit):
        for a in range(0,limit,16):
            b = min(a+16,limit)
            w = hx[a:b,None,None,None]*wt
            for i, ((y,e),(z,g)) in enumerate(zip(old.fields(a,b),new.fields(a,b))):
                yield y,e,z,g,w/r[a:b,None,None,None] if i==2 else w*.035
    # The least-squares scale is only a choice of a dyadic complex number.
    inner, square = 0j, 0.
    for y,_,z,_,w in blocks(np.searchsorted(x, np.log(2000))):
        inner += np.vdot(z,w*y)
        square += np.vdot(z,w*z).real
    scale = inner/square
    assert .98 < abs(scale) < 1.02
    sums = np.zeros(3)
    for y,e,z,g,w in blocks(len(x)-1):
        for k,v in enumerate((abs(y-scale*z), e+abs(scale)*g, abs(y-1j*scale*z))):
            sums[k] += np.sum(w*v*v)
    diff, mag, control = np.sqrt(sums)
    result = 1.000001*(diff + 3e-13*mag + 1e-120)
    assert result < .001 < control
    print('scale', repr(complex(scale)), 'distance', diff, 'magnitude', mag,
          'upper', result, 'rotated control', control)
    return sha, complex(scale), result


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('path')
    p.add_argument('--primal', action='store_true')
    args = p.parse_args()
    compare(args.path, not args.primal)
