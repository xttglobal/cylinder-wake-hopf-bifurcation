"""Portable primal and adjoint stream trials. See Section 14.

Default: check the compact record. --build: reconstruct from the two solves.
--at LAMBDA X Y: evaluate the two complex velocities (wake coordinates).
"""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
from types import SimpleNamespace

import numpy as np
from closing import LC, H

LOCAL = np.array([0, 1, 6, 7, 2, 3, 4, 5])
ORDERS = ('00', '10', '01', '20', '11', '02')
MODE = 'runs/modeC.npz'
JET = 'runs/jetC_data.npz'
RECORD = 'certificates/mode.txt'


def mesh(bx, bt):
    assert bx[0] == bt[0] == 0 and bt[-1] == np.pi and bx[-1] <= 12
    assert (len(bx), len(bt)) == (537, 50)
    for b in bx, bt:
        assert b.dtype == np.float64 and .001 <= np.diff(b).min() <= np.diff(b).max() <= 1
    return tuple(6 * (len(b)-1) + 2 for b in (bx, bt))


def traces(a):
    # Last two dimensions are the global tensor indices.
    assert not a[..., 1, :].any() and not a[..., -2:, :].any()
    assert not a[..., :, [1, -1]].any()
    assert np.all(a[..., 0, ::6] == a[..., 0, :1])
    assert not a[..., 0, np.arange(a.shape[-1]) % 6 != 0].any()


def moments():
    import cert2
    def norm2(p):
        return sum(Q(a*b, i+j+1) for i, a in enumerate(p) for j, b in enumerate(p))
    p = cert2.shapes(7)[0]
    result = []
    for d in range(3):
        result.append([float(norm2(row)) for row in p])
        p = [[i*a for i, a in enumerate(row) if i] for row in p]
    return np.array(result)


def weights(bx, bt):
    m = moments()
    def axis(b, radial=False):
        h = np.diff(b)
        ids = 6*np.arange(len(h))[:, None] + LOCAL
        factor = 1.
        if radial:
            a = 1 + b[:-1, None]/32
            for _ in range(6):
                a = a*a
            factor = 1/a
        out = np.zeros((3, 6*len(h)+2))
        scale = np.where(np.isin(LOCAL, [1, 7]), h[:, None], 1.)
        v = factor * h[:, None] * scale * scale
        for d in range(3):
            np.add.at(out[d], ids, m[d]*v)
            v = v / h[:, None] / h[:, None]
        return out
    x, dx, _ = axis(bx)
    r, _, ddr = axis(bx, True)
    t, dt, ddt = axis(bt)
    w = 64*(2*(np.outer(ddr, t) + np.outer(r, ddt)) +
            .035*(np.outer(dx, t) + np.outer(x, dt)))
    assert w.min() > 1.e-20 and w.max() < 1.e20
    return w


def error(w, a, b):
    # Nonnegative accumulation, including one absolute floor per component.
    assert np.abs(a).max() < 1.e10 and np.abs(b).max() < 1.e10
    x = abs(a.real - b.real) + 1.e-80
    y = abs(a.imag - b.imag) + 1.e-80
    upper = float((w*(x*x+y*y)).sum())*1.000001
    nano = math.ceil(math.sqrt(upper)*10**9)+1
    assert Q(nano, 10**9)**2 > Q(upper)
    return nano


def rebuild(jet, mode, paths):
    import fem
    with np.load(paths[0]+'_00.npz') as z:
        bx, bt = z['bx'], z['bt']
    size = mesh(bx, bt)
    f = SimpleNamespace(nx=len(bx)-1, nt=len(bt)-1, par='e', p=7)
    fem.Fem.number(f)
    ix, it = (6*np.arange(n)[:, None]+LOCAL for n in (f.nx, f.nt))
    loc = (ix[:, None, :, None], it[None, :, None, :])
    grid = np.full(size, -2)
    g = f.gm[:, :64].reshape(f.nx, f.nt, 8, 8)
    grid[loc] = g
    assert grid.min() == -1 and np.array_equal(grid[loc], g)
    w = weights(bx, bt)
    powers = np.frexp(2.**-22 / np.sqrt(w))[1] - 1
    powers[0, ::6] = powers[0, ::6].min()
    assert powers.min() >= -100 and powers.max() <= 0
    powers = powers.astype(np.int8)
    step = np.ldexp(np.ones(size), powers)
    data = np.empty((2, 3, 2, *size), np.int64)
    bounds, control = [], []
    a = np.empty((f.N+1, 6), complex)
    for adj, path in enumerate(paths):
        for i, order in enumerate(ORDERS):
            with np.load(path+'_'+order+'.npz') as z:
                assert z['adj'] == bool(adj) and z['p'] == 7 and z['kap'] == jet['kap']
                assert np.array_equal(z['bx'], bx) and np.array_equal(z['bt'], bt)
                a[:, i] = z['x']
        assert not a[-1].any()
        assert hashlib.sha256(memoryview(a).cast('B')).hexdigest() == jet['trials'][adj]
        row = []
        for i, k in enumerate([0, 1, 3]):
            src = a[grid, k]
            traces(src)
            dest = data[adj, i]
            for out, part in zip(dest, (src.real, src.imag)):
                vals = np.rint(part / step)
                assert np.abs(vals).max() < 2**51
                out[:] = vals
            dst = (dest[0] + 1j*dest[1])*step
            row.append(error(w, src, dst))
            if i == 0:
                control.append(error(w, src, np.zeros_like(src)))
        bounds.append(row)
    traces(data)
    np.savez_compressed(mode, bx=bx, bt=bt, powers=powers, data=data,
                        trials=jet['trials'], flow_sha256=jet['flow_sha256'])
    return dict(archive=hashlib.sha256(Path(mode).read_bytes()).hexdigest(),
                nano=bounds, zero=control)


def compare(rec, jet):
    """The scalar implication using only the original .060 complement bound."""
    s = Q('.626')
    assert max(Q(LC)-Q('23.44'), Q('23.49')-Q(LC)) < s*Q(H)
    j = Q('.106')
    assert max(Q(LC)-Q('23.4608'), Q('23.4671')-Q(LC)) < j*Q(H)
    assert 0 < Q(float(jet['kap'])) < Q('.035')
    assert len(rec['nano']) == len(rec['zero']) == 2
    for side in (0, 1):
        e = rec['nano'][side]
        assert len(e) == 3 and all(type(a) is int and a > 0 for a in e)
        def close(u):
            return sum(a*s**k for k, a in enumerate(u)) < 50000
        assert e[0] < 30000 and close(e) and not close([rec['zero'][side], *e[1:]])
        def v(k):
            return (Q(float(jet['vv'][side, k]))+Q(float(jet['dv'][side, k])))*Q('1.0000001')
        dt = Q('.0036' if side == 0 else '.00131')
        assert sum(v(k) for k in (2, 4, 5)) < dt
        assert Q(float(jet['vv'][side, 0]))-Q(float(jet['dv'][side, 0])) > Q('.99999')
        assert Q('.9999') - v(1) - v(3) > Q('.98')
        for t, residual, moving, fixed in [
                ('.236', ('.000236', '.000457'), ('.0049', '.0081'), ('.0059', '.0085')),
                ('.068', ('.000121', '.000189'), ('.0024', '.0034'), ('.0034', '.0038'))]:
            for b, target in [(Q('.00005'), moving), (Q(e[0], 10**9)+v(1)*j+v(3)*j*j, fixed)]:
                eta = b+dt*Q(t)+Q(residual[side])/Q('.060')
                assert eta < Q('.98')-b
                assert eta/(1-eta/(Q('.98')-b)) < Q(target[side])


def read(mode=MODE, jet=JET, record=RECORD):
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    rec = json.loads(Path(record).read_text())
    assert hashlib.sha256(Path(mode).read_bytes()).hexdigest() == rec['archive']
    assert hashlib.sha256(Path(jet).read_bytes()).hexdigest() == rec['jet']
    with np.load(mode) as f, np.load(jet) as z:
        for k in ('flow_sha256', 'trials'):
            assert np.array_equal(f[k], z[k]) and np.array_equal(f[k], rec[k])
        compare(rec, z)
        bx, bt, data, powers = (f[k] for k in ('bx', 'bt', 'data', 'powers'))
        size = mesh(bx, bt)
        assert powers.shape == size and data.shape == (2, 3, 2, *size)
        assert data.dtype == np.int64 and powers.dtype == np.int8
        assert np.all((-2**51 < data) & (data < 2**51))
        assert powers.min() >= -100 and powers.max() <= 0
        assert np.all(powers[0, ::6] == powers[0, 0])
        traces(data)
        return bx, bt, data, powers


def basis(b, u):
    """Local indices, values and first derivatives. Numerical evaluation only."""
    i = min(len(b)-2, np.searchsorted(b, u, side='right')-1)
    h = b[i+1]-b[i]
    t = (u-b[i])/h
    a, z = 1-t, 2*t-1
    ph = np.array([a*a*(1+2*t), h*t*a*a, t*t*(1+2*a), -h*t*t*a])
    dp = np.array([-6*t*a/h, a*(1-3*t), 6*t*a/h, t*(3*t-2)])
    leg = np.array([1, z, (3*z*z-1)/2, z*(5*z*z-3)/2])
    dl = np.array([0, 2, 6*z, 15*z*z-3])
    q = 16*t*t*a*a
    dq = 32*t*a*(a-t)
    return 6*i+LOCAL, np.r_[ph, q*leg], np.r_[dp, (dq*leg+q*dl)/h]


def velocity(trial, lam, x, y):
    """Rows are primal and adjoint, columns are Cartesian components."""
    bx, bt, data, powers = trial
    r = math.hypot(x, y)
    if not (23.44 <= lam <= 23.49 and 1 <= r < math.inf):
        raise ValueError('Use lambda in I and a finite point on or outside the disc.')
    if r == 1 or math.log(r) >= bx[-1]:
        return np.zeros((2, 2), complex)
    ix, a, da = basis(bx, math.log(r))
    it, b, db = basis(bt, math.atan2(abs(y), x))
    box = np.ix_(ix, it)
    coef = np.ldexp(data[(..., *box)], powers[box])
    coef = coef[:, :, 0]+1j*coef[:, :, 1]
    s = (lam-LC)/H
    psi = coef[:, 0] + s*(coef[:, 1]+s*coef[:, 2])
    dx = da @ psi @ b
    dt = (1 if y >= 0 else -1)*(a @ psi @ db)
    return np.stack((x*dt+y*dx, y*dt-x*dx), axis=1)/(r*r*math.sqrt(2))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--mode', default=MODE)
    p.add_argument('--jet', default=JET)
    p.add_argument('--record', default=RECORD)
    p.add_argument('--build', nargs=2, metavar=('PRIMAL', 'DUAL'))
    p.add_argument('--at', nargs=3, type=float, metavar=('LAMBDA', 'X', 'Y'))
    args = p.parse_args()
    if args.build:
        if not __debug__:
            raise RuntimeError('assertions must be enabled')
        with np.load(args.jet) as jet:
            rec = rebuild(jet, args.mode, args.build)
            compare(rec, jet)
            rec['jet'] = hashlib.sha256(Path(args.jet).read_bytes()).hexdigest()
            rec.update(flow_sha256=str(jet['flow_sha256']), trials=jet['trials'].tolist())
            Path(args.record).write_text(json.dumps(rec, sort_keys=True)+'\n')
    result = read(args.mode, args.jet, args.record)
    if args.at:
        print(velocity(result, *args.at))
    else:
        print('Mode records and scalar comparisons PASS', json.loads(Path(args.record).read_text())['archive'])
