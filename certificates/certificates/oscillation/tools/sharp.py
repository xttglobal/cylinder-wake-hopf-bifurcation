"""NUMERICAL. First harmonic on an asymmetric grid with a long potential tail."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import argparse

import numpy as np

import flow
import modes
import modejet


class Extended(flow.Base):
    """Use the C spline to the old edge, then uniform flow in the trial solve."""
    def __init__(self, base):
        super().__init__(base, R=160000)
        assert 154000 < np.exp(self.L) < 155000

    def __call__(self, x, t, der=False):
        assert np.all(np.diff(x) >= 0)
        n = np.searchsorted(x, self.L, side='right')
        core = super().__call__(x[:n], t, der)
        r = np.exp(x[n:, None]) if not der else np.zeros((len(x)-n, 1))
        a, b = r*np.sin(t), r*np.cos(t)
        outer = dict(x=a, t=b, xx=a, tt=-a, xt=b)
        return {k: np.vstack((core[k], outer[k])) for k in core}


def graded(start, ratio, limit):
    t = [0.]
    while start < limit:
        t.append(t[-1]+start)
        start *= ratio
    return np.array(t)


def primal_grid(f):
    bx, _ = modes.mesh(f, hx=.046, hr=[(170,1.95), (350,2.26), (600,3.35),
                                       (1000,4.6), (1550,6.25), (2000,8.4)])
    bx = np.r_[bx, np.linspace(bx[-1], np.log(3e8), 49)[1:]]
    lo = graded(.0028, 1.146, .076)
    bt = np.r_[lo[:-1], np.linspace(lo[-1], 1.35, 12)[:-1],
               np.linspace(1.35, np.pi, 16)]
    return bx, bt


def grid(f):
    bx, _ = modes.mesh(f, hr=[(300,3.25), (600,4.3), (1200,5.35),
                              (1750,6.45), (2300,7.6)])
    bx = np.r_[bx, np.linspace(bx[-1], np.log(3e8), 49)[1:]]
    lo = graded(.0045, 1.42, .067)
    hi = np.pi-graded(.0022, 1.21, .08)[::-1]
    bt = np.r_[lo[:-1], np.linspace(lo[-1], 1.17, 16)[:-1],
               np.linspace(1.17, hi[0], 14)[:-1], hi]
    return bx, bt


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('base')
    p.add_argument('out')
    p.add_argument('--size', action='store_true')
    p.add_argument('--primal', action='store_true')
    args = p.parse_args()
    f = Extended(args.base)
    x, t = primal_grid(f) if args.primal else grid(f)
    nx, nt = len(x)-1, len(t)-1
    print('grid', nx, nt, nx*nt, 'memory linear GiB', nx*nt*24.23/(536*49))
    if args.size:
        X = f(x, t)
        assert np.all(X['xx'][-1] == -X['tt'][-1])
        assert not f.der(x, t)['t'][-1].any()
    else:
        modejet.run(args.base, args.out, adj=not args.primal, domain=(f, x, t))
