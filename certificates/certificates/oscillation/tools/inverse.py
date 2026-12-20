"""Finite comparisons for Section 14, using the original jet cutoff."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import json
from fractions import Fraction as Q

import numpy as np
from scipy.sparse import coo_matrix
import cert2
import closing
import jetcheck
import portable

lc = Q(closing.LC)
alpha = Q('1.0011')


def grams():
    shapes = cert2.shapes(7)[0]
    for d in (0, 1):
        def entry(a, b):
            return sum(Q(x*y, i+j+1) for i, x in enumerate(a) for j, y in enumerate(b))
        yield np.array([[float(entry(a, b)) for b in shapes] for a in shapes])
        shapes = [[i*x for i, x in enumerate(a) if i] for a in shapes]


def axis(b, d, gram, positive):
    h = np.diff(b)
    n = len(h)
    r = 6*np.arange(n)[:, None]+portable.LOCAL
    i, j = np.broadcast_arrays(r[:, :, None], r[:, None, :])
    z = np.where(np.isin(portable.LOCAL, [1, 7]), h[:, None], 1.)
    m = gram*z[:, :, None]*z[:, None, :]*(h if d == 0 else 1/h)[:, None, None]
    if positive:
        m = abs(m)
    return coo_matrix((m.ravel(), (i.ravel(), j.ravel())), shape=(6*n+2, 6*n+2)).tocsr()


def mass(trial):
    bx, bt, data, power = trial
    g = list(grams())
    for k, (lo, hi) in enumerate([('1.803', '1.804'), ('.666', '.667')]):
        a = np.ldexp(data[k, 0], power)
        def energy(positive):
            out = 0.
            for d in (0, 1):
                x = axis(bx, d, g[d], positive)
                t = axis(bt, 1-d, g[1-d], positive)
                for part in a:
                    z = abs(part) if positive else part
                    out += (z*(t@(x@z).T).T).sum()
            return Q(float(out))
        val, total = energy(False), energy(True)
        e = Q('1e-8')*total
        assert total > 1
        assert Q(lo)**2 < val-e <= val+e < Q(hi)**2
        assert 4*(val-e) > Q(hi)**2
        print('Mode mass squared and absolute sum', k, float(val), float(total))


def border(jet):
    a = jetcheck.polynomial(jet['P'])[0, 1]
    a2 = Q(float(a.real))**2+Q(float(a.imag))**2
    assert Q('.0000167')**2 < a2 < Q('.0000168')**2
    t = Q('.236')
    assert Q('.0012499') < Q(closing.T) < Q('.0012501')
    lower = Q('.0102')
    upper = Q('.0000168')*(1+t)/Q('.0012499')
    assert upper < Q(".01662")
    assert Q('.0000167')*(1-t)/Q('.0012501') > lower
    s, root = Q('.626'), Q('.186')
    assert Q(float(jet['kap'])) > root**2
    for side, residual in enumerate(('.000236', '.000457')):
        def v(k):
            return Q('1.0000001')*(Q(float(jet['vv'][side, k]))+Q(float(jet['dv'][side, k])))
        err = (Q('.00003') + v(1)*s + v(3)*s*s + t*sum(v(k) for k in (2, 4, 5))
               + Q(residual)/Q('.060'))
        assert err < Q('.011') and err/root < Q('.060')
        assert v(0)+err < Q('1.012')
    p, q = Q('1.864'), Q('.727')
    assert Q('1.743')*Q('.606')/upper > 63
    assert p*q/lower < 133 and q/lower < 72
    assert alpha*(1+p*q/lower)/(Q('.060')*root) < 12100
    assert Q('1.012')/lower < 100
    assert alpha*(1+p*Q('1.012')/(root*lower))/Q('.060') < 16700
    assert alpha/Q('.046') < 22 and 22/root < 12100
    print('First harmonic, pairing > .0102, projection norm in (63,133)')


def harmonics(rows):
    assert lc/Q('23.44') < alpha
    for k in range(1, 13):
        for parity in ('o' if k == 1 else 'eo'):
            row = rows[k, parity]
            assert row['k'] == k and row['q'] == 0 and row['par'] == parity
            kap, delta, gamma, top = map(Q, (row['kap'], row['delta'], row['gamma'], row['upper']))
            assert row['a'] == .2 and row['mass'] == .15 and gamma >= 0
            if k == 1:
                d, h, ec, ey, dn = map(Q, ('1.00006', '.03901', '4.8e-7', '3.4e-6', '.005668'))
                assert dn > Q('.000382')+Q('.10343')*h+Q('.0012501')
                c, D, M, sig, c4, root = map(Q, ('.2989', '.00271', '.0431', '.046', '92', '.186'))
            elif k < 12:
                d, h, ec, ey = map(Q, ('1.0018', '.02501', '2e-7', '2e-6'))
                dn = Q('.002511')*k
                c, D, M = map(Q, ('.29969', '.00138', '.0215'))
                sig = Q('.0733' if k == 2 else '.20')
                c4, root = Q('64.75'), Q('.1868')*k
            else:
                d, ec, c4, sig = map(Q, ('1.014', '2e-7', '31', '.091'))
            assert d*d > 1+delta**2 and 8*kap*c4**4 > Q('66.5')**4
            dc = lc*ec*c4
            if k < 12:
                assert Q(.3)-gamma-d*dc > c and kap > root**2
                assert h/(lc-h)+dc < D and h*Q('.32')+lc*ey+dn/root < M
                def target(s):
                    return (c-d*s)/(1+((s+D)/Q(.2))**2+(M/Q(.15))**2)
                assert top < target(sig)
                if k == 1:
                    assert top > target(Q('.047'))
                    continue
                if k == 2 and parity == 'e':
                    assert top > target(Q('.074'))
            else:
                assert Q(.45)-gamma-d*dc-top > d*sig
                assert delta*Q('8.55') > d*sig*kap/12
            r, g = (196, 52) if k == 2 else (48, 16) if k < 12 else (16, 13)
            assert k*alpha < r*kap*sig
            assert k*alpha**2 < g*g*kap*sig**2
    print('Higher harmonics, L2 and gradient comparisons PASS')


def check(jet, rows, trial):
    harmonics(rows)
    mass(trial)
    border(jet)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    with open('certificates/separation.txt') as f:
        records = [json.loads(line.split(' ', 1)[1]) for line in f if line.startswith('SEPARATED ')]
    with np.load(portable.JET) as jet:
        check(jet, {(r['k'], r['par']): r for r in records}, portable.read())
