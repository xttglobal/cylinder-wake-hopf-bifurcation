"""Certified lower bounds of the projection Poincare constant (exact rational arithmetic).

M'(m) = min over v in H^1(0,1), v not in P_m, of  int v'^2 / int |v - Pi_m v|^2,  Pi_m the L^2(0,1) projection onto
polynomials of degree <= m.  This is the constant of the cell remainder bound in step 2 of the separation proof
(Section 14.1 of the paper, where the argument is written out):

    int_0^1 |v - Pi_m v|^2 <= (1/M'(m)) int_0^1 |v'|^2   for every v in H^1(0,1).

Argument (Section 14.1 of the paper).  For m >= 1 every eigenvalue mu = k^2 (k > 0) of the Euler-Lagrange problem
v'' + mu (v - Pi_m v) = 0 satisfies j_m(k/2) j_{m-1}(k/2) = 0 (j_n the spherical Bessel function), and M'(m) is the least
such eigenvalue.  So M'(m) >= 4 Y as soon as f_{m-1} and f_m have no zero on [0, Y], where
    f_n(y) = sum_{i>=0} (-y/2)^i / (i! (2n+2i+1)!!),   j_n(x) = x^n f_n(x^2).
m = 0: M'(0) = M(0) = pi^2 (v - mean v is orthogonal to constants and has the same derivative).

Check: f_n is replaced by its degree-K Taylor polynomial P; the tail is alternating with decreasing terms on [0, Y]
(asserted), hence bounded by its first term t_K(Y).  P - t_K(Y) > 0 is proved on [0, Y] by bisection with exact
rationals: on [a, b], P(y) >= P(a) - h |P'(a)| - (h^2/2) sum_i |c_i| i (i-1) b^(i-2), h = b - a.  Control: Y 10^-6 above the true zero must fail."""
import sys
from gmpy2 import mpq as F
from math import factorial

if not __debug__: raise RuntimeError('enable assertions')

def dfact(n):
    r = 1
    while n > 1: r *= n; n -= 2
    return r

def coeffs(n, K):
    return [F((-1)**i, 2**i * factorial(i) * dfact(2*n + 2*i + 1)) for i in range(K)]

def ev(c, y):
    s = F(0)
    for a in reversed(c): s = s * y + a
    return s

def positive(n, Y, K=48):
    """True iff f_n > 0 is proved on [0, Y]; False if a nonpositive value of P - tail is met."""
    c = coeffs(n, K + 1)
    tail = abs(c[K]) * Y**K
    for i in range(K, K + 40):                       # the tail terms decrease from index K on, on [0, Y]
        assert Y < 2 * (i + 1) * (2*n + 2*i + 3)
    c = c[:K]
    d1 = [a * i for i, a in enumerate(c)][1:]                     # P'
    d2 = [abs(a) * i * (i - 1) for i, a in enumerate(c)][2:]      # majorant of |P''| on [0, b]: sum |c_i| i (i-1) b^(i-2)
    stack = [(F(0), Y)]
    pieces = 0
    while stack:
        a, b = stack.pop()
        lo = ev(c, a) - tail
        if lo <= 0 or ev(c, b) - tail <= 0: return False, pieces
        h = b - a
        # P(y) >= P(a) - h |P'(a)| - h^2 max|P''| / 2 on [a, b] (Taylor at a with Lagrange remainder)
        if lo - h * abs(ev(d1, a)) - h * h * ev(d2, b) / 2 > 0: pieces += 1; continue
        if h < F(1, 10**30): return False, pieces
        mid = (a + b) / 2
        stack += [(a, mid), (mid, b)]
    return True, pieces

# z_n^2 rounded down, z_n the first positive zero of j_n (n = 0..7), as exact decimals; certified below, never trusted.
Z2 = {0: '9.869604401089', 1: '20.190728556426', 2: '33.217461914268', 3: '48.831193643619',
      4: '66.954311925104', 5: '87.531220257134', 6: '110.519708317674', 7: '135.886399537363'}

def bound(m, control=False):
    """Certified rational lower bound of M'(m), m >= 1 (or None if not proved)."""
    Y = F(Z2[m - 1]) * (1 - F(1, 10**9))
    if control: Y = F(Z2[m - 1]) * (1 + F(1, 10**6))
    ok = all(positive(n, Y)[0] for n in (m - 1, m))
    return 4 * Y if ok else None

if __name__ == '__main__':
    sys.path[:0] = ['tools', 'proof']
    ctl = len(sys.argv) > 1 and sys.argv[1] == 'control'
    import fem
    MUP = fem.Cells.MUP
    from gmpy2 import mpq
    import common
    assert mpq(float(MUP[0])) <= common.PI[0]**2          # m = 0: pi^2
    out = []
    for m in range(1, len(MUP)):
        b = bound(m, ctl)
        out.append(b)
        if ctl: print('control', m, 'Y = 1.000001 z^2', 'proved' if b is not None else 'not proved (as it must)'); continue
        assert b is not None and F(float(MUP[m])) <= b, m
        print("M'(%d) >= %.9f >= MUP %.6f  (f_%d, f_%d > 0 on [0, Y])" % (m, float(b), MUP[m], m - 1, m))
    if ctl: print('CONTROL', 'FAILED as it must' if all(b is None for b in out) else 'PASSED for some m (wrong)')
    else: print('projection Poincare constants certified for m = 0 ..', len(MUP) - 1)
