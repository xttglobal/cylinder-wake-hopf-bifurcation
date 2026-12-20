# Ball arrays: midpoints in x87 extended precision (u = 2^-64), radii in double, inflated at each step.  Products of matrices: ball.c.  Gauss points, B-splines: local recurrence.
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import ctypes as C, os, subprocess, tempfile, functools, numpy as np, gmpy2, mpmath as mp
H = os.path.dirname(os.path.abspath(__file__)); LD = np.longdouble; U = 2. ** -63; SL = 1 + 1e-11; gmpy2.get_context().precision = 160; assert np.finfo(LD).nmant == 63
def lib(name, flags):
    with tempfile.TemporaryDirectory() as d:
        so, c = os.path.join(d,'lib'+name+'.so'),os.path.join(H,name+'.c')
        subprocess.check_call(['gcc',*flags,'-ffp-contract=off','-shared','-fPIC','-o',so,c,'-lm'])
        return C.CDLL(so)
_l = lib('ball', ['-O3']); _g = _l.gemmb; _g.restype = None; P_ = C.c_void_p; I_ = C.c_long; _g.argtypes = [I_, I_, I_, I_, P_, P_, I_, P_, P_, I_, P_, P_, C.c_int]
_l.environment.restype = None
_l.environment()
np.seterr(divide='raise', over='raise', invalid='raise')
f64 = lambda m: np.abs(m).astype(float) + 1e-300
class B:
    __slots__ = ('m', 'r'); __array_ufunc__ = None
    def __init__(s, m, r=None):
        s.m = np.asarray(m, LD); r = np.zeros(s.m.shape) if r is None else np.asarray(r, float); s.r = r if r.shape == s.m.shape else np.broadcast_to(r, s.m.shape).copy()
    @staticmethod
    def f(m, k=1): m = np.asarray(m, LD); return B(m, f64(m) * U * k * SL)           # known up to k units in the last place
    def a(s): return (f64(s.m) + s.r) * SL                                           # upper bound of |.|
    def __add__(s, o):
        o = o if isinstance(o, B) else B(o); m = s.m + o.m; return B(m, (s.r + o.r + f64(m) * U) * SL)
    __radd__ = __add__
    def __neg__(s): return B(-s.m, s.r)
    def __sub__(s, o): return s + (-o if isinstance(o, B) else B(-np.asarray(o, LD)))
    def __rsub__(s, o): return -s + o
    def __mul__(s, o):
        if not isinstance(o, B): o = np.asarray(o, LD); m = s.m * o; return B(m, (s.r * f64(o) + f64(m) * U + 1e-300) * SL)
        m = s.m * o.m; return B(m, (f64(s.m) * o.r + s.r * (f64(o.m) + o.r) + f64(m) * U + 1e-300) * SL)
    __rmul__ = __mul__
    def inv(s): m = 1 / s.m; a = f64(s.m) / SL; assert ((s.r < a / 2) & (a >= 1e-120) & (a <= 1e120)).all(); return B(m, (f64(m) * U + s.r / (a * (a - s.r)) + 1e-300) * SL)
    def sqrt(s): m = np.sqrt(s.m); a = f64(s.m) / SL; assert ((s.m > 0) & (s.r < a / 2) & (a >= 1e-120)).all(); return B(m, (f64(m) * U + s.r / np.sqrt(a)) * SL)
    def __truediv__(s, o): return s * (o if isinstance(o, B) else B(o)).inv()        # o exact if not a ball
    def __rtruediv__(s, o): return s.inv() * o
    @staticmethod
    def z(sh): return B(np.zeros(sh, LD))
    def __getitem__(s, k): return B(s.m[k], s.r[k])
    @property
    def shape(s): return s.m.shape
    @property
    def T(s): return B(np.swapaxes(s.m, -1, -2), np.swapaxes(s.r, -1, -2))
    def tr(s, *p): return B(s.m.transpose(*p), s.r.transpose(*p))
    def re(s, *sh): sh = sh[0] if len(sh) == 1 and isinstance(sh[0], tuple) else sh; return B(s.m.reshape(sh), s.r.reshape(sh))
    def __matmul__(s, o): return mul(s, o)
    def copy(s): return B(s.m.copy(), s.r.copy())
    def sum(s, ax): n = s.m.shape[ax]; assert 0 < n <= 8192; return B(s.m.sum(ax), (s.r.sum(ax) + f64(s.m).sum(ax) * n * U + 1e-300) * SL)      # summation error of n terms, charged in A.3 of the paper
    def lo(s): x = s.m.astype(float); return x - s.r - 2.**-50 * (np.abs(x) + s.r) - 1e-300       # doubles below / above the ball
    def hi(s): x = s.m.astype(float); return x + s.r + 2.**-50 * (np.abs(x) + s.r) + 1e-300
    def put(s, k, o, add=False):                                                     # in place: s[k] = o or s[k] + o
        if add: o = s[k] + o
        s.m[k] = o.m; s.r[k] = o.r
def mul(a, b, sym=False):
    """a @ b, batched over the leading axes of either; sym: b = a^T"""
    a = a if isinstance(a, B) else B(a); b = b if isinstance(b, B) else B(b); n, k = a.shape[-2:]; m = b.shape[-1]; assert b.shape[-2] == k; la, lb = a.shape[:-2], b.shape[:-2]; l = la or lb; assert not (la and lb) or la == lb; nb = int(np.prod(l)) if l else 1
    c = lambda v, t: np.ascontiguousarray(v, t); z = [c(a.m, LD), c(a.r, float), c(b.m, LD), c(b.r, float)]; M = np.empty((nb, n, m), LD); R = np.empty((nb, n, m)); pr = lambda v: v.ctypes.data if v.any() else None
    assert not sym or n == m
    _g(nb, n, k, m, z[0].ctypes.data, pr(z[1]), n * k if la else 0, z[2].ctypes.data, pr(z[3]), k * m if lb else 0, M.ctypes.data, R.ctypes.data, int(sym)); return B(M.reshape(*l, n, m), R.reshape(*l, n, m))
gram = lambda a: mul(a.T, a, True)
def cat(v, ax=0): return B(np.concatenate([x.m for x in v], ax), np.concatenate([x.r for x in v], ax))
def stack(v, ax=0): return B(np.stack([x.m for x in v], ax), np.stack([x.r for x in v], ax))
def outer(a, b): return B(a.m[..., :, None], a.r[..., :, None]) * B(b.m[..., None, :], b.r[..., None, :])
def ld(v):
    """numbers of 160 bits -> balls (within 2^-63 relative; error of the numbers below 2^-100 relative supposed)"""
    v = np.asarray(v, object); x = [gmpy2.mpfr(x) for x in v.ravel()]; assert all(abs(y) < 1e300 for y in x); t = np.array([abs(y) < 2. ** -900 for y in x])     # tiny numbers: 0 with radius 2^-900
    g = lambda x: LD(float(x)) + LD(float(x - gmpy2.mpfr(float(x)))); m = np.array([LD(0) if s_ else g(y) for y, s_ in zip(x, t)], LD); b = B.f(m, 1.01); b.r[t] = 2. ** -900; return b.re(*v.shape)
def mq(x): assert x == 0 or 1e-250 < abs(x) < 1e250; h = float(x); return gmpy2.mpfr(h) + gmpy2.mpfr(float(LD(x) - LD(h)))       # exact
def fun(f, b, lip):
    """f(ball) for a function f of 160-bit numbers with |f'| <= lip on the ball"""
    r = ld([f(mq(v)) for v in np.ravel(b.m)]).re(*b.shape); return B(r.m, (r.r + b.r * lip) * SL)
PI = ld(gmpy2.const_pi())
def expb(b):
    assert np.all(b.r < .5)
    v = ld([gmpy2.exp(mq(x)) for x in np.ravel(b.m)]).re(*b.shape)
    return B(v.m, (v.r + b.r * (2*v.a()) + 1e-300) * SL)
@functools.lru_cache(None)
def gauss(N):
    """nodes and weights on [0, 1] (sum 1) as balls, proved by sign changes of P_N"""
    assert 1 < N <= 64
    X, W = [], []
    def P(x):
        a, b = 1, x
        for k in range(2, N + 1): a, b = b, ((2 * k - 1) * x * b - (k - 1) * a) / k
        return b, N * (x * b - a) / (x * x - 1)
    for v in np.polynomial.legendre.leggauss(N)[0]:
        with gmpy2.local_context(gmpy2.context(),precision=384):
            v = gmpy2.mpfr(float(v))
            for _ in range(7):
                a, b = P(v)
                v -= a / b
            y, h = gmpy2.mpq(v), gmpy2.mpq(1, 2**240)
            assert abs(y) < gmpy2.mpq(9999,10000)
            assert P(y-h)[0] * P(y+h)[0] < 0
            t = P(y)[1]
            assert abs(t) > 1
            w = 1 / ((1-y*y)*t*t)
        X.append(gmpy2.mpfr((1+y)/2)); W.append(gmpy2.mpfr(w))
    assert len(X) == N and all(b-a > 1e-6 for a,b in zip(X,X[1:]))
    return ld(X), ld(W), X
def legendre(n, xs, d=0):
    """orthonormal Legendre polynomials of [0, 1], degrees < n, at 160-bit points xs: balls (points, n); d = 1: derivatives"""
    assert 1 <= n <= 24 and d in (0,1)
    out = []
    for x in xs:
        y = 2 * gmpy2.mpfr(x) - 1; p = [gmpy2.mpfr(1), y]; q = [gmpy2.mpfr(0), gmpy2.mpfr(1)]
        for k in range(2, n): p.append(((2 * k - 1) * y * p[-1] - (k - 1) * p[-2]) / k); q.append(q[-2] + (2 * k - 1) * p[-2])
        out.append([gmpy2.sqrt(gmpy2.mpfr(2 * k + 1)) * (2 * q[k] if d else p[k]) for k in range(n)])
    r = ld(out); return B(r.m, r.r + 1e-30)                          # degrees <= 23, see proof
def basis(K, p, j, x, nd):
    """derivatives 0..nd-1 of the p + 1 B-splines alive on the cells j (knots K: doubles or balls) at the balls x (cells x nodes): list of balls (cells, nodes, p + 1)"""
    K = K if isinstance(K, B) else B(K); out = []; inv = lambda a, b: (K[b] - K[a]).inv()[:, None]
    def up(N, d, der):
        R = []
        for k in range(d + 1):
            i = j - d + k; T = []
            if k > 0: f = inv(i, i + d); T.append(N[k - 1] * f * (LD(d) if der else x - K[i][:, None]))
            if k < d: f = inv(i + 1, i + d + 1); T.append(N[k] * f * (LD(-d) if der else K[i + d + 1][:, None] - x))
            R.append(functools.reduce(lambda a, b: a + b, T))
        return R
    assert 1 <= nd <= p+1
    rows = [[B(np.ones(x.shape))]]
    for d in range(1, p+1):
        rows = [up(rows[0], d, False)] + [up(r, d, True) for r in rows[:nd-1]]
    return [stack(r,2) for r in rows]
if __name__ == '__main__':                                           # self test: products against 160 bits, time of one large product
    import time; g = np.random.default_rng(1); a, b = B(g.normal(size=(3, 7, 9)), 1e-12 * g.random((3, 7, 9))), B(g.normal(size=(9, 5)), 1e-13 * g.random((9, 5))); c = a @ b; bad = 0
    for t in range(200):
        A, D = [[gmpy2.mpfr(float(v)) + gmpy2.mpfr(float(r)) * gmpy2.mpfr(s) for v, r, s in zip(x.m.ravel().astype(float), x.r.ravel(), g.choice([-1., 1.], x.m.size))] for x in (a[1], b)]; i, j = g.integers(7), g.integers(5); v = sum(A[i * 9 + q] * D[q * 5 + j] for q in range(9)); bad += abs(float(v - mq(c.m[1, i, j]))) > c.r[1, i, j]
    X = B(g.normal(size=(392, 158)), 1e-18); t = time.time(); Z = gram(X); t1 = time.time(); Y = X.T @ X; print('violations', bad, 'gram %.4f s, product %.4f s' % (t1 - t, time.time() - t1), abs(Z.m - Y.m).max(), Z.r.max(), 'true error <=', abs(Z.m.astype(float) - X.m.astype(float).T @ X.m.astype(float)).max())
    x, w, X = gauss(14); F = legendre(14, X); print('orthonormality', f64((F.T @ (F * w[:, None])).m - np.eye(14)).max(), (F.T @ (F * w[:, None])).r.max())
