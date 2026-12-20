# Certified residual of the stored base flow.  Psi = (e^x - (1+2x)e^-x) sin th + sum_k tau^k s_k, q = sum_k tau^k q_k, tau = lam - lam_c; s_k, q_k splines with the stored doubles as coefficients, knots: bx (doubles)
# in x, dyadic multiples of 1 (doubles) in the variable t = nth th/pi.  Ball arithmetic: midpoints in extended precision (u = 2^-64), radii in double (inflated by SL at each step).
# On a cell every factor e^(a x), sin th, cos th is a Taylor polynomial of degree n plus a remainder (bounded, 'tau' below); the main part of a residual is then a polynomial of known
# degree < N, its L2 norm is the N-point Gauss sum, its sup norm at most the sum of the absolute values of its Legendre coefficients.
#    python3 tools/resid.py FLOW.npz [control]
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time, functools, numpy as np, gmpy2, mpmath as mp
sys.path.insert(0, 'tools')
LD = np.longdouble; UL = 2. ** -63; SL = 1 + 1e-13; gmpy2.get_context().precision = 120

def ld(v):
    """120-bit numbers -> extended precision (relative error < 2^-63)"""
    v = np.asarray(v, object); f = lambda x: LD(float(x)) + LD(float(x - gmpy2.mpfr(float(x)))); return np.array([f(x) for x in v.ravel()], LD).reshape(v.shape)
def mq(x): h = float(x); return gmpy2.mpfr(h) + gmpy2.mpfr(float(LD(x) - LD(h)))       # exact

class B:
    """ball array"""
    __slots__ = ('m', 'r')
    def __init__(s, m, r=None): s.m = np.asarray(m, LD); s.r = np.zeros(s.m.shape) if r is None else np.broadcast_to(np.asarray(r, float), s.m.shape)
    @staticmethod
    def f(m): m = np.asarray(m, LD); return B(m, abs(m).astype(float) * UL * SL)       # correctly computed up to 1 ulp
    def a(s): return (abs(s.m).astype(float) + s.r) * SL                               # upper bound of |.|
    def __add__(s, o):
        if not isinstance(o, B): o = B(o)
        m = s.m + o.m; return B(m, (s.r + o.r + abs(m).astype(float) * UL) * SL)
    __radd__ = __add__
    def __neg__(s): return B(-s.m, s.r)
    def __sub__(s, o): return s + (-o if isinstance(o, B) else B(-np.asarray(o, LD)))
    def __mul__(s, o):
        if not isinstance(o, B): o = B(o)
        m = s.m * o.m; return B(m, (abs(s.m).astype(float) * o.r + s.r * (abs(o.m).astype(float) + o.r) + abs(m).astype(float) * UL + 1e-300) * SL)
    __rmul__ = __mul__
    def __getitem__(s, k): return B(s.m[k], s.r[k])
    def T(s, *p): return B(s.m.transpose(*p), s.r.transpose(*p))
    def re(s, *sh): return B(s.m.reshape(*sh), s.r.reshape(*sh))
def dot(a, b):
    """a @ b for balls (n-term sums: error (n + 2) u |a||b|)"""
    n = a.m.shape[-1]; A, C = abs(a.m).astype(float), abs(b.m).astype(float); m = np.matmul(a.m, b.m); return B(m, (np.matmul(A, b.r + (n + 2) * UL * C) + np.matmul(a.r, C + b.r) + 1e-300) * (SL + n * 1e-15))
def add(v): return functools.reduce(lambda x, y: x + y, v)

@functools.lru_cache(None)
def gauss(N):
    """nodes (extended precision, within 1e-18 of the true ones), weights as balls; verified by sign changes of P_N"""
    mp.mp.prec = 500; iv = mp.iv; iv.prec = 500; x0 = np.polynomial.legendre.leggauss(N)[0]; X, W = [], []
    def P(x, one):
        a, b = one, x
        for k in range(2, N + 1): a, b = b, ((2 * k - 1) * x * b - (k - 1) * a) / k
        return b, N * (x * b - a) / (x * x - one)
    for v in x0:
        v = mp.mpf(v)
        for _ in range(7): a, b = P(v, mp.mpf(1)); v -= a / b
        e = mp.mpf(10) ** -70; lo, hi = P(iv.mpf(v - e), iv.mpf(1))[0], P(iv.mpf(v + e), iv.mpf(1))[0]; assert (lo * hi).b < 0; I = iv.mpf([v - e, v + e]); w = 2 / ((1 - I * I) * P(I, iv.mpf(1))[1] ** 2); assert w.delta < 1e-22
        X.append(gmpy2.mpfr(mp.nstr(v, 36))); W.append(gmpy2.mpfr(mp.nstr(mp.mpf(w.mid), 36)))
    X = ld(X); assert len(X) == N and (np.diff(X) > 1e-9).all(); return X, B.f(ld(W))
@functools.lru_cache(None)
def legen(N):
    """L[k, i]: Legendre coefficient k of the interpolant from its Gauss values; C[j, i]: its integral from -1 to node j"""
    x, w = gauss(N); iv = mp.iv; iv.prec = 500; y = [iv.mpf(str(mq(v))) for v in x]; P = [[iv.mpf(1)] * N, y]       # in intervals of 500 bits (the recurrence in balls would lose (1 + sqrt 2)^N)
    for k in range(2, N + 1): P.append([((2 * k - 1) * t * a - (k - 1) * b) / k for t, a, b in zip(y, P[-1], P[-2])])
    def ball(q): assert q.delta < 1e-25; return gmpy2.mpfr(mp.nstr(mp.mpf(q.mid), 36))
    V = B.f(ld([[ball(q) for q in r] for r in P])); V = B(V.m, V.r + 1e-24); L = V[:N] * w * (np.arange(N) + LD(.5))[:, None]; Q = [V[1] + 1] + [(V[k + 1] - V[k - 1]) * B.f(1 / LD(2 * k + 1)) for k in range(1, N)]
    Q = B(np.array([p.m for p in Q]), np.array([p.r for p in Q])); return L, dot(Q.T(1, 0), L)
@functools.lru_cache(None)
def leb(N):
    """for interpolation at the N nodes x = gauss(N) (the extended-precision points themselves): an upper bound of the Lebesgue constant max_y sum_i |l_i(y)| on [-1, 1], and of
    e = ||V^T L - I||_inf (V[k, i] = P_k(x_i), L = legen(N)[0]): the polynomial with the Legendre coefficients L F differs from the interpolant of F by at most Lebesgue * e * max|F|.
    Lebesgue: on each interval between consecutive nodes (and the two end intervals) no l_i changes sign, so sum_i |l_i| is one polynomial of degree N - 1 there; by Ehlich-Zeller
    its sup is at most its maximum over the m = 8N Chebyshev zeros of the interval divided by cos(pi (N - 1) / 2m) >= cos(pi / 16) > .9807; the values in double intervals"""
    x, w = gauss(N); L = legen(N)[0]; iv = mp.iv; iv.prec = 500; y = [iv.mpf(str(mq(v))) for v in x]; P = [[iv.mpf(1)] * N, y]
    for k in range(2, N): P.append([((2 * k - 1) * t * a - (k - 1) * b) / k for t, a, b in zip(y, P[-1], P[-2])])
    def ball(q): assert q.delta < 1e-25; return gmpy2.mpfr(mp.nstr(mp.mpf(q.mid), 36))
    V = B.f(ld([[ball(q) for q in r] for r in P])); V = B(V.m, V.r + 1e-24)
    E = dot(V.T(1, 0), L) - np.eye(N, dtype=LD); e = E.a().sum(1).max() * (1 + 1e-12)
    xd = x.astype(float); X = Iv(np.nextafter(xd, -np.inf), np.nextafter(xd, np.inf))
    assert (X.a <= x).all() and (X.b >= x).all()
    b = [1., *xd, 1.]; b[0] = -1.; m = 8 * N; ck = np.cos((2 * np.arange(1, m + 1) - 1) * np.pi / (2 * m)); c = np.array([(u + v) / 2 + (v - u) / 2 * ck for u, v in zip(b[:-1], b[1:])]).ravel(); Y = Iv(c - 1e-15, c + 1e-15)          # Chebyshev zeros of each interval, within 1e-15
    om = Iv(np.ones_like(c))
    for i in range(N): om = om * (Y - Iv(X.a[i], X.b[i]))
    beta = []
    for i in range(N):
        q = Iv(1.)
        for j in range(N):
            if j != i: q = q * (Iv(X.a[i], X.b[i]) - Iv(X.a[j], X.b[j]))
        beta.append(q)
    up = lambda v: np.maximum(abs(v.a), abs(v.b)); s = np.zeros_like(c)
    for i in range(N):
        d = Y - Iv(X.a[i], X.b[i]); assert (d.low() > 0).all(); s = s + up(om) / beta[i].low() / d.low() * (1 + 1e-14)
    assert all(bt.low() > 0 for bt in beta)
    return s.max() * (1 + 1e-12) / .9807, e

@functools.lru_cache(None)
def chebtab(N, M):
    """P_k(y_i), k < N, at the m = M N Chebyshev zeros y_i of [-1, 1] (500-bit intervals): double midpoints and one radius for the table"""
    iv = mp.iv; iv.prec = 500; m = M * N; y = [iv.cos(iv.pi * (2 * i - 1) / (2 * m)) for i in range(1, m + 1)]; P = [[iv.mpf(1)] * m, y]
    for k in range(2, N): P.append([((2 * k - 1) * t * a - (k - 1) * b) / k for t, a, b in zip(y, P[-1], P[-2])])
    T = np.array([[float(q.mid) for q in r] for r in P]).T; rad = max(float(q.delta) for r in P for q in r) + 1.2e-16; assert rad < 1e-14; return T, rad
def supcheb(A, M=6):
    """upper bound of sup over [-1, 1]^2 of |sum_kl A_kl P_k(x) P_l(t)| per cell, A balls (cells, nx, nt): Ehlich-Zeller in each variable (a polynomial of degree d with
    |p| <= 1 at the m Chebyshev zeros has |p| <= 1 / cos(pi d / 2m) on [-1, 1]) on the M nx x M nt Chebyshev grid; the grid values in double: |P_k| <= 1 there, so the
    two matrix products err by at most (nx + nt + 2) u sum |A|, the table radius by (2 rad + rad^2) sum |A|, the coefficient radii by sum A.r"""
    nx, nt = A.m.shape[1:]; (Tx, rx), (Tt, rt) = chebtab(nx, M), chebtab(nt, M); Am = A.m.astype(float); sa = abs(A.m).astype(float).sum((1, 2)) * (1 + 1e-15)
    G = np.abs(np.matmul(np.matmul(Tx, Am), Tt.T)).max((1, 2))
    err = sa * ((nx + nt + 4) * 1.2e-16 + 2 * (rx + rt) + 4 * rx * rt + 1e-15) + A.r.sum((1, 2)) * (1 + 1e-12) + abs(A.m - Am).astype(float).sum((1, 2)) * 1.01
    return (G * (1 + 1e-15) / (np.cos(np.pi / (2 * M)) ** 2 * (1 - 1e-15)) + err) * (1 + 1e-14)

def basis(K, p, j, x, nd=4):
    """derivatives 0..nd-1 of the p+1 B-splines on the cells j (knots K exact) at points x (cells x nodes): list of balls (cells, nodes, p+1)"""
    K = np.asarray(K, LD); out = []; inv = lambda a, b: B.f(1 / (K[b] - K[a]).astype(LD)) * B(np.ones(len(j)), 2 * UL)
    def up(N, d, der):
        # N: list of d balls (degree d-1) -> d+1 balls (degree d)
        R = []
        for k in range(d + 1):
            i = j - d + k; T = []
            if k > 0: f = inv(i, i + d)[:, None] if False else B(inv(i, i + d).m[:, None], inv(i, i + d).r[:, None]); T.append(N[k - 1] * f * (LD(d) if der else B(x) - K[i][:, None]))
            if k < d: f = inv(i + 1, i + d + 1); f = B(f.m[:, None], f.r[:, None]); T.append(N[k] * f * (LD(-d) if der else B(-x) + K[i + d + 1][:, None]))
            R.append(add(T))
        return R
    for nu in range(nd):
        N = [B(np.ones(x.shape))]
        for d in range(1, p + 1): N = up(N, d, d > p - nu)
        out.append(B(np.stack([v.m for v in N], 2), np.stack([v.r for v in N], 2)))
    return out

def expo(x, a):
    """e^(a x) at extended-precision points"""
    return B.f(ld([gmpy2.exp(a * mq(v)) for v in np.ravel(x)]).reshape(np.shape(x)))
def trig(t, nth):
    f = [gmpy2.sin_cos(gmpy2.const_pi() * mq(v) / nth) for v in t.ravel()]; return [B.f(ld([v[k] for v in f]).reshape(t.shape)) for k in (0, 1)]
def rem(a, n):
    """remainder of the Taylor polynomial of degree n of exp on |x| <= a (a < 1)"""
    return a ** (n + 1) / float(gmpy2.fac(n + 1)) * 2
def deg(a, tol):
    n = 3
    while rem(a, n) > tol: n += 1
    return n

class Stored:
    def __init__(s, f):
        z = np.load(f, allow_pickle=False); s.p = int(z['p']); s.lc = float(z['lam']); s.nth = int(z['nth']); s.bx = z['bx']; s.C = z['C']; s.lev = z['lev']; s.ms = [z['m%d' % k] for k in range(int(z['nm']))]; p = s.p; s.nx = len(s.bx) - 1 + p; s.tx = np.r_[[s.bx[0]] * p, s.bx, [s.bx[-1]] * p]; assert s.bx[0] == 0
        s.K = []; s.N = []
        for t in s.ms:
            n = len(t) - 1; assert t[0] == 0 and t[-1] == s.nth and (np.diff(t) > 0).all(); K = np.r_[-t[p:0:-1], t, 2 * s.nth - t[n - 1:n - 1 - p:-1]]; s.K.append(K); s.N.append(len(K) - p - 1)
        s.u = [s.unfold(c) for c in s.C]
    def unfold(s, c):
        """folded coefficients -> all, with the exact reflections (odd for psi, even for q); psi-functions i < 2 absent"""
        o = 0; out = []; p = s.p
        for i in range(s.nx):
            N = s.N[s.lev[i]]; pair = []
            for sg in (-1, 1):
                v = np.zeros(N, LD)
                if sg == 1 or i >= 2:
                    done = np.zeros(N, bool)
                    for j in range(N):
                        if done[j]: continue
                        m = p - 1 - j if j <= p - 1 else 2 * N - p - 1 - j if j >= N - p else j; done[j] = done[m] = True
                        if m == j and (j <= p - 1 or j >= N - p) and sg < 0: continue
                        v[j] = c[o]
                        if m != j: v[m] = sg * c[o]
                        o += 1
                pair.append(v)
            out.append(pair)
        s.glob = len(c) - o; return out
    def element(s, e, tol=1e-40):
        """balls of the parts Z, Z_x, Z_t, Psi_x, Psi_t, q_x, q_t (orders 0..K) at Gauss nodes; cells, widths; sup bound of the Taylor remainders of r f_r, r f_th and the polynomial degrees"""
        p = s.p; a, b = s.bx[e], s.bx[e + 1]; h = b - a; I = np.arange(e, e + p + 1); t = np.unique(np.concatenate([s.ms[l] for l in {s.lev[i] for i in I}])); ht = np.diff(t) * np.pi / s.nth; n = max(deg(3 * h / 2 * 1.01, tol), 4); nt = deg(ht.max() / 2 * 1.01, tol)
        dx = p + 2 * n + 1 + max(p - 1, n + 1); dt = 2 * max(p, nt) + nt + 1; gx, wx = gauss(dx + 1); gt, wt = gauss(dt + 1); x = (LD(a) + LD(b)) / 2 + LD(h) / 2 * gx; T = ((LD(1) * t[1:] + t[:-1]) / 2)[:, None] + (np.diff(t).astype(LD) / 2)[:, None] * gt; nc = len(ht); mid = (t[1:] + t[:-1]) / 2
        Bx = [v[0] for v in basis(s.tx, p, np.array([e + p]), x[None])]; pi_ = B.f(ld([gmpy2.mpfr(s.nth) / gmpy2.const_pi()])[0]); ps = [B(LD(1)), pi_, pi_ * pi_, pi_ * pi_ * pi_]; tab = {}
        for l in {s.lev[i] for i in I}: j = np.searchsorted(s.K[l], mid) - 1; tab[l] = (j[:, None] - p + np.arange(p + 1), basis(s.K[l], p, j, T))
        E, M = expo(x, 1), expo(x, -1); ex = lambda v: B(v.m[None, :, None], v.r[None, :, None]); S, C = trig(T, s.nth); et = lambda v: B(v.m[:, None, :], v.r[:, None, :]); S, C = et(S), et(C); M2 = ex(M * M); M3 = M2 * ex(M); X = ex(B(x)); E, M = ex(E), ex(M); g = [E - M - X * M * LD(2), E - M + X * M * LD(2)]
        out = []; sup = []; Lx, Lt = legen(len(gx))[0], legen(len(gt))[0]
        for k in range(len(s.u)):
            A = []
            for q in (0, 1):
                V = []
                # only derivatives are used and the local B-splines sum to 1 in each variable, so a constant per theta-cell (the same for all xi-functions) may be taken off every
                # coefficient: the rounding radii then scale with the local variation of the coefficients, not with their size (outside the wake s is nearly constant)
                ref = s.u[k][I[p // 2]][q][tab[s.lev[I[p // 2]]][0][:, p // 2]]; cf = lambda i: B.f(s.u[k][i][q][tab[s.lev[i]][0]] - ref[:, None]); rp = lambda v: np.repeat(v, len(gt), 0)[:, :, None]
                Cf = [cf(i) for i in I]
                for l in range(4):
                    Y = [dot(tab[s.lev[i]][1][l].re(nc * len(gt), 1, p + 1), B(rp(c.m), rp(c.r))) for i, c in zip(I, Cf)]; V.append(B(np.stack([v.m[:, 0, 0] for v in Y]), np.stack([v.r[:, 0, 0] for v in Y])) * ps[l])
                A.append(V)
            D = lambda q, i, l: dot(Bx[i], A[q][l]).re(len(gx), nc, len(gt)).T(1, 0, 2)
            d = {m: D(0, *m) for m in ((1, 0), (0, 1), (2, 0), (0, 2), (2, 1), (0, 3), (3, 0), (1, 2))}; L = d[2, 0] + d[0, 2]; Z = M2 * L; Zx = M2 * (d[3, 0] + d[1, 2] - L * LD(2)); Zt = M2 * (d[2, 1] + d[0, 3]); Px, Pt = d[1, 0], d[0, 1]
            if k == 0: Z = Z + M3 * S * LD(4); Zx = Zx - M3 * S * LD(12); Zt = Zt + M3 * C * LD(4); Px = Px + g[1] * S; Pt = Pt + g[0] * C
            out.append((Z, Zx, Zt, Px, Pt, D(1, 1, 0), D(1, 0, 1)))
            # sup of |d_x^i d_t^l s| and of q_x, q_t on the element: each is a polynomial of degree < the number of Gauss points in each variable on each cell, so its sup is at most the sum of the
            # absolute values of its Legendre coefficients (|P_k| <= 1), which the Gauss values give exactly (in balls)
            d['qx'], d['qt'] = out[-1][5:]; sup.append([dot(dot(Lx, d[m]), Lt.T(1, 0)).a().sum((1, 2)).max() * SL for m in ((1, 0), (0, 1), (2, 0), (0, 2), (2, 1), (0, 3), (3, 0), (1, 2), 'qx', 'qt')])
        return (x, wx, h), (T, wt, ht), (E, X, S, C), out, (sup, rem(3 * h / 2 * 1.01, n), rem(ht.max() / 2 * 1.01, nt)), (dx, dt)
    def orders(s, P):
        """coefficients of tau^j, j = 0..2K+1, of r f_r and r f_th"""
        K = len(P) - 1; out = []
        for j in range(2 * K + 2):
            f = [[], []]
            if j <= K: Z, Zx, Zt, _, _, qx, qt = P[j]; f = [[qx, -Zt], [qt, Zx]]
            for m, l in ((j, B(LD(s.lc))), (j - 1, B(LD(1)))):
                for i in range(max(0, m - K), min(m, K) + 1):
                    for a in (0, 1): f[a].append(-(l * P[i][0] * P[m - i][3 + a]))
            out.append([add(v) for v in f])
        return out
    def tail(s, x0, x1, sup, rx, rt):
        """sup bound of what the Taylor remainders change in r f_r, r f_th (all orders together) and in their combinations with cos, sin; at most 9 factors are expanded, the points included"""
        q = 9 * (rx + rt) * (1 + rx + rt) ** 9; a = np.sum(sup, 0); Pm = a[0] + a[1] + 3 * (1 + x1) * np.exp(x1) * 2; Zm = np.exp(-2 * x0) * 3 * a[2:8].sum() + 32 * np.exp(-3 * x0); return 2 * q * (Zm * (1 + (s.lc + 1) * Pm) + a[8] + a[9]) * (1 + 1e-9)
    def near(s, e, perturb=0.):
        """element e, r < R1: for each order the bounds of rho_w, of the mean part and of the g-part (full circle)"""
        (x, wx, h), (T, wt, ht), (E, X, S, C), P, (sup, rx, rt), (dx, dt) = s.element(e); F = s.orders(P); tau = s.tail(s.bx[e], s.bx[e + 1], sup, rx, rt) * np.exp(s.bx[e + 1]) * (1 + s.bx[e + 1]) * (1 + 1e-9); out = []; nt = len(wt.m); Ch = legen(nt)[1]; hh = B(ht.astype(LD), ht * 1e-15); pin = B.f(ld([1 / gmpy2.const_pi()])[0]); s.info = (len(x), nt, len(ht), tau)
        W = B(wt.m[None, :], wt.r[None, :]) * B(hh.m[:, None], hh.r[:, None]) * LD(.5); Wx = wx * B(LD(h) / 2, h * UL); w3 = B(W.m[:, None, :], W.r[:, None, :])
        # the nodes are within dl of the Gauss points (rounding to long double): a Gauss sum of a polynomial p of degree d (interpolant of the node values F at the actual nodes)
        # errs by at most 2 dl sup|p'| <= 2 dl d^2 Lambda max|F| (Markov) in reference coordinates (squares: degree 2n-2, Lambda^2); the partial integrals (legen C) are those of the
        # interpolant of (I + E)F, ||E|| <= e (leb), with upper limits off by dl: 2 Lambda (e + dl) max|F| in reference coordinates.  dl: 120-bit roots rounded (ld: < 2^-63 relative)
        nx = len(x); (lx, ex), (lt, et) = leb(nx), leb(nt); dl = 1.1e-19; dq = 4 * dl * ((2 * nx - 2) ** 2 + (2 * nt - 2) ** 2) * (lx * lt) ** 2
        l2 = lambda v: np.sqrt((np.einsum('cab,cb,a->', v.a() ** 2, W.a(), Wx.a()) + dq * h * ((v.a() ** 2).max((1, 2)) * ht).sum()) * (1 + 1e-9))
        qt = lambda v: dl * (nt - 1) ** 2 * lt * v.a().max(2) * ht[:, None]                                       # (cell, x): error of the Gauss sum in t over the cell
        for j, (f1, f2) in enumerate(F):
            fx, fy = (f1 * C - f2 * S) * E, (f1 * S + f2 * C) * E; G = X + 1; rw = np.hypot(l2(fx * G), l2(fy * G))
            I0 = fx * w3; mean = B(I0.m.sum((0, 2)), (I0.r.sum((0, 2)) + qt(fx).sum(0)) * (1 + 1e-12) + abs(I0.m).sum((0, 2)).astype(float) * UL * (I0.m.size)) * pin
            mn = np.sqrt(h * ((mean.a() ** 2 * Wx.a()).sum() + dl * (2 * nx - 2) ** 2 * lx ** 2 * (mean.a() ** 2).max() * h) * (1 + 1e-9)) * np.sqrt(s.bx[e + 1]) * np.sqrt(2 * np.pi)
            g = []
            for q, f in enumerate((fx - B(mean.m[None, :, None], mean.r[None, :, None]), fy)):
                c0 = (f * w3); c0 = B(c0.m.sum(2), (c0.r.sum(2) + qt(f)) * (1 + 1e-12) + abs(c0.m).sum(2).astype(float) * UL * nt); m = np.cumsum(c0.m, 0) - c0.m; rr = (np.cumsum(c0.r, 0) + np.cumsum(abs(c0.m).astype(float), 0) * 2 * len(ht) * UL) * (1 + 1e-12)
                v = B(m[:, :, None], rr[:, :, None] + (lt * (et + dl) * f.a().max(2) * ht[:, None])[:, :, None] * (1 + 1e-12)) + dot(f.re(-1, nt), Ch.T(1, 0)).re(*f.m.shape) * B(hh.m[:, None, None], hh.r[:, None, None]) * LD(.5)
                if q: c1 = v * w3; c1 = B(c1.m.sum((0, 2)), (c1.r.sum((0, 2)) + dl * lt * (f.a().max(2) * ht[:, None] ** 2).sum(0)) * (1 + 1e-12) + abs(c1.m).sum((0, 2)).astype(float) * UL * c1.m.size) * pin; v = v - B(c1.m[None, :, None], c1.r[None, :, None])
                g.append(l2(v))
            t = tau * np.sqrt(np.pi * h) * 40 * nt; out.append((2 * np.sqrt(2) * (rw + t), mn + t * np.sqrt(2 * np.pi * s.bx[e + 1]), np.sqrt(2) * (np.hypot(*g) + t)))
        return np.array(out)
class Iv:
    """double intervals, outward by 4 ulp at each step"""
    def __init__(s, a, b=None): s.a = np.asarray(a, float); s.b = s.a if b is None else np.asarray(b, float)
    @staticmethod
    def o(a, b): return Iv(a - abs(a) * 1e-15 - 1e-300, b + abs(b) * 1e-15 + 1e-300)
    def c(v): return v if isinstance(v, Iv) else Iv(v)
    def __add__(s, o): o = Iv.c(o); return Iv.o(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Iv(-s.b, -s.a)
    def __sub__(s, o): return s + (-Iv.c(o))
    def __rsub__(s, o): return -s + o
    def __mul__(s, o): o = Iv.c(o); v = np.broadcast_arrays(s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b); return Iv.o(np.minimum.reduce(v), np.maximum.reduce(v))
    __rmul__ = __mul__
    def inv(s): assert (s.a > 0).all(); return Iv.o(1 / s.b, 1 / s.a)
    def mono(s, f): return Iv.o(*(lambda u, v: (u - abs(u) * 2e-15, v + abs(v) * 2e-15))(f(s.a), f(s.b)))          # f increasing (library functions: 4 ulp)
    def low(s): return np.maximum(np.maximum(s.a, -s.b), 0)                                                     # lower bound of |.|
def endpoints(f,x):
    x = np.asarray(x, float)
    assert gmpy2.get_context().precision>=100
    return np.fromiter((float(f(gmpy2.mpfr(float(t)))) for t in x.ravel()),float,count=x.size).reshape(x.shape)

def inv_halfpower(x,p):
    # Only the five exponents of the interface occur here.
    if p==0: return 1.
    if p==.5: return 1/np.sqrt(x)
    if p==1: return 1/x
    if p==1.5: return 1/(x*np.sqrt(x))
    if p==2: return 1/(x*x)
    assert p==3
    return 1/(x*x*x)

def envlow(r, th, lam, up=False):
    """lower bounds of r lam G Phi_1, r lam G Phi_2 (far.env) on boxes: r, th, lam intervals, r >= R1, 0 <= th <= pi; up: upper bounds of the envelopes of w1, w2, d1w1, d2w1, d1w2, d2w2 instead"""
    from far import AL, KW, F0, R2, RE, DD, DE
    pi = Iv.o(np.pi, np.pi); t = r * lam * .5; it = t.inv()
    assert np.all(th.a >= -1e-10) and np.all(th.b <= np.pi+1e-10)
    c = Iv.o(endpoints(gmpy2.cos,th.b),endpoints(gmpy2.cos,th.a))
    sa,sb = endpoints(gmpy2.sin,th.a),endpoints(gmpy2.sin,th.b)
    sn = Iv(np.maximum(np.minimum(sa,sb)-1e-15,0),
            np.where((th.a<=pi.b/2)&(th.b>=pi.a/2),1.,np.maximum(sa,sb)+1e-15))
    h2 = Iv(np.maximum(endpoints(gmpy2.sin,th.a/2)-1e-15,0),endpoints(gmpy2.sin,th.b/2)+1e-15)
    s2 = r * h2 * h2 * 2
    ex = (-(s2 * lam * .5)).mono(lambda x: endpoints(gmpy2.exp,x))
    sq = (pi * .5 * it).mono(np.sqrt); e = it * .125
    # e^t K0(t) = sqrt(pi/2t)(1 - 1/(8t) + 9/(128 t^2) - ...), e^t K1(t) = sqrt(pi/2t)(1 + 3/(8t) - 15/(128 t^2) + ...): error below the first term left out
    K0 = sq * (1 - e + Iv(0, 1) * it * it * (9 / 128)) * ex; K1 = sq * (1 + e * 3 - Iv(0, 1) * it * it * (15 / 128)) * ex; D = K1 - it; f = (pi * 4).inv(); h = lam * .5 * f
    E11 = f * (-K0 - c * D); E21 = f * sn * D; a = h * (K0 * sn * sn + (1 - c * c * 2) * D * it); b = h * (K1 * sn + c * sn * (K0 + D * it * 2)); cc = h * (-(K1 * sn) + c * sn * (K0 + D * it * 2)); d = h * (-(K0 * sn * sn) + (1 - sn * sn * 2) * D * it)
    A, Bb = (.5, 1, 1.5, 1, 1.5), (.5, 0, .5, 1, .5)
    if up: e = [(1.1 * F0 ** 2 * KW[k] * r.a ** -.5 * (1 + r.a) ** -A[k] * (1 + lam.a * np.maximum(s2.a, 0)) ** -Bb[k] + DD[k] * r.a ** -float(DE[k])) * (1 + 1e-12) for k in range(5)]; return [F0 * np.maximum(abs(v.a), abs(v.b)) * (1 + 1e-14) + e[k] for v, k in ((E11, 0), (E21, 1), (a, 2), (b, 3), (cc, 2), (d, 4))]
    R = r.b; W = [inv_halfpower(1+R,A[k])*inv_halfpower(1+lam.b*s2.b,Bb[k])*(1-1e-13) for k in range(5)]; o = [AL[k] * W[k] for k in range(5)]; e = [1.1 * F0 ** 2 * KW[k] / np.sqrt(R) * W[k] + DD[k] * inv_halfpower(R,DE[k]) for k in range(5)]
    h = [F0 * v.low() + e[k] for v, k in ((E11, 0), (E21, 1), (a, 2), (b, 3), (cc, 2), (d, 4))]; g = lam.a * r.a * np.maximum(1, np.minimum(r.a, RE) / R2) * (1 - 1e-12)
    return g * (h[0] * o[2] + h[1] * o[3] + h[2] * o[0] + h[3] * o[1]), g * (h[0] * o[2] + h[1] * o[4] + h[4] * o[0] + h[5] * o[1])
def rho(S, R1=1600., tmax=.025, say=True):
    """rho, rho_w bounds on |lam - lam_c| <= tmax"""
    K = len(S.C) - 1; w2 = np.zeros(2 * K + 2); g2 = w2.copy(); mn = w2.copy(); e = 0; t0 = time.time()
    while np.exp(S.bx[e]) < R1:
        o = S.near(e); w2 += o[:, 0] ** 2; mn += o[:, 1]; g2 += o[:, 2] ** 2
        if say and e % 10 == 0: print('  r %.3g  nodes %d x %d, cells %d, tail %.0e: ' % (np.exp(S.bx[e]), *S.info), ' '.join('%.1e/%.1e/%.1e' % tuple(q) for q in o), ' %.0f s' % (time.time() - t0), flush=True)
        e += 1
    t = tmax ** np.arange(2 * K + 2); return np.sqrt((t * mn).sum() ** 2 + (t * np.sqrt(g2)).sum() ** 2) * (1 + 1e-9), (t * np.sqrt(w2)).sum() * (1 + 1e-9), mn, np.sqrt(g2), np.sqrt(w2)
def far_sup(S, tmax=.025, R1=1600., RE=5e6, say=True, els=None):
    """m (R1 <= r <= RE) and m_e (RE < r < e^L): sup of |f_i| / (lam G Phi_i) over every cell, |lam - lam_c| <= tmax"""
    m = [0., 0.]; e = 0; t0 = time.time(); lam = Iv(S.lc - tmax, S.lc + tmax)
    while np.exp(S.bx[e + 1]) <= R1: e += 1
    for e in (range(e, len(S.bx) - 1) if els is None else els):
        (x, wx, h), (T, wt, ht), (E, X, Sn, C), P, (sup, rx, rt), (dx, dt) = S.element(e); F = S.orders(P); tail = S.tail(S.bx[e], S.bx[e + 1], sup, rx, rt) * (float(len(x)) * len(wt.m)) ** 2 * 1.01; Lx, Lt = legen(len(x))[0], legen(len(wt.m))[0]; (lx, ex), (lt, et) = leb(len(x)), leb(len(wt.m)); v = 0.
        for j, (f1, f2) in enumerate(F):
            # sup of a polynomial from its values (balls) at the nodes: the Legendre sum of the interpolant of the midpoints, plus (Lebesgue constants) the radii and the transfer error
            fs = (f1 * C - f2 * Sn, f1 * Sn + f2 * C); v = v + tmax ** j * np.array([(supcheb(dot(dot(Lx, B(f.m)), Lt.T(1, 0))) + lx * lt * (f.r.max((1, 2)) + (ex + et + ex * et) * abs(f.m).astype(float).max((1, 2)))) * (1 + 1e-9) + tail for f in fs])
        t = np.concatenate([[0], np.cumsum(ht)]); t = np.stack([np.maximum(t[:-1] - 1e-13, 0), np.minimum(t[1:] + 1e-13, np.pi)]); r = Iv(np.exp(S.bx[e]) * (1 - 1e-14), np.exp(S.bx[e + 1]) * (1 + 1e-14)); p = envlow(r, Iv(*t), lam); q = [(v[i] / p[i]) for i in (0, 1)]; k = int(r.b > RE * (1 + 1e-9)); m[k] = max(m[k], max(u.max() for u in q))
        if say: print('  r %.3g  nodes %d x %d, cells %d, tail %.0e: f1 %.1e f2 %.1e  at th/d %.2f  %.0f s' % (r.b, len(x), len(wt.m), len(ht), (tail / p[0]).max(), q[0].max(), q[1].max(), t[0][q[0].argmax()] * np.sqrt(S.lc / 2 * r.b), time.time() - t0), flush=True)
    return m
def store(nw, out, lam=23.465):
    """from a flow.py / ser.py result to the exact format"""
    import flow
    z = np.load(nw); par = eval(str(z['par']))
    if 'cs' in z: lam = float(z['lamc']); import ser; assert ser.digest(z['cs'], lam, par) == str(z['sha256']), 'hash'
    s = flow.Flow(lam=lam, **par); C = z['cs'] if 'cs' in z else z['C'] if 'C' in z else z['c'][None]; n = int(np.ceil(np.pi / par.get('h0', .3))); ms = []
    for t in s.ms: v = t * n / np.pi; w = np.round(v * 2 ** 40) / 2 ** 40; assert abs(v - w).max() < 1e-12 * n; ms.append(w)
    np.savez(out, p=s.p, lam=lam, nth=n, bx=s.bx, C=C, lev=np.array(s.lev), nm=len(ms), **{'m%d' % k: v for k, v in enumerate(ms)}); return s
if __name__ == '__main__':
    S = Stored(sys.argv[1])
    if 'control' in sys.argv[2:]: S.C = S.C.copy(); S.C[0] = S.C[0] * (1 + 1e-6); S.u = [S.unfold(c) for c in S.C]; print('CONTROL: order-0 coefficients x (1 + 1e-6); the targets must fail')
    R = rho(S); print('rho <= %.3e   rho_w <= %.3e' % R[:2]); print('by order: mean', R[2], 'g', R[3], 'w', R[4]); print('m <= %.3e   m_e <= %.3e' % tuple(far_sup(S)))
