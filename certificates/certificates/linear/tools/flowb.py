# Degree-12 packed stream and Bernoulli coefficients, Section 3. Pass the shared archive explicitly.
#   stream function of w0 (flow at rest far away subtracted): psi0 = -(1 + 2 xi) e^-xi sin th + sum_k tau^k s_k(xi, th), |tau| <= tmax;  th = pi t / nth
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, os, hashlib, numpy as np
from scipy.interpolate import BSpline
LD = np.longdouble; H = os.path.dirname(os.path.abspath(__file__)); FILE = os.path.join(H, '../data/st_g12b.npz')  # Default reference archive relative to linear/tools.
PIN = '52147b7246940a77dd4c26eb6566efb11202a08056f83eb929c4eef7175fe2c3'
class Flow:
    def __init__(s, f=FILE):
        z = np.load(f, allow_pickle=False); s.file = f; s.hash = hashlib.sha256(open(f, 'rb').read()).hexdigest(); assert f != FILE or s.hash == PIN, 'data/st_g12b.npz is not the pinned flow'; s.p = p = int(z['p']); s.lam = float(z['lam']); s.nth = int(z['nth']); s.bx = z['bx'].astype(float); s.lev = z['lev'].astype(int); s.ms = [z['m%d' % k].astype(float) for k in range(int(z['nm']))]
        assert np.array_equal(z['bx'],s.bx) and np.array_equal(z['lev'],s.lev)
        assert all(np.array_equal(z['m%d'%i],m) for i,m in enumerate(s.ms))
        assert s.bx[0] == 0 and (np.diff(s.bx) > 0).all(); s.nx = len(s.bx) - 1 + p; s.tx = np.r_[[s.bx[0]] * p, s.bx, [s.bx[-1]] * p]; s.K = []; s.N = []
        for t in s.ms:
            n = len(t) - 1; assert t[0] == 0 and t[-1] == s.nth and (np.diff(t) > 0).all(); K = np.r_[-t[p:0:-1], t, 2 * s.nth - t[n - 1:n - 1 - p:-1]]; assert (2 * s.nth - (2 * s.nth - t[n - 1:n - 1 - p:-1]) == t[n - 1:n - 1 - p:-1]).all(); s.K.append(K); s.N.append(len(K) - p - 1)
        assert z['C'].dtype in (np.dtype(float),np.dtype(LD)) and np.isfinite(z['C']).all()
        assert len(s.lev) == s.nx and s.lev.min() >= 0 and s.lev.max() < len(s.ms)
        s.u = [s.unfold(c.astype(LD)) for c in z['C']]; s.f = {}                                  # orders k: list over i of the coefficients of psi
    def unfold(s, c):
        o = 0; out = []; p = s.p
        for i in range(s.nx):
            N = s.N[s.lev[i]]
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
                if sg < 0: out.append(v)
        return out
    def grid(s, x, th, orders, k=0):                                 # floats: {(m, l): d_xi^m d_th^l s_k}
        t = np.asarray(th) * s.nth / np.pi; L = {l for _, l in orders}; A = {l: np.zeros((s.nx, len(t))) for l in L}
        for i in range(s.nx):
            for l in L:
                if (k, i, l) not in s.f: f = BSpline(s.K[s.lev[i]], s.u[k][i], s.p); s.f[k, i, l] = f.derivative(l) if l else f
                A[l][i] = s.f[k, i, l](np.clip(t, 0, s.nth)) * (s.nth / np.pi)**l
        I = np.eye(s.nx); return {(m, l): BSpline(s.tx, I, s.p)(x, m) @ A[l] for m, l in orders}
    def derivs(s, x, th, tau=0.):                                    # as cells.derivs: psi0 and its derivatives up to order 2
        O = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]; x = np.asarray(x, float); g = [s.grid(x, th, O, k) for k in range(len(s.u))]; e = np.exp(-x)[:, None]; y = x[:, None]; S, C = np.sin(th), np.cos(th); E = {(0, 0): -(1 + 2 * y) * e * S, (1, 0): (2 * y - 1) * e * S, (0, 1): -(1 + 2 * y) * e * C, (2, 0): (3 - 2 * y) * e * S, (1, 1): (2 * y - 1) * e * C, (0, 2): (1 + 2 * y) * e * S}
        return tuple(E[o] + sum(tau**k * g[k][o] for k in range(len(g))) for o in O)
    # ---- rigorous part
    ORD = [(m, l) for m in range(12) for l in range(12) if m + l <= 13 and max(m, l) >= 7] + [(1, 0), (0, 1)]      # p = 12: derivatives up to order 11 are continuous
    def rows(s, tn, nd, k=0, ii=None, slack=1e-15):
        """balls (nd, nx, *tn.shape): d_th^l of the coefficient functions of s_k at the nodes tn (cells x nodes) of t; ii: only these functions (the rest 0); slack 0: every node ball inside its knot interval"""
        import ball as b; pi_ = b.ld(s.nth) * b.PI.inv(); m = np.zeros((nd, s.nx) + tn.shape, LD); r = np.zeros(m.shape); sc = [b.B(LD(1))]
        for l in range(1, nd): sc.append(sc[-1] * pi_)
        if slack:
            # Exact samples, including knot endpoints. Either adjacent
            # piece has the same derivatives through order p-1.
            assert np.all(tn.m == tn.m.astype(float)) and nd <= s.p
            lo = hi = tn.m.astype(float)
            slack = 0
        else:
            lo, hi = tn.lo(), tn.hi()
        sel = np.arange(s.nx) if ii is None else np.asarray(ii)
        for q in np.unique(s.lev[sel]):
            K = s.K[q]; j = np.searchsorted(K, tn.m.ravel().astype(float)) - 1; j = np.clip(j, s.p, s.N[q] - 1); assert (K[j] <= lo.ravel() + slack).all() and (hi.ravel() <= K[j + 1] + slack).all()
            Q = b.basis(K, s.p, j, tn.re(-1, 1), nd)
            idx = sel[s.lev[sel] == q]
            c = np.stack([s.u[k][i] for i in idx], axis=1)
            c = b.B(c[j[:, None] - s.p + np.arange(s.p + 1)])
            for l in range(nd):
                v = (Q[l] @ c).re(-1,len(idx)).T.re(len(idx),*tn.shape) * sc[l]
                m[l,idx],r[l,idx] = v.m,v.r
        return b.B(m, r)
    def sups(s, k=0):
        """(theta pieces, {(m, l): array (elements, pieces) of upper bounds of |d_xi^m d_th^l s_k|}): control coefficients in xi of the m-th derivative (convex hull), each a polynomial of degree p on a piece, at the 25 extremal Chebyshev points: factor 1/cos(p pi/48)"""
        import ball as b; fn = os.path.join(H, '../runs/sup2_%s_%d.npz' % (s.hash[:16], k)); u = np.unique(np.concatenate(s.ms))
        if os.path.exists(fn): z = np.load(fn); return u, {tuple(map(int, n.split('_'))): z[n] for n in z.files}
        c = (1 - np.cos(np.pi * np.arange(25) / 24)) / 2; c[0], c[-1] = 0, 1; tn = b.B(u[:-1, None] + np.diff(u)[:, None] * c); tn = b.B(np.clip(tn.m, u[:-1, None], u[1:, None]), 1e-15 * np.diff(u)[:, None]); A = s.rows(tn, 12, k); out = {}; f = 1 / np.cos(s.p * np.pi / 48) * 1.0001 * (1 + 1e-9)      # points within 1e-15 of the cell length of the extremal ones: 1.0001
        for l in range(12):
            D = A[l]; K = np.asarray(s.tx, LD)
            for m in range(12):
                if (m, l) in s.ORD:
                    a = D.a().max(-1); out[m, l] = np.stack([a[e:e + s.p + 1 - m].max(0) for e in range(len(s.bx) - 1)]) * f      # coefficients of the m-th derivative alive on element e: e .. e + p - m
                d = s.p - m; i = np.arange(D.shape[0] - 1); w = (b.B(K[i + m + d + 1]) - b.B(K[i + m + 1])).inv() * LD(d); D = (D[1:] - D[:-1]) * w[:, None, None]
        np.savez(fn, **{'%d_%d' % o: v for o, v in out.items()}); return u, out
