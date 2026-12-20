# The base flow (stored splines, the format read by oscillation/tools/resid.py, class Stored) for the two engines: floats (cert.py), balls and derivative sups (rig.py).
#   stream function of w0 (flow at rest far away subtracted): psi0 = -(1 + 2 xi) e^-xi sin th + sum_k tau^k s_k(xi, th), |tau| <= tmax;  th = pi t / nth
import sys, os, hashlib, numpy as np
from scipy.interpolate import BSpline
LD = np.longdouble; H = os.path.dirname(os.path.abspath(__file__)); FILE = os.path.join(H, 'flow.npz')      # the same array as linear/data/st_g12b.npz, pinned by its hash
PIN = '52147b7246940a77dd4c26eb6566efb11202a08056f83eb929c4eef7175fe2c3'
class Flow:
    def __init__(s, f=FILE):
        z = np.load(f, allow_pickle=False); s.file = f; s.hash = hashlib.sha256(open(f, 'rb').read()).hexdigest(); assert f != FILE or s.hash == PIN, 'data/st_g12b.npz is not the pinned flow'; s.p = p = int(z['p']); s.lam = float(z['lam']); s.nth = int(z['nth']); s.bx = z['bx'].astype(float); s.lev = z['lev'].astype(int); s.ms = [z['m%d' % k].astype(float) for k in range(int(z['nm']))]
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
