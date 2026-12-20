# Steady flow past the disc to high precision on 1 < r < e^L (least squares, splines of degree p), closed form of far.py beyond.  NUMERICAL solver; its output is the explicit base flow.
# Psi = (e^x - (1 + 2x) e^-x) sin th + s,  s = sum_i B_i(x) sum_m c_im N^(i)_m(th): every xi-function has its own (nested, dyadic) theta mesh, fine near the wake axis as 1/sqrt(kappa r).
# q = p + lam |u|^2/2 - lam/2 likewise (even).   r f_r = q_x - lam Z Psi_x - Z_th,  r f_th = q_th - lam Z Psi_th + Z_x,  Z = e^-2x (Psi_xx + Psi_thth).
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time, hashlib, numpy as np, scipy.sparse as sp, scipy.linalg as sl
from scipy.interpolate import BSpline
sys.path.insert(0, 'tools'); import far

def theta_mesh(delta, h0, cw, gam, tv=0., eb=None, b0=2.):
    """dyadic bisection of [0, pi]: cell [a, b] is kept if b - a <= min(h0, cw delta + gam (a - tv)_+);  tv(r): edge of the vortical region;
    (Flow, cg = (r0, a): cw min(1, (r/r0)^-a) for the function at r: refines only far out, nested in the mesh of cw)
    eb: cw eb in place of cw on cells meeting the wake-edge band b0 delta < theta < tv (Flow: only for functions reaching r >= ebr)"""
    n = int(np.ceil(np.pi / h0)); out = [0.]; st = [(np.pi * (k), np.pi * (k + 1), n) for k in range(n)][::-1]
    while st:
        a, b, d = st.pop()
        cc = cw * eb if eb and b / d > b0 * delta and a / d < tv else cw
        if (b - a) / d > min(h0, cc * delta + gam * max(0, a / d - tv)) * (1 + 1e-12): m = (a + b) / 2; st += [(m, b, d), (a, m, d)]
        else: out.append(b / d)
    return np.array(out)

def edge(r):
    """angle beyond which the vorticity is below about 1e-9 of its maximum at radius r"""
    return min(np.pi, 1.9 / np.sqrt(r) * (1 + 1 / r + 8 / r ** 2))

import os; NQ = int(os.environ.get("NQ", 4))
def basis(K, p, j, x):
    """derivatives 0..3 of the p+1 B-splines on the cells j at x (cells x nodes) in extended precision; resid.basis is the ball version"""
    K = np.asarray(K, np.longdouble); out = []; f = lambda N, i, d: N / (K[i + d] - K[i])[:, None]
    for nu in range(4):
        N = [np.ones(x.shape, np.longdouble)]
        for d in range(1, p + 1):
            g = [f(N[k], j - d + 1 + k, d) for k in range(d)]; i = lambda k: K[j - d + k][:, None]
            N = [d * ((g[k - 1] if k else 0) - (g[k] if k < d else 0)) if d > p - nu else (g[k - 1] * (x - i(k)) if k else 0) + (g[k] * (i(k + d + 1) - x) if k < d else 0) for k in range(d + 1)]
        out.append(np.stack(N, 2))
    return out

class Flow:
    def __init__(s, p=10, lam=23.465, hx=.05, hf=.3, hr=.1, h0=.3, cw=.3, gam=.35, L=np.log(2e7), pe=None, xc=2., mono=False, eb=None, eb0=3., ebr=1e5, xb=None, cg=None, cut=None, regrid=None):
        s.p, s.lam, s.L = p, lam, L; b = [0.]; X = L if xb is None else xb     # xb: the mesh of [0, xb] is the one built with L = xb, then steps hf to L
        while b[-1] < X: b.append(b[-1] + min(hf, hx + hr * max(0, b[-1] - xc)))
        s.tc = {}; s.bx = np.array(b) * X / b[-1]; s.bx[-1] = X
        if xb is not None: k = int(np.ceil((L - X) / hf - 1e-9)); s.bx = np.r_[s.bx, X + (L - X) * np.arange(1, k + 1) / k]
        s.bx[-1] = L; s.tx = np.r_[[0.] * p, s.bx, [L] * p]; s.nx = len(s.tx) - p - 1; s.par = dict(p=p, hx=hx, hf=hf, hr=hr, h0=h0, cw=cw, gam=gam, L=L, **({} if pe is None else dict(pe=pe, xc=xc)), **(dict(mono=True) if mono else {}), **(dict(eb=eb, eb0=eb0, ebr=ebr) if eb else {}), **({} if xb is None else dict(xb=xb)), **({} if cg is None else dict(cg=tuple(cg))))
        if regrid:
            left, old, new = regrid
            assert p+1 < left < old < new and cut == new
            s.par['regrid'] = tuple(regrid)
            s.bx = np.r_[s.bx[:left], np.linspace(s.bx[left],s.bx[old],new-left+1), s.bx[old+1:]]
            s.tx = np.r_[[0.] * p, s.bx, [L] * p]
            s.nx = len(s.tx) - p - 1
        s.ms = []; s.lev = []; key = {}
        for i in range(s.nx):
            r = np.exp(s.tx[min(i + p + 1, len(s.tx) - 1)] * .5 + .5 * s.tx[i + (p + 1) // 2]); ra = r if pe is None else np.exp((1 - pe) * s.tx[i] + pe * s.tx[i + p + 1])
            if mono: r, ra = np.exp(s.tx[min(i + p + 1, len(s.tx) - 1)]), np.exp(s.tx[i])   # every function carries the mesh demanded anywhere on its support, so at each x all p + 1 covering functions contain mesh(x)
            t = theta_mesh(1 / np.sqrt(lam / 2 * r), h0, cw if cg is None else cw * min(1., (r / cg[0]) ** -cg[1]), gam, edge(ra), eb if r >= ebr else None, eb0); k = t.tobytes()
            if k not in key: key[k] = len(s.ms); s.ms.append(t)
            s.lev.append(key[k])
        if cut is not None:
            # Restrict the original radial mesh at an interior knot. At the
            # clamped end the new coefficients combine the p+1 active angular
            # splines. Their common refinement preserves the incoming space.
            assert p+1 < cut < len(s.bx)-1
            s.bx = s.bx[:cut+1]
            s.L = s.bx[-1]
            s.tx = np.r_[[0.] * p, s.bx, [s.L] * p]
            s.nx = cut+p
            s.par['cut'] = cut
            t = np.unique(np.concatenate([s.ms[l] for l in set(s.lev[cut-1:cut+p])]))
            s.lev = s.lev[:cut-1]+[len(s.ms)]*(p+1)
            s.ms.append(t)
        s.sp = []
        for t in s.ms:
            n = len(t) - 1; K = np.r_[-t[p:0:-1], t, 2 * np.pi - t[n - 1:n - 1 - p:-1]]; N = len(K) - p - 1; S = BSpline(K, np.eye(N), p); f = []
            for sg in (-1, 1):
                # reflection th -> -th maps B_j to B_{p + ... - j}: index j has knots K[j..j+p+1]; mirrored function exists for both ends inside the table
                F = sp.lil_matrix((N, N)); done = np.zeros(N, bool); col = 0
                for j in range(N):
                    if done[j]: continue
                    if j <= p - 1: m = p - 1 - j; 
                    elif j >= N - p: m = 2 * N - p - 1 - j
                    else: m = j
                    done[j] = done[m] = True
                    if m == j:
                        if (j <= p - 1 or j >= N - p) and sg < 0: continue
                        F[j, col] = 1
                    else: F[j, col] = 1; F[m, col] = sg
                    col += 1
                f.append(F[:, :col].tocsr())
            s.sp.append((K, N, S, f))
        # offsets: for each i: psi block then q block (folded)
        o = 0; s.off = []
        for i in range(s.nx):
            n0, n1 = s.sp[s.lev[i]][3][0].shape[1], s.sp[s.lev[i]][3][1].shape[1]; a = o; o += n0 if i >= 2 else 0; s.off.append((a, o, o + n1)); o += n1
        s.n = o; s.c = np.zeros(o + 5); s.ng = 5     # globals: F, (unused F^2 via Newton), c1, c2, q0
        s.gi = dict(F=0, c1=1, c2=2, q0=3, z=4)
        s.bw = max(s.off[min(i + p, s.nx - 1)][2] - s.off[i][0] for i in range(s.nx))
    def unfold(s, c):
        out = []
        for i in range(s.nx):
            F = s.sp[s.lev[i]][3]; a, b, d = s.off[i]; out.append((F[0] @ c[a:b] if i >= 2 else np.zeros(F[0].shape[0]), F[1] @ c[b:d]))
        return out
    def tables(s, e, gx, gt):
        """element e in xi, points gx, gt in (-1, 1) per cell: xi nodes, theta nodes (cells x nt), B[k][a, i], N[l][i, c, b, m], idx[i][c, m]"""
        p = s.p; a, b = s.bx[e], s.bx[e + 1]; x = (a + b) / 2 + (b - a) / 2 * gx; I = np.arange(e, e + p + 1); SB = BSpline(s.tx, np.eye(s.nx), p); B = [(SB(x, nu=k) if k else SB(x))[:, I] for k in range(4)]
        ls = tuple(sorted({s.lev[i] for i in I})); hit = s.tc.setdefault((ls, gt.tobytes()), {}); t = np.unique(np.concatenate([s.ms[l] for l in ls])); th = ((t[1:] + t[:-1]) / 2)[:, None] + ((t[1:] - t[:-1]) / 2)[:, None] * gt; nc = len(t) - 1; mid = (t[1:] + t[:-1]) / 2; N = np.zeros((4, p + 1, nc, len(gt), p + 1)); idx = np.zeros((p + 1, nc, p + 1), int); last = None
        for k, i in enumerate(I):
            if k and s.lev[i] == s.lev[I[k - 1]]: N[:, k] = N[:, k - 1]; idx[k] = idx[k - 1]; continue
            if s.lev[i] in hit: N[:, k], idx[k] = hit[s.lev[i]]; continue
            K, n, S, f = s.sp[s.lev[i]]; j = np.searchsorted(K, mid) - 1; ix = j[:, None] - p + np.arange(p + 1); idx[k] = ix
            for l in range(4):
                V = (S(th.ravel(), nu=l) if l else S(th.ravel())).reshape(nc, len(gt), n); N[l, k] = np.take_along_axis(V, ix[:, None, :], 2)
            hit[s.lev[i]] = (N[:, k].copy(), ix)
        return I, x, th, t, B, N, idx
    def local(s, u, I, idx): return np.array([u[i][0][idx[k]] for k, i in enumerate(I)], float), np.array([u[i][1][idx[k]] for k, i in enumerate(I)], float)
    def base(s, x, th):
        """derivatives d_x^k d_th^l of the explicit part: list f[k][l] of radial factor, theta factor; and its Z"""
        E, M = np.exp(x), np.exp(-x); g = [E - (1 + 2 * x) * M, E + (2 * x - 1) * M, E + (3 - 2 * x) * M, E + (2 * x - 5) * M]; return g, (np.sin(th), np.cos(th))
    def fields(s, e, gx, gt, u, want=False):
        I, x, th, t, B, N, idx = s.tables(e, gx, gt); cp, cq = s.local(u, I, idx); D = lambda c, k, l: np.einsum('ai,icbm,icm->cab', B[k], N[l], c, optimize=True)
        g, (S, C) = s.base(x, th); g = [v[None, :, None] for v in g]; S, C = S[:, None, :], C[:, None, :]; em = np.exp(-2 * x)[None, :, None]; b3 = 4 * np.exp(-3 * x)[None, :, None]
        d = {(k, l): D(cp, k, l) for k, l in ((1, 0), (0, 1), (2, 0), (0, 2), (2, 1), (0, 3), (3, 0), (1, 2))}
        Z = em * (d[2, 0] + d[0, 2]) + b3 * S; Zx = em * (d[3, 0] + d[1, 2] - 2 * (d[2, 0] + d[0, 2])) - 3 * b3 * S; Zt = em * (d[2, 1] + d[0, 3]) + b3 * C; Px = d[1, 0] + g[1] * S; Pt = d[0, 1] + g[0] * C
        f1 = D(cq, 1, 0) - s.lam * Z * Px - Zt; f2 = D(cq, 0, 1) - s.lam * Z * Pt + Zx
        if u[0][1].dtype == np.longdouble: f1, f2 = s.res(s.lparts(e, gx, gt, [u]))
        return (I, x, th, t, B, N, idx, em), (Z, Zx, Zt, Px, Pt, f1, f2)
    def lparts(s, e, gx, gt, U):
        """Z, Z_x, Z_t, Psi_x, Psi_t, q_x, q_t in extended precision for each coefficient vector of U (unfolded; the explicit part belongs to the first)"""
        LD = np.longdouble; p = s.p; pi = LD('3.14159265358979323846264338327950288'); n = int(np.ceil(np.pi / s.par['h0'])); I = np.arange(e, e + p + 1); a, b = LD(s.bx[e]), LD(s.bx[e + 1]); x = (a + b) / 2 + (b - a) / 2 * LD(1) * gx; ex = lambda K: np.round(K * n / np.pi * 2 ** 30).astype(LD) / 2 ** 30
        t = np.unique(np.concatenate([ex(s.ms[l]) for l in {s.lev[i] for i in I}])); mid = (t[1:] + t[:-1]) / 2; T = mid[:, None] + (np.diff(t) / 2)[:, None] * gt; B = [v[0] for v in basis(s.tx, p, np.array([e + p]), x[None])]; tab = {}; hit = s.tc.setdefault((tuple(sorted({s.lev[i] for i in I})), gt.tobytes(), 'l'), {})
        for l in {s.lev[i] for i in I}:
            if l not in hit: K = ex(s.sp[l][0]); j = np.searchsorted(K, mid) - 1; hit[l] = (j[:, None] - p + np.arange(p + 1), [v * (n / pi) ** k for k, v in enumerate(basis(K, p, j, T))])
            tab[l] = hit[l]
        g, (S, C) = s.base(x, T * pi / n); g = [v[None, :, None] for v in g]; S, C = S[:, None, :], C[:, None, :]; em = np.exp(-2 * x)[None, :, None]; b3 = 4 * np.exp(-3 * x)[None, :, None]; out = []
        for k, u in enumerate(U):
            A = [[np.stack([np.einsum('cbm,cm->cb', tab[s.lev[i]][1][l], u[i][q].astype(LD)[tab[s.lev[i]][0]]) for i in I]) for l in range(4 if q == 0 else 2)] for q in (0, 1)]; D = lambda q, i, l: np.einsum('ai,icb->cab', B[i], A[q][l]); o = float(k == 0)
            d = {m: D(0, *m) for m in ((1, 0), (0, 1), (2, 0), (0, 2), (2, 1), (0, 3), (3, 0), (1, 2))}; l = d[2, 0] + d[0, 2]
            out.append((em * l + o * b3 * S, em * (d[3, 0] + d[1, 2] - 2 * l) - o * 3 * b3 * S, em * (d[2, 1] + d[0, 3]) + o * b3 * C, d[1, 0] + o * g[1] * S, d[0, 1] + o * g[0] * C, D(1, 1, 0), D(1, 0, 1)))
        return out
    def res(s, P, k=0):
        """order k in tau of r f_r, r f_th from the parts of the orders < len(P)"""
        f = [0., 0.]; n = len(P)
        if k < n: Z, Zx, Zt, _, _, qx, qt = P[k]; f = [qx - Zt, qt + Zx]
        for m, l in ((k, s.lam), (k - 1, 1.)):
            for i in range(max(0, m - n + 1), min(m, n - 1) + 1):
                for a in (0, 1): f[a] = f[a] - l * P[i][0] * P[m - i][3 + a]
        return [np.asarray(v, float) for v in f]
    def weights(s, x, th, t, wx, wt, hx):
        """row weights (sqrt of quadrature times norm weight) for r f_r, r f_th"""
        r = np.exp(x)[None, :, None]; q = np.sqrt((wx * hx / 2)[None, :, None] * (wt[None, :] * np.diff(t)[:, None] / 2)[:, None, :])
        if np.exp(x[0]) < far.R1: W = q * r * (1 + np.log(r)) / 1e-9; return W, W
        p1, p2, _, G = far.env(r, th[:, None, :]); P = G * 1e-8 * np.where(r < far.RE, 1, getattr(s, 'wo', 20 if 'pe' in s.par else 200)); q = q / np.sqrt(np.diff(t)[:, None, None] * 1.)
        wb = getattr(s, 'wb', None)      # (lo, hi, factor): rows with lo <= theta/delta <= hi, r < R_e weighted by factor (wake edge)
        if wb: z = th[:, None, :] * np.sqrt(s.lam / 2 * r); q = q * np.where((z >= wb[0]) & (z <= wb[1]) & (r < far.RE), wb[2], 1.)
        a = np.abs(np.cos(th))[:, None, :]; b = np.abs(np.sin(th))[:, None, :]; return q / (r * P * (a * p1 + b * p2)), q / (r * P * (b * p1 + a * p2))
    def rows(s, e, gx, gt, wx, wt, u):
        """weighted Jacobian (cells x rows x local unknowns), residual and unfolded indices on element e"""
        p = s.p; nq = len(gx)
        (I, x, th, t, B, N, idx, em), (Z, Zx, Zt, Px, Pt, f1, f2) = s.fields(e, gx, gt, u); w1, w2 = s.weights(x, th, t, wx, wt, s.bx[e + 1] - s.bx[e]); R = np.concatenate([(w1 * f1).reshape(len(th), -1), (w2 * f2).reshape(len(th), -1)], 1)
        nc = len(th); sh = (nc, nq, len(gt), (p + 1) ** 2); T = lambda k, l: np.einsum('ai,icbm->cabim', B[k], N[l]).reshape(sh); d10, d01, d20, d02 = T(1, 0), T(0, 1), T(2, 0), T(0, 2); L2 = d20 + d02; X = lambda v: v[..., None]; em = X(em)
        dZ = em * L2; a1 = np.concatenate([-s.lam * (dZ * X(Px) + X(Z) * d10) - em * (T(2, 1) + T(0, 3)), d10], 3) * X(w1); a2 = np.concatenate([-s.lam * (dZ * X(Pt) + X(Z) * d01) + em * (T(3, 0) + T(1, 2) - 2 * L2), d01], 3) * X(w2)
        Jc = np.concatenate([a1.reshape(nc, nq * len(gt), -1), a2.reshape(nc, nq * len(gt), -1)], 1)
        # unfolded local layout: for each i: psi (N_i), q (N_i)
        of = np.cumsum([0] + [2 * s.sp[s.lev[i]][1] for i in I]); ip = np.concatenate([of[k] + idx[k] for k in range(p + 1)], 1); iq = np.concatenate([of[k] + s.sp[s.lev[i]][1] + idx[k] for k, i in enumerate(I)], 1); ig = np.concatenate([ip, iq], 1)
        return I, ig, Jc, R
    def system(s, c, grad=True, nq=None, wbc=1e9):
        p = s.p; nq = nq or p + 2; gx, wx = np.polynomial.legendre.leggauss(nq); gt, wt = gx, wx; u = s.unfold(c); n = s.n + s.ng; bw = s.bw; A = np.zeros((bw, s.n), order='F') if grad else None; Bg = np.zeros((s.n, s.ng)); Gg = np.zeros((s.ng, s.ng)); g = np.zeros(n); J = []
        for e in range(len(s.bx) - 1):
            I, ig, Jc, R = s.rows(e, gx, gt, wx, wt, u); J.append((R ** 2).sum()); rhs = np.einsum('cr,crk->ck', R, Jc); nc = len(Jc); of = np.cumsum([0] + [2 * s.sp[s.lev[i]][1] for i in I])
            Fo = s.fold(I); r0 = np.zeros(of[-1])
            if grad:
                H = np.matmul(Jc.transpose(0, 2, 1), Jc); M = np.zeros((of[-1],) * 2)
                for k in range(nc): M[np.ix_(ig[k], ig[k])] += H[k]
                M = Fo.T @ (Fo.T @ M).T; a0 = s.off[I[0]][0]; m = M.shape[0]
                for j in range(m): A[:m - j, a0 + j] += M[j:, j]
            for k in range(nc): r0[ig[k]] += rhs[k]
            a0 = s.off[I[0]][0]; v = Fo.T @ r0; g[a0:a0 + len(v)] += v
        J.append(s.outer(c, u, A, Bg, Gg, g, wbc)); return A, Bg, Gg, g, np.array(J)
    def ow(s, r, th, wt, w):
        """weights of the four conditions at xi = L: a mismatch counts as the residual it causes, in units of 1e-15 w lam G Phi"""
        p1, p2, _, G = far.env(r, th, s.lam); C, S = abs(np.cos(th)), abs(np.sin(th)); W = w * 1e-3 * np.sqrt(wt[None, :] / 2) / (G * np.minimum(C * p1 + S * p2, S * p1 + C * p2)); l = np.minimum(1, (s.lam / 2 * r) ** -.5 + th); a = W * s.lam / r ** 2; return [a / l, a, a, W / l / r]
    def fold(s, I):
        return sp.block_diag([m for i in I for m in ((s.sp[s.lev[i]][3][0] if i >= 2 else sp.csr_matrix((s.sp[s.lev[i]][1], 0))), s.sp[s.lev[i]][3][1])], format='csr')
    def outer(s, c, u, A, Bg, Gg, g, w, rows=False):
        """rows at xi = L: s + base = closed form to second order, q = q_c"""
        p = s.p; nq = p + 2; gt, wt = np.polynomial.legendre.leggauss(nq); e = len(s.bx) - 2; I, x, th, t, B, N, idx = s.tables(e, np.array([1.]), gt); r = np.exp(s.L); nc = len(th); lam = s.lam; h = 2e-3; F, c1, c2, q0, _ = c[s.n:]
        cf = [far.closed(r * np.exp(k * h), th, lam) for k in range(-2, 3)]; v = lambda j, k: cf[k + 2][j]; parts = []
        for j in range(4): wt_x = (8 * (v(j, 1)[1] - v(j, -1)[1]) - (v(j, 2)[1] - v(j, -2)[1])) / 12 / h; parts.append((*v(j, 0), wt_x))
        co = [F, F * F, c1, c2]; dc = [np.array([1, 2 * F, 0, 0]), np.array([0, 0, 1., 0]), np.array([0, 0, 0, 1.])]; tot = lambda k, co: sum(a * P[k] for a, P in zip(co, parts)); C, S = np.cos(th), np.sin(th)
        wr, wth, pr, wtx = [tot(k, co) for k in range(4)]; wr, wth = wr / r, wth / r; qc = pr + lam * (wr * C - wth * S + (wr ** 2 + wth ** 2) / 2) + q0
        cp, cq = s.local(u, I, idx); D = lambda cc, k, l: np.einsum('i,icbm,icm->cb', B[k][0], N[l], cc); gg, _ = s.base(np.array([s.L]), th); gg = [v[0] for v in gg]; E = r
        ws = [v * k for v, k in zip(s.ow(r, th, wt, w), getattr(s, 'bcw', (1, 1, 1, 1)))]; M = 1 / r; L = s.L      # bcw: factors of the four conditions
        R = [D(cp, 0, 1) - (1 + 2 * L) * M * C - r * wr, D(cp, 1, 0) + (2 * L - 1) * M * S + r * wth, D(cp, 2, 0) + (3 - 2 * L) * M * S + wtx, D(cq, 0, 0) - qc]
        T = lambda k, l: np.einsum('i,icbm->cbim', B[k][0], N[l]).reshape(nc, nq, -1); O = np.zeros((nc, nq, (p + 1) ** 2)); Jp = [T(0, 1), T(1, 0), T(2, 0), O]; Jq = [O, O, O, T(0, 0)]; Jg = []
        dw = [[tot(k, d) for k in range(4)] for d in dc]
        for k in range(4):
            col = []
            for d in dw:
                a, b = d[0] / r, d[1] / r; col.append([-d[0], d[1], d[3], -(d[2] + lam * (a * C - b * S + wr * a + wth * b))][k])
            col.append(-np.ones_like(th) if k == 3 else 0 * th); col.append(0 * th); Jg.append(np.stack(col, 2))
        Jc = np.concatenate([np.concatenate([Jp[k], Jq[k], Jg[k]], 2) * ws[k][..., None] for k in range(4)], 1); Rr = np.concatenate([R[k] * ws[k] for k in range(4)], 1)
        of = np.cumsum([0] + [2 * s.sp[s.lev[i]][1] for i in I]); ip = np.concatenate([of[k] + idx[k] for k in range(p + 1)], 1); iq = np.concatenate([of[k] + s.sp[s.lev[i]][1] + idx[k] for k, i in enumerate(I)], 1); ig = np.concatenate([ip, iq, np.tile(of[-1] + np.arange(s.ng), (nc, 1))], 1)
        s.bc = [abs(Rr.reshape(nc, 4, nq)[:, k]).max() * 1e-6 for k in range(4)]     # relative to lam G Phi
        if rows: return Jc, Rr, ig
        Fo = sp.block_diag([s.fold(I), sp.eye(s.ng)], format='csr'); r0 = np.zeros(of[-1] + s.ng); M = np.zeros((of[-1] + s.ng,) * 2)
        for k in range(nc): M[np.ix_(ig[k], ig[k])] += Jc[k].T @ Jc[k]; r0[ig[k]] += Jc[k].T @ Rr[k]
        M = Fo.T @ (Fo.T @ M).T; v = Fo.T @ r0; a0 = s.off[I[0]][0]; m = M.shape[0] - s.ng; g[a0:] += v; Bg[a0:] += M[:m, m:]; Gg += M[m:, m:]; Gg[-1, -1] = 1; s.bc = [abs(Rr.reshape(nc, 4, nq)[:, k]).max() for k in range(4)]
        if A is not None:
            for j in range(m): A[:m - j, a0 + j] += M[j:m, j]
        return (Rr ** 2).sum()
    def fmap(s, I):
        """folded column and sign of every unfolded index of the strip of functions I (-1: dropped)"""
        F = s.fold(I).tocsr(); m = F.shape[0]; col = -np.ones(m, int); sg = np.zeros(m); nz = np.diff(F.indptr) > 0; col[nz] = F.indices; sg[nz] = F.data; return col, sg, F.shape[1]
    def sres(s, e, gx, gt, wx, wt, U):
        """weighted rows of the tau^k coefficients (k < len(U)) of the residual of sum_k U[k] tau^k at lam = s.lam + tau (exact: the residual is bilinear), cells x rows x orders"""
        I, x, th, t, B, N, idx = s.tables(e, gx, gt); w1, w2 = s.weights(x, th, t, wx, wt, s.bx[e + 1] - s.bx[e]); P = s.lparts(e, gx, gt, U); nc = len(th)
        return np.stack([np.concatenate([(w1 * f1).reshape(nc, -1), (w2 * f2).reshape(nc, -1)], 1) for f1, f2 in (s.res(P, k) for k in range(len(U)))], 2)
    def sout(s, C, H=.025, M=12):
        """junction rows of the tau^k coefficients of the outer residual of sum_k C[k] tau^k at lam = s.lam + tau: Chebyshev interpolation at M points of [-H, H]"""
        lam0 = s.lam; LD = np.longdouble; tm = H * np.cos(np.pi * (2 * np.arange(M) + 1) / (2 * M)); V = np.vander(np.asarray(tm, LD) / LD(H), M, increasing=True); Ci = np.linalg.inv(V.astype(float)); out = []
        for z in tm:
            cz = sum(LD(z) ** k * C[k] for k in range(len(C))); s.lam = lam0 + z
            try: Jb, Rb, ib = s.outer(cz, s.unfold(cz), None, None, None, None, s._wbc, rows=True)
            finally: s.lam = lam0
            out.append(Rb)
        out = np.array(out); return np.stack([np.tensordot(Ci[k], out, 1) / H ** k for k in range(len(C))], -1)
    def qrstep(s, c, wbc=1e9, nq=NQ, rowf=None, gonly=False, ser=None):
        """Gauss-Newton by frontal Householder QR (elements in order of xi); keeps the factor for cheap corrections; returns step, sums of squares.
        gonly: no QR; returns J^T r of exactly these rows (unknown order of c), sums of squares: s.semi of it is a chord step with the kept factor"""
        """ser = [c_0 .. c_K] (tau coefficients, c_0 = c): rhs columns are the tau^k coefficients of the residual of the polynomial; returns the K + 1 solution columns (Newton on all orders with the Jacobian at c_0)"""
        if ser is not None: c = ser[0]; US = [s.unfold(v) for v in ser]; s._wbc = wbc
        NR = 1 if ser is None else len(ser)
        p = s.p; gx, wx = np.polynomial.legendre.leggauss(nq); gt, wt = gx, wx; u = s.unfold(c); J = []; front = np.zeros((0, NR)); ne = len(s.bx) - 1; nl = 2 * (p + 1) ** 2
        overlap = getattr(s, 'overlap', 0)
        if overlap:
            assert ser is not None and not gonly
            s.glcols = {}
        if gonly: gg = np.zeros(s.n + s.ng)
        else: s.R = []
        for e in range(ne):
            gx, wx = np.polynomial.legendre.leggauss(nq if 1 < e < ne - 2 else max(nq, p)); gt, wt = (np.polynomial.legendre.leggauss(nq) if getattr(s, "wake_end", False) else (gx, wx)); I, ig, Jc, R = (rowf or s.rows)(e, gx, gt, wx, wt, u); J.append((R ** 2).sum()); nc, nr = R.shape; col, sg, m = s.fmap(I); last = e == ne - 1; G = s.ng if last else 0
            if overlap: G = s.ng
            M = np.zeros((nc * nr, m + G + NR), order='F'); ci = col[ig]; si = sg[ig]
            if ser is None: M[:, -1] = R.ravel()
            else: Rs = s.sres(e, gx, gt, wx, wt, US); assert abs(Rs[..., 0] - R).max() <= 1e-12 * abs(R).max() + 1e-300; M[:, -NR:] = Rs.reshape(-1, NR)
            for k in range(nc):
                ok = ci[k] >= 0; cc = ci[k][ok]; rr = slice(k * nr, (k + 1) * nr); V = Jc[k][:, ok] * si[k][ok]
                if len(np.unique(cc)) == len(cc): M[rr, cc] = V
                else: np.add.at(M, (np.arange(k * nr, (k + 1) * nr)[:, None], cc[None, :]), V)
            if overlap and e >= ne-overlap:
                L = s.collar(e, ser, US, m, col, sg)
                J.append((L[:, -NR]**2).sum())
                if last: M = np.concatenate([L, M])
            if last:
                Jb, Rb, ib = s.outer(c, u, None, None, None, None, wbc, rows=True); J.append((Rb ** 2).sum()); B = np.zeros((Jb.shape[0] * Jb.shape[1] + 2, m + G + NR)); q = Jb.shape[1]
                if ser is not None: bc = s.bc; Rs = s.sout(ser); s.bc = bc; Rs[..., 0] = Rb
                cc = np.r_[col, m + np.arange(G)]; ss = np.r_[sg, np.ones(G)]
                for k in range(len(Jb)): ok = cc[ib[k]] >= 0; np.add.at(B, (np.arange(k * q, (k + 1) * q)[:, None], cc[ib[k]][ok][None, :]), Jb[k][:, ok] * ss[ib[k]][ok]); B[k * q:(k + 1) * q, -NR:] = Rb[k][:, None] if ser is None else Rs[k]
                if not getattr(s, "wake_end", False):
                    B[-1, m + G - 1] = 1; B[-2, m + 3] = 1e9; B[-2, -NR:] = 1e9 * (c[s.n + 3] if ser is None else np.array([v[s.n + 3] for v in ser], float))     # dummy; constant of the pressure: 0
                if rowf and wbc == 0: B[:] = 0; B[:G, m:m + G] = np.eye(G)
            if gonly:
                a = s.off[I[0]][0]; assert a == s.off[e][0]
                if last: M = np.concatenate([B, M])
                gg[a:a + M.shape[1] - 1] += M[:, :-1].T @ M[:, -1]
                continue
            # Scatter the three row blocks straight into the LAPACK input.
            # The end front can be 2 GB. Avoid a padded copy of the previous
            # front and repeated concatenation / transposition of this one.
            pad = G if overlap else 0
            M = qr_stack(front, B if last else L if overlap and e>=ne-overlap else None, M, NR+pad)
            if last: del B, Jb
            if overlap and e >= ne-overlap: del L
            if getattr(s, "progress", False) and (e % 10 == 0 or last): print("QR", e, M.shape, "elapsed %.1f s" % (time.time()-s.progress), flush=True)
            import blas  # Only trial construction needs the ILP64 QR wrapper.
            M = blas.qr(np.asfortranarray(M)); b = (s.off[e][2] - s.off[e][0]) if not last else m + G
            if overlap and not last and e>=ne-overlap:
                s.glcols[s.off[e][0]] = M[:b,m:m+G].copy()
            s.R.append((s.off[e][0], M[:b, :m+G if last else m].copy(), (M[:b, -1] if ser is None else M[:b, -NR:]).copy())); front = M[b:, b:]
        if gonly: return gg, np.array(J)
        s.cn = [abs(np.diag(r)).min() for _, r, _ in s.R]; return s.back([z for _, _, z in s.R]), np.array(J)
    def start(s, data):
        """least-squares fit of s to data(x, th) -> Psi_x, Psi_th, L Psi (grids x by theta cells by nodes), q = 0"""
        def rowf(e, gx, gt, wx, wt, u):
            p = s.p; nq = len(gx); I, x, th, t, B, N, idx = s.tables(e, gx, gt); nc = len(th); T = lambda k, l: np.einsum('ai,icbm->cabim', B[k], N[l]).reshape(nc, nq * nq, -1); g, (S, C) = s.base(x, th); g = [v[None, :, None] for v in g]; S, C = S[:, None, :], C[:, None, :]
            dx, dt, dl = [v.reshape(nq, nc, nq).transpose(1, 0, 2) for v in data(x, th.ravel())]; w = (s.weights(x, th, t, wx, wt, s.bx[e + 1] - s.bx[e])[1] * s.lam * np.exp(-x)[None, :, None]).reshape(nc, -1); O = 0 * T(0, 0)
            R = [g[1] * S - dx, g[0] * C - dt, (g[2] - g[0]) * S - dl]; K = [T(1, 0), T(0, 1), T(2, 0) + T(0, 2)]
            Jc = np.concatenate([np.concatenate([k, O], 2) * w[..., None] for k in K] + [np.concatenate([O, T(0, 0)], 2) * w[..., None]], 1); R = np.concatenate([r.reshape(nc, -1) * w for r in R] + [0 * w], 1)
            of = np.cumsum([0] + [2 * s.sp[s.lev[i]][1] for i in I]); ig = np.concatenate([of[k] + idx[k] for k in range(p + 1)] + [of[k] + s.sp[s.lev[i]][1] + idx[k] for k, i in enumerate(I)], 1); return I, ig, Jc, R
        c = 0 * s.c; d, J = s.qrstep(c, 0, rowf=rowf); return c - d
    def damped(s, mu):
        """rows() with Levenberg rows mu |grad ds|, mu |L ds| (unit: the fit of start())"""
        def rowf(e, gx, gt, wx, wt, u):
            I, ig, Jc, R = s.rows(e, gx, gt, wx, wt, u); p = s.p; nq = len(gx); _, x, th, t, B, N, _ = s.tables(e, gx, gt); nc = len(th); T = lambda k, l: np.einsum('ai,icbm->cabim', B[k], N[l]).reshape(nc, nq * nq, -1)
            w = mu * np.sqrt(np.einsum('a,c,b->cab', wx, np.diff(t), wt)).reshape(nc, -1); K = np.concatenate([np.concatenate([k, 0 * k], 2) * w[..., None] for k in (T(1, 0), T(0, 1), T(2, 0) + T(0, 2))], 1)
            return I, ig, np.concatenate([Jc, K], 1), np.concatenate([R, np.zeros(K.shape[:2])], 1)
        return rowf
    def back(s, z):
        x = np.zeros((s.n + s.ng,) + np.shape(z[0])[1:])
        for (a, R, _), v in zip(s.R[::-1], z[::-1]):
            b = len(R); n = R.shape[1]
            if getattr(s,'overlap',0) and a in s.glcols: v = v - s.glcols[a] @ x[s.n:]
            x[a:a + b] = sl.solve_triangular(R[:, :b], v - R[:, b:] @ x[a + b:a + n], check_finite=False)
        return x
    def semi(s, g):
        """(R^T R)^-1 g"""
        g = g.copy(); z = []
        for a, R, _ in s.R: b = len(R); n = R.shape[1]; v = sl.solve_triangular(R[:, :b], g[a:a + b], trans='T', check_finite=False); g[a + b:a + n] -= R[:, b:].T @ v; z.append(v)
        return s.back(z)
    def newton(s, c, it=6, ref=1, tol=1e-3, say=True, wbc=1e9):
        for n in range(it):
            t0 = time.time(); d, J = s.qrstep(c, wbc); c = c - d; j0 = J.sum(); j1 = np.nan
            for q in range(ref): _, _, _, g, J = s.system(c, grad=False, wbc=wbc); j1 = J.sum(); c = c - s.semi(g)
            if say: print('   it %d  cost %.3e -> %.3e  F %.6f c1 %.3e c2 %.3e  bc %s  %.0f s' % (n, j0, j1, c[s.n], c[s.n + 1], c[s.n + 2], ' '.join('%.1e' % v for v in s.bc), time.time() - t0), flush=True)
            if ref and abs(j0 - j1) < tol * j0: break
        return c
    def numbers(s, c, nq=None):
        """rho, rho_w, m, m_e of Section 3 (floats)"""
        nq = nq or s.p + 5; gx, wx = np.polynomial.legendre.leggauss(nq); u = s.unfold(c); rb = 0.; r1 = 0.; rw = 0.; m = []; me = []; prof = []
        for e in range(len(s.bx) - 1):
            (I, x, th, t, *_), (Z, Zx, Zt, Px, Pt, f1, f2) = s.fields(e, gx, gx, u); r = np.exp(x); w = wx * (s.bx[e + 1] - s.bx[e]) / 2; C, S = np.cos(th)[:, None, :], np.sin(th)[:, None, :]; fx, fy = (f1 * C - f2 * S) / r[None, :, None], (f1 * S + f2 * C) / r[None, :, None]; W = (wx[None] * np.diff(t)[:, None] / 2)[:, None, :]
            if r[0] < far.R1:
                rw += 2 * np.einsum('cab,a->', (fx ** 2 + fy ** 2) * W, w * r ** 4 * (1 + x) ** 2); mean = (fx * W).sum((0, 2)) / np.pi; rb += np.sqrt(2 * np.pi) * (w * r * r * np.sqrt(np.maximum(x, 0)) * abs(mean)).sum()
                # antiderivatives: g for fx - mean: odd (zero at 0, pi); for fy: even, mean zero
                P = cum(gx, wx); h = np.diff(t)[:, None, None] / 2
                def anti(f): I0 = (f * W).sum(2); a = np.cumsum(I0, 0) - I0; return a[:, :, None] + h * np.einsum('cab,kb->cak', f, P)
                g1 = anti(fx - mean[None, :, None]); g2 = anti(fy); g2 = g2 - ((g2 * W).sum((0, 2)) / np.pi)[None, :, None]; r1 += 2 * np.einsum('cab,a->', (g1 ** 2 + g2 ** 2) * W, w * r ** 4); prof.append((r[0], 2 * np.sqrt(rw), np.sqrt(rb ** 2 + r1)))
            else:
                p1, p2, _, G = far.env(r[None, :, None], th[:, None, :], s.lam); v = np.maximum(abs(fx) / (p1 * G), abs(fy) / (p2 * G)); ins = np.broadcast_to(r[None, :, None] < far.RE, v.shape); m.append(v[ins].max() if ins.any() else 0.); me.append(v[~ins].max() if (~ins).any() else 0.); k = np.unravel_index(v.argmax(), v.shape); prof.append((r[0], v.max(), th[k[0], k[2]] * np.sqrt(s.lam / 2 * r[0])))   # m: points r < R_e, m_e: points r >= R_e
        return np.sqrt(rb ** 2 + r1), 2 * np.sqrt(rw), max(m), max(me or [0]), prof
    def save(s, f, c, **k): np.savez(f, c=c, lam=s.lam, par=np.array(repr(s.par)), **k)
def qr_stack(front, boundary, interior, nr):
    parts = [a for a in (front, boundary, interior) if a is not None and len(a)]
    use = [np.any(a != 0, axis=1) for a in parts]
    out = np.zeros((sum(mask.sum() for mask in use), interior.shape[1]), order='F')
    i = 0
    for a, mask in zip(parts, use):
        j = i + mask.sum()
        if not mask.all(): a = a[mask]
        out[i:j,:a.shape[1]-nr] = a[:,:-nr]
        out[i:j,-nr:] = a[:,-nr:]
        i = j
    return out

def prolong(o, c, s):
    """exact transfer of c on Flow o to Flow s with the same xi-knots and nested theta meshes (s's meshes refine o's, e.g. a smaller cw): per function, old full B-spline
    coefficients -> collocation at the new Greville points (the old spline lies in the new space) -> folded coefficients; globals copied"""
    assert o.nx == s.nx and np.array_equal(o.tx, s.tx) and o.p == s.p; p = s.p; u = o.unfold(np.asarray(c, float)); out = np.zeros(s.n + s.ng, np.longdouble); out[s.n:] = c[o.n:]; M = {}
    for i in range(s.nx):
        lo, ln = o.lev[i], s.lev[i]; to, tn = o.ms[lo], s.ms[ln]; assert np.isin(to, tn).all(), 'theta meshes not nested at function %d' % i
        if (lo, ln) not in M:
            Ko, Kn = o.sp[lo][0], s.sp[ln][0]; N = s.sp[ln][1]; g = np.array([Kn[j + 1:j + p + 1].mean() for j in range(N)]); Bn = BSpline(Kn, np.eye(N), p)(g); Bo = BSpline(Ko, np.eye(o.sp[lo][1]), p)(g)
            T = np.linalg.solve(Bn, Bo)
            P = [np.asarray(F.T.argmax(1)).ravel() for F in s.sp[ln][3]]; M[lo, ln] = (T, P)
        T, P = M[lo, ln]; a, b, d = s.off[i]
        if i >= 2: out[a:b] = (T @ u[i][0])[P[0]]
        out[b:d] = (T @ u[i][1])[P[1]]
    return out
def joined(f, lam, rj=250., F=-32.994):
    """flow f (cert.Flow) up to r = rj, closed form fitted to it on (rj/2, 2 rj) beyond"""
    h = 1e-3; th = np.linspace(0, np.pi, 4001)[1:-1] ** 2 / np.pi; w = np.sqrt(np.gradient(th)); A = []; b = []
    def cl(x, t): return [np.stack([-P[1], P[0]]) for P in far.closed(np.exp(x), t, lam)]
    for x in np.log(np.linspace(rj / 2, 2 * rj, 7)): d = f(np.array([x]), th); A.append(np.concatenate([[(P * w).ravel() for P in cl(x, th)]], 0).T); b.append(np.concatenate([(d['x'][0] - np.exp(x) * np.sin(th)) * w, (d['t'][0] - np.exp(x) * np.cos(th)) * w]))
    A, b = np.concatenate(A), np.concatenate(b); b0 = b - A[:, 0] * F - A[:, 1] * F * F; k = np.r_[F, F * F, np.linalg.lstsq(A[:, 2:], b0, rcond=None)[0]]; print('closed form: F %.5f (free fit %s)  c1 %.3e c2 %.3e  rel. misfit %.1e' % (F, np.linalg.lstsq(A, b, rcond=None)[0][:2] / [1, F], k[2], k[3], np.linalg.norm(A @ k - b) / np.linalg.norm(b)))
    def far_(x, th):
        T = lambda x, t: sum(a * P for a, P in zip(k, cl(x[:, None], t[None]))); v = T(x, th); r = np.exp(x)[:, None]; ht = h * np.minimum(1, np.maximum(th, 1e-9))[None]
        D = (8 * (T(x + h, th)[0] - T(x - h, th)[0]) - T(x + 2 * h, th)[0] + T(x - 2 * h, th)[0]) / 12 / h + (8 * (T(x, th + ht[0])[1] - T(x, th - ht[0])[1]) - T(x, th + 2 * ht[0])[1] + T(x, th - 2 * ht[0])[1]) / 12 / ht; return v[0] + r * np.sin(th), v[1] + r * np.cos(th), D
    def near(x, th): d = f(x, th); return d['x'], d['t'], d['xx'] + d['tt']
    g8, w8 = np.polynomial.legendre.leggauss(8); la, lb = np.log(rj / 2), np.log(2 * rj)
    def data(x, th):
        """psi = chi psi_near + (1 - chi) psi_far with a C^4 cutoff chi on rj/2 < r < 2 rj"""
        if x[-1] < la: return near(x, th)
        if x[0] > lb: return far_(x, th)
        A, B = near(x, th), far_(x, th); z = np.clip((x - la) / (lb - la), 0, 1); P = np.polynomial.Polynomial([0, 0, 0, 0, 0, 126, -420, 540, -315, 70]); c, c1, c2 = [v[:, None] for v in (1 - P(z), -P.deriv()(z) / (lb - la), -P.deriv(2)(z) / (lb - la) ** 2)]
        t = np.r_[0., th]; s = ((t[1:] + t[:-1]) / 2)[:, None] + (np.diff(t) / 2)[:, None] * g8; D = np.cumsum(((near(x, s.ravel())[1] - far_(x, s.ravel())[1]).reshape(len(x), len(th), 8) @ w8) * np.diff(t) / 2, 1); d = [p - q for p, q in zip(A, B)]
        return B[0] + c * d[0] + c1 * D, B[1] + c * d[1], B[2] + c * d[2] + 2 * c1 * d[0] + c2 * D
    return data, k
class Base:
    """a Flow solution (npz of Flow.save) as fem.py and cert.py read a base flow: Psi derivatives on tensor grids, r <= R.  bx: the flow's xi lines up to the last one <= ln R;
    bl: the union of the theta meshes of all xi-functions meeting r <= R (304 lines for h12; the vorticity jumps across them, by the resolution error only).  bt: a graded seed for
    the fem theta mesh (.006 at the axis, ratio 1.25, then .15, as baseD1); the fem mesh need not contain bl: the float solves see jumps of the size of the base residual, and the
    certified evaluation integrates by sub-elements cut at bl"""
    def __init__(s, f, R=2e4, mu=8.5561j, lam=None, h0=.006, q=1.25, h1=.15):
        z = np.load(f); par = eval(str(z['par']), {'np': np}); l0 = float(z['lamc'] if 'cs' in z.files else z['lam'] if 'lam' in z.files else 23.465); s.lam = lam or l0; s.F = F = Flow(lam=l0, **par)
        if 'cs' in z.files or 'flow_sha256' in z.files:
            import ser
            assert l0 == ser.LAMC
            coef = z['cs'] if 'cs' in z.files else z['C']
            s.u, s.du = F.unfold(ser.value(coef, s.lam)), F.unfold(ser.value(coef, s.lam, 1))
        else: assert s.lam == l0, 'a single-lam flow is evaluated at its own lam'; s.u = F.unfold(z['c']); s.du = None
        s.mu = complex(z['mu']) if 'mu' in z.files else mu
        p = F.p; L = np.log(R); s.bx = F.bx[F.bx <= L + 1e-12]; s.I = [i for i in range(F.nx) if F.tx[i] < s.bx[-1]]; s.bl = np.unique(np.concatenate([F.ms[F.lev[i]] for i in s.I])); s.L = s.bx[-1]; t = [0.]
        while t[-1] < np.pi: t.append(t[-1] + min(h1, h0 * q**len(t)))
        n = int(np.ceil((np.pi - t[-2]) / h1)); s.bt = np.r_[t[:-2], np.linspace(t[-2], np.pi, n + 1)] if n > 0 else np.r_[t[:-1], np.pi]
    def __call__(s, x, t, der=False):
        """Psi derivatives; der: their lam-derivative (the closed-form base part does not depend on lam)"""
        F = s.F; p = F.p; u = s.du if der else s.u; SB = BSpline(F.tx, np.eye(F.nx), p); B = [(SB(x, nu=k) if k else SB(x))[:, s.I] for k in range(3)]; G = [np.zeros((len(s.I), len(t))) for _ in range(3)]; tab = {}
        for n, i in enumerate(s.I):
            l = F.lev[i]
            if l not in tab: S = F.sp[l][2]; tab[l] = [(S(t, nu=j) if j else S(t)) for j in range(3)]
            for j in range(3): G[j][n] = tab[l][j] @ u[i][0]
        g, (S, C) = F.base(x, t); g = [0 * v for v in g] if der else g; g = [v[:, None] for v in g]; S, C = S[None], C[None]; d = lambda k, j: B[k] @ G[j]
        return dict(x=d(1, 0) + g[1] * S, t=d(0, 1) + g[0] * C, xx=d(2, 0) + g[2] * S, tt=d(0, 2) - g[0] * S, xt=d(1, 1) + g[1] * C)
    def der(s, x, t): assert s.du is not None, 'der needs a polynomial flow (tools/ser.py)'; return s(x, t, der=True)
def cum(x, w):
    """P[k, b]: integral from -1 to x_k of the interpolant with value 1 at node b"""
    n = len(x); V = np.polynomial.legendre.legvander(x, n - 1); C = (V * w[:, None]).T * (np.arange(n) + .5)[:, None]; Q = np.zeros((n, n))
    for j in range(n): a = np.zeros(n); a[j] = 1; b = np.polynomial.legendre.legint(a, lbnd=-1); Q[:, j] = np.polynomial.legendre.legval(x, b)
    return Q @ C
if __name__ == '__main__':
    kw = eval('dict(%s)' % sys.argv[1]); out = kw.pop('out', None); lam = kw.pop('lam', 23.465); ini = kw.pop('init', 'D1'); it = kw.pop('it', 8); t0 = time.time(); s = Flow(lam=lam, **kw)
    print('elements %d x %s  unknowns %d  band %d' % (len(s.bx) - 1, [len(t) - 1 for t in s.ms], s.n, s.bw), flush=True); c = s.c.copy()
    if ini == 'D1': import cert; data, k = joined(cert.Flow('runs/baseD1.npz', lam), lam); c = s.start(data); c[s.n:s.n + 3] = k[0], k[2], k[3]; print('start  ', '%.0f s' % (time.time() - t0), flush=True)
    elif ini: c = np.load(ini)['c']
    c = s.newton(c, it=it, ref=1)
    if out: s.save(out, c)
    R = s.numbers(c); print('rho %.2e  rho_w %.2e  m %.2e  m_e %.2e' % R[:4]); print(' | '.join('%.3g: %.1e %.1e' % q for q in R[4]))
