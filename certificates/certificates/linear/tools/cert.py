# Mesh and moment bookkeeping for Section 10. Optional floating diagnostics require cells and CHOLMOD.
# usage: cert.py par R Ro b [key=value ...]      keys: see DEF
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, os, time, numpy as np, scipy.sparse as sp, scipy.linalg as sl
try:
    import cells as C
except ModuleNotFoundError as exc:
    if exc.name!='cells': raise
    C=None
else:
    import ldl
    from blas import gemm, gram
from scipy.interpolate import BSpline
DEF = dict(p=5, k=5, mu=2, nq=11, h0=.35, gx=1.5, y0=.06, ypi=.06, ymax=.3, gy=1.5, eta=.5, K2=1e3, lam=25., zf=.8, kap=.2, sg=.6, fl=.0003, oe=1., tp=1., tails='', ring=1.5, yt=2., sh=0., kt=.005, gpen=0., th1=1e-3, gof=0.)      # tails: 'w0,0;v0,0': kinds and places of the adjoint Oseen fields (parity a)
gl = lambda n: np.polynomial.legendre.leggauss(n)
DV = lambda G, f, x, t: G.derivs(x, t) if hasattr(G, 'derivs') else C.derivs(G, f, x, t)      # Section 10 uses flowb.Flow
def leg(n, x, d=0):                                                  # orthonormal Legendre on [-1, 1] (times sqrt 2: cell length 1), rows = points
    I = np.eye(n) * np.sqrt(2 * np.arange(n) + 1); return np.polynomial.legendre.legval(x, np.polynomial.legendre.legder(I, d) if d else I).T if d < n else np.zeros((len(x), n))
def walk(a, b, h, g):                                                 # points a = x0 < ... < xn = b with steps <= h(x) (h: callable), growth at most g, equidistributed
    s = np.linspace(a, b, 40001); v = np.minimum(h(s), 9.); ds = s[1] - s[0]; q = (g - 1) * 1.1
    for k in range(1, len(v)): v[k] = min(v[k], v[k - 1] + q * ds)
    for k in range(len(v) - 2, -1, -1): v[k] = min(v[k], v[k + 1] + q * ds)
    m = np.r_[0, np.cumsum(ds * (1 / v[1:] + 1 / v[:-1]) / 2)]; n = max(1, int(np.ceil(m[-1]))); x = np.interp(np.linspace(0, m[-1], n + 1), m, s); x[0], x[-1] = a, b; return x
def meshes(R, Ro, o, G, f, c1, c2):
    """steps in xi from sup_th sigma (block A), steps in th from sup_xi sigma (block B) and from the trace price at the cut"""
    L, Lo, lam = np.log(R), np.log(Ro), o['lam']; x = np.linspace(0, L, 1501); t = np.unique(np.r_[np.linspace(0, np.pi, 400), np.geomspace(1e-5, np.pi, 400), np.pi - np.geomspace(1e-5, np.pi, 400)]); t = np.clip(t, 0, np.pi)
    _, px, pt, pxx, pxt, ptt = DV(G, f, x, t); s = 2 * lam * np.hypot(pxt - pt, (ptt - pxx + 2 * px) / 2); gb = .75; eta = o['eta']
    hx = lambda y: np.minimum(np.interp(y, x, np.minimum(o['h0'], np.sqrt(eta * gb / s.max(1)) / c1)), o['h0']) * np.where(y > L, 1., 1.)
    bx = np.r_[walk(0, L, hx, o['gx'])]; n = len(bx) - 1; h1 = bx[-1] - bx[-2]; bx = np.r_[bx, walk(L, Lo, lambda y: np.minimum(h1 + (o['gx'] - 1) * (y - L), o['h0']), o['gx'])[1:]]
    ypi = min(o['ypi'], o['yt'] / np.sqrt(lam / 2 * Ro)) if o['tails'] else o['ypi']; Lam = lam * np.abs(pt[-1]) / 2; tr = (o['kap'] + 1) * Lam; zi = np.maximum(tr * (1 + o['sg']) / (o['zf'] * gb), 1 / (c2 * 1.5 * h1)) + 1 / h1; need = np.maximum(c1**2 * (s.max(0) + tr * zi), c2**2 * (s[-1] + tr * zi)); r = np.minimum(np.sqrt(eta * gb / need), eta * gb * c2 / (tr * c1**2))
    hy = lambda y: np.minimum.reduce([np.interp(y, t, r), o['y0'] + (o['gy'] - 1) * y, ypi + (o['gy'] - 1) * (np.pi - y), 0 * y + o['ymax']]); return bx, n, walk(0, np.pi, hy, o['gy'])
class Ref:                                                           # one-dimensional tables on the unit cell
    def __init__(s, p, nq):
        s.p, s.P = p, p + 1; P = s.P; x, w = gl(nq); s.x, s.w = (x + 1) / 2, w / 2; s.F = leg(nq, x); s.Ft = (s.F * s.w[:, None]).T; s.e0, s.e1 = leg(P + 2, np.array([-1.]))[0], leg(P + 2, np.array([1.]))[0]
        i = np.arange(P + 1); D = np.zeros((P + 1, P + 2)); D[:, P] = -s.e0[:P + 1]; D[:, P + 1] = s.e1[:P + 1]                             # u' coefficients 0..p+1 from [moments, u(0), u(1)], h = 1 (edge columns times h^-1/2, moments h^-1)
        for a in range(P + 1):
            for c in range(a): D[a, c] = -2 * np.sqrt((2 * a + 1) * (2 * c + 1)) * ((a - c) % 2)
        s.D = D; al = lambda n: 1 / np.sqrt((2 * n + 1.) * (2 * n + 3)); s.c, s.cc = (al(p + 1) + al(p + 2)) / 2, (al(p) + al(p + 1)) / 2; s.r1, s.r2 = al(p) / 2, al(p + 1) / 2
        s.dF = leg(P + 2, x, 1) * 2                                    # derivative values, h = 1
def scalar(rf, hx, hy):
    """matrices on the local unknowns of one component: [m (P x P), x0, x1, y0, y1 (P each)]: gx (P+1, P), gy (P, P+1), Iu ((P+2) x (P+2))"""
    P = rf.P; n = P * P + 4 * P; I = np.eye(P); m = np.arange(P * P).reshape(P, P); E = [np.arange(P * P + t * P, P * P + t * P + P) for t in range(4)]; gx = np.zeros((P + 1, P, n)); gy = np.zeros((P, P + 1, n))
    for j in range(P):
        gx[np.ix_(range(P + 1), [j], m[:, j])] += rf.D[:, None, :P] / hx; gx[:, j, E[0][j]] = rf.D[:, P] / np.sqrt(hx); gx[:, j, E[1][j]] = rf.D[:, P + 1] / np.sqrt(hx)
        gy[np.ix_([j], range(P + 1), m[j])] += rf.D[None, :, :P] / hy; gy[j, :, E[2][j]] = rf.D[:, P] / np.sqrt(hy); gy[j, :, E[3][j]] = rf.D[:, P + 1] / np.sqrt(hy)
    u = np.zeros((P + 2, P + 2, n)); u[:P, :P].reshape(P * P, n)[:, :P * P] = np.eye(P * P) if 0 else 0
    for i in range(P): u[i, range(P), m[i]] = 1
    u[P, :P] = hx * rf.r1 * gx[P - 1]; u[P + 1, :P] = hx * rf.r2 * gx[P]; u[:P, P] = hy * rf.r1 * gy[:, P - 1]; u[:P, P + 1] = hy * rf.r2 * gy[:, P]; return gx, gy, u
def wbasis(br, k, mu, L=None):                                      # splines of degree k, knots of multiplicity mu, k - 1 at L
    t = np.sort(np.r_[[br[0]] * (k + 1), np.repeat(br[1:-1], [k - 1 if L is not None and abs(b - L) < 1e-12 else mu for b in br[1:-1]]), [br[-1]] * (k + 1)]); return t, len(t) - k - 1
def tab(t, k, a, b, x):                                              # functions alive on [a, b] and their values, derivatives 0..2 at points x inside
    i = np.searchsorted(t, (a + b) / 2) - 1; idx = np.arange(i - k, i + 1); B = [BSpline(t, np.eye(len(t) - k - 1)[:, idx], k)]; B += [B[0].derivative(1), B[0].derivative(2)]; return idx, [f(x) for f in B]
def adj(lam, z, x, y, kind):
    """X = Psi/r, its derivatives (xi; th; xi xi; xi th; th th) and r (q, q_xi, q_th) for the adjoint Oseen field with stream function exp(-kp y1) K0(kp rho) / (2 pi lam), q = 0 (kind w: wake) or log rho / (2 pi lam), q = lam u_1 (kind v: vortex) at z (and at its mirror image: even in th); w + v is the field of a force e2, grid x (log r) times y (th)"""
    from scipy.special import kve as kve_; kve = lambda n, s: np.where(s > 1e5, np.sqrt(np.pi / 2 / s) * (1 + (4 * n * n - 1) / (8 * s) * (1 + (4 * n * n - 9) / (16 * s) * (1 + (4 * n * n - 25) / (24 * s)))), kve_(n, np.minimum(s, 1e5)))
    kp = lam / 2; r = np.exp(x)[:, None]; tot = 0
    for sg in ((1, -1) if z[1] else (1,)):
        x1, x2 = r * np.cos(y), r * np.sin(y); y1, y2 = x1 - z[0], x2 - sg * z[1]; rh = np.hypot(y1, y2); s = kp * rh; gap = np.where(y1 < 0, y2**2 / (rh - np.minimum(y1, 0)), rh + y1); E = np.exp(-kp * gap); A0, A1 = E * kve(0, s), E * kve(1, s); n1, n2 = y1 / rh, y2 / rh
        # G = exp(-kp y1) K0(kp rh): G_1 = -kp (A0 + n1 A1), G_2 = -kp n2 A1;  K1' = -K0 - K1/s
        G, G1, G2 = A0, -kp * (A0 + n1 * A1), -kp * n2 * A1; P = kp * kp * (A0 + 2 * A1 / s); Q = kp * A1 / rh                          # Hess K0 = P n n - Q I
        G11 = kp * kp * A0 + 2 * kp * kp * n1 * A1 + P * n1 * n1 - Q; G12 = kp * kp * n2 * A1 + P * n1 * n2; G22 = P * n2 * n2 - Q
        i2 = rh**-2; w, v = kind == 'w', kind == 'v'; G, G1, G2, G11, G12, G22 = [w * g for g in (G, G1, G2, G11, G12, G22)]; i2 = v * i2; F = (G + v * np.log(rh)) / (2 * np.pi * lam); F1, F2 = [(a + b) / (2 * np.pi * lam) for a, b in ((G1, y1 * i2), (G2, y2 * i2))]; H11, H12, H22 = [(a + b) / (2 * np.pi * lam) for a, b in ((G11, (y2**2 - y1**2) * i2 / rh**2), (G12, -2 * y1 * y2 * i2 / rh**2), (G22, (y1**2 - y2**2) * i2 / rh**2))]
        px = x1 * F1 + x2 * F2; pt = -x2 * F1 + x1 * F2; pxx = x1 * x1 * H11 + 2 * x1 * x2 * H12 + x2 * x2 * H22 + px; pxt = -x1 * x2 * H11 + (x1 * x1 - x2 * x2) * H12 + x1 * x2 * H22 + pt; ptt = x2 * x2 * H11 - 2 * x1 * x2 * H12 + x1 * x1 * H22 - px
        tot = tot + np.array([F / r, (px - F) / r, pt / r, (pxx - 2 * px + F) / r, (pxt - pt) / r, ptt / r, r * y2 * i2 / (2 * np.pi), r * (x1 * -2 * y1 * y2 + x2 * (y1**2 - y2**2)) * i2 / rh**2 / (2 * np.pi), r * (2 * x2 * y1 * y2 + x1 * (y1**2 - y2**2)) * i2 / rh**2 / (2 * np.pi)])
    return tot
def opts(a):
    o = dict(DEF); o.update((k, v if isinstance(DEF[k], str) else type(DEF[k])(float(v))) for k, v in (z.split('=') for z in a)); return o
def rows(*a): return np.concatenate([np.asarray(b).reshape(-1, b.shape[-1]) for b in a])
class Cert:
    def __init__(s, par, R, Ro, o, G=None):
        s.par, s.R, s.Ro, s.o = par, R, Ro, o; p, k = o['p'], o['k']; s.rf = Ref(p, o['nq']); s.G, s.f = G or C.flow(); s.bx, s.ncut, s.by = s.mesh(R, Ro, o); s.nx, s.ny = len(s.bx) - 1, len(s.by) - 1
        s.tl = [(z[0], tuple(map(float, z[1:].split(',')))) for z in o['tails'].split(';') if z]; s.nt = len(s.tl); s.ir = s.ncut if s.nt else s.nx; s.ramp = s.bx[s.ncut], min(s.bx[-2], s.bx[s.ncut] + o['ring'])
        s.tx, nx = wbasis(s.bx, k, o['mu'], np.log(R)); s.ty, ny = wbasis(s.by, k, o['mu']); P = s.rf.P
        ix = np.arange(nx) - 2; ix[(ix < 0) | (ix >= nx - 4)] = -1; nix = nx - 4
        if par == 's': iy = np.arange(ny) - 1; iy[-1] = -1; niy = ny - 2
        else: iy = np.clip(np.arange(ny) - 1, 0, ny - 3); niy = ny - 2
        s.iw = np.where((ix[:, None] >= 0) & (iy[None] >= 0), ix[:, None] * niy + iy[None], -1); s.nw = nix * niy
        # edge unknowns: xi-edges (line i, cell j), th-edges (cell i, line j), components a, b
        ex = np.arange((s.nx + 1) * s.ny * 2 * P).reshape(s.nx + 1, s.ny, 2, P); ey = ex.size + np.arange(s.nx * (s.ny + 1) * 2 * P).reshape(s.nx, s.ny + 1, 2, P); ex[0] = -1; z = 1 if par == 's' else 0; ey[:, 0, z] = -1; ey[:, -1, z] = -1; ex[:, :, 0, 0] = -1
        vx = (s.nx + 1) * s.ny * 2 * P + s.nx * (s.ny + 1) * 2 * P + np.arange((s.nx + 1) * (s.ny + 1)).reshape(s.nx + 1, -1); vx[0] = -1        # stream function / r at the nodes: gives the edge means of a, and int b e^xi of b
        if par == 's': vx[:, [0, -1]] = -1
        al = np.r_[ex.ravel(), ey.ravel(), vx.ravel()]; m = np.full(len(al), -1); g = al >= 0; m[g] = np.arange(g.sum()); s.ex, s.ey = m[ex.ravel()].reshape(ex.shape), m[ey.ravel()].reshape(ey.shape); s.ex[ex < 0] = -1; s.ey[ey < 0] = -1; s.vx = m[vx.ravel()].reshape(vx.shape); s.vx[vx < 0] = -1; s.ne = int(g.sum())
    def mesh(s, R, Ro, o): return meshes(R, Ro, o, s.G, s.f, s.rf.c, s.rf.cc)
    def flow(s, x, y):                                               # w0 in polar components times r, derivatives
        _, px, pt, pxx, pxt, ptt = DV(s.G, s.f, x, y); return dict(rA=pt, rB=-px, rAx=pxt - pt, rAt=ptt, rBx=px - pxx, rBt=-pxt)
    def fields(s, x, y):                                             # adjoint fields, normalised on r = Ro
        if not hasattr(s, 'tc'): s.tc = [1.] * s.nt; s.tc = [1 / np.abs(g[3:6]).max() for g in s.fields(np.array([np.log(s.Ro)]), np.pi - np.geomspace(1e-7, np.pi, 400))]
        return [adj(s.o['lam'], z, x, y, k) * c for (k, z), c in zip(s.tl, s.tc)]
    def tails(s, x, y):                                              # ramp times adjoint fields: list over derivatives of arrays (x, y, nt)
        a, b = s.ramp; t = np.clip((x - a) / (b - a), 0, 1)[:, None]; w = 1 / (b - a); c0 = t**4 * (35 - 84 * t + 70 * t**2 - 20 * t**3); c1 = 140 * t**3 * (1 - t)**3 * w; c2 = 420 * t**2 * (1 - t)**2 * (1 - 2 * t) * w * w; out = []
        for X, Xx, Xt, Xxx, Xxt, Xtt, q, qx, qt in s.fields(x, y): out.append([c0 * X, c0 * Xx + c1 * X, c0 * Xt, c0 * Xxx + 2 * c1 * Xx + c2 * X, c0 * Xxt + c1 * Xt, c0 * Xtt, c0 * qx + c1 * q, c0 * qt])
        return [np.stack([o[k] for o in out], -1) for k in range(8)]
    def outer(s):                                                    # Gram matrix of the gradients of the adjoint fields in r > Ro
        x, w = gl(12); lo = np.log(s.Ro); xs = np.concatenate([lo + i + (x + 1) / 2 for i in range(20)]); wx = np.tile(w / 2, 20); e = np.pi - np.r_[0, np.geomspace(1e-9, np.pi, 90)][::-1]; ys = np.concatenate([a + (b - a) * (x + 1) / 2 for a, b in zip(e, e[1:])]); wy = np.concatenate([(b - a) * w / 2 for a, b in zip(e, e[1:])]); out = []
        for X, Xx, Xt, Xxx, Xxt, Xtt, q, qx, qt in s.fields(xs, ys): out.append(np.stack([Xxt, Xx + Xxx, Xtt + X + Xx, Xxt]) * np.sqrt(np.outer(wx, wy)))
        return np.einsum('aqxy,bqxy->ab', np.array(out), np.array(out))
    def edge(s, M, gb, Iu, end, D, ell, hx, hy, nv, price, fl=0.):           # circle terms  int t.D t + 2 t.ell(w)  on one side of a xi-edge.  D: 2 x nq, ell: (2, nq, nloc)
        rf, o = s.rf, s.o; P = rf.P; nl = M.shape[0]; e = rf.e1 if end else rf.e0; n1 = nv // 2; t0 = np.zeros((2, P + 2, nl)); dB = []
        for c in (0, 1):
            t0[c, range(P), c * n1 + P * P + (P if end else 0) + np.arange(P)] = 1; t0[c, P:, c * n1:(c + 1) * n1] = np.einsum('i,ijn->jn', e[:P], Iu[:P, P:]) / np.sqrt(hx)
            d = np.einsum('qi,ijn->qjn', rf.dF[:, :P] * np.sqrt(rf.w)[:, None], Iu[:P, P:]) / hx; z = np.zeros((d.shape[0] * 2, nl)); z[:, c * n1:(c + 1) * n1] = d.reshape(-1, n1); dB.append(z)
        val = np.einsum('qj,cjn->cqn', rf.F[:, :P + 2], t0) / np.sqrt(hy); w = rf.w * hy; FF = D[:, :, None] * val + ell                                        # D t0 + ell at the points
        X = gemm((val * w[None, :, None]).reshape(-1, nl), (FF + ell).reshape(-1, nl), ta=True); M += (X + X.T) / 2
        sup = max(0., -D.min()); ka = o['kap'] * max(np.abs(D).max(), fl); q = ka + sup; hi = np.einsum('jq,cqn->cjn', rf.Ft, FF)[:, P:] * np.sqrt(hy); hi = hi.reshape(-1, nl)
        sg = o['sg']; ze = min(o['zf'] * gb / (q * (1 + sg)), rf.cc * min(hy, 1.5 * hx)); M -= gram(hi) / ka + q * ze * (1 + 1 / sg) * gram(rows(*dB)); tr = q * (1 / ze + 1 / hx) * hy * hy; price[0] += tr * rf.c**2; price[1] += tr * rf.cc**2; price[2] += q * ze * (1 + sg)
    def build(s, b):
        rf, o = s.rf, s.o; P, lam, k = rf.P, o['lam'], o['k']; gb = 1 - b**-2; L = np.log(s.R); n1 = P * P + 4 * P; nv = 2 * n1; nw0 = (k + 1)**2; nq = o['nq']; F2 = rf.F[:, :P + 2]; neg = 0; out = []; s.gmin = 9.; lo = np.zeros((nq, nq), bool); lo[:P, :P] = 1; bA = np.zeros_like(lo); bA[P:, :P] = 1; bB = bA.T; bC = ~(lo | bA | bB); s.where = np.zeros((s.nx, s.ny), int)
        wy = [tab(s.ty, k, s.by[j], s.by[j + 1], s.by[j] + (s.by[j + 1] - s.by[j]) * rf.x) for j in range(s.ny)]; yy = np.concatenate([s.by[j] + (s.by[j + 1] - s.by[j]) * rf.x for j in range(s.ny)])
        inter = np.r_[0:P * P, n1:n1 + P * P]
        for i in getattr(s, 'only', range(s.nx)):
            x0, hx = s.bx[i], s.bx[i + 1] - s.bx[i]; x = x0 + hx * rf.x; r = np.exp(x)[:, None]; inn = i < s.ncut; ixw, Bx = tab(s.tx, k, x0, x0 + hx, x); fl = s.flow(x, yy) if inn else None; blk = []; rg = i >= s.ir; nwl = nw0 + s.nt * rg; nl = nv + nwl; keepl = np.setdiff1d(np.arange(nl), inter); tlv = s.tails(x, yy) if rg else None; tle = s.tails(s.bx[-1:], yy) if rg and i == s.nx - 1 else None; cutl = i == s.ncut - 1; cutr = i == s.ncut
            if cutl or cutr: LA = lam * s.flow(np.array([L]), yy)['rA'][0]; BL = tab(s.tx, k, x0, x0 + hx, np.array([L + (-1e-13 if cutl else 1e-13)]))[1]
            for j in range(s.ny):
                hy = s.by[j + 1] - s.by[j]; y = s.by[j] + hy * rf.x; sl_ = slice(j * nq, (j + 1) * nq); gx, gy, Iu = scalar(rf, hx, hy); M = np.zeros((nl, nl)); wq = np.sqrt(np.outer(rf.w * hx, rf.w * hy)).ravel()
                E0 = gb * gram(rows(gx, gy)); M[:n1, :n1] += E0; M[n1:nv, n1:nv] += E0 * (1 - o['kt'] / gb); Cm = np.zeros((P, P, nl)); Cm[:, :, :n1] = gx[:P]; Cm[:, :, n1:nv] = gy[:, :P]
                for a in range(P): Cm[a, range(P), a * P + np.arange(P)] += 1
                Cc = Cm.reshape(P * P, nl)[1:]                        # the divergence moments but the mean, which the node values of the stream function settle
                V = np.einsum('qi,ijn->qjn', F2, Iu); V = (np.einsum('rj,qjn->qrn', F2, V) / np.sqrt(hx * hy)).reshape(nq * nq, n1)                       # values of Iu
                idy, By = wy[j]; t2 = lambda a, b: np.einsum('qi,rj->qrij', Bx[a], By[b]).reshape(nq * nq, nw0); X, Xx, Xt, Xxx, Xxt, Xtt = t2(0, 0), t2(1, 0), t2(0, 1), t2(2, 0), t2(1, 1), t2(0, 2)
                if rg: X, Xx, Xt, Xxx, Xxt, Xtt = [np.hstack([a, b[:, sl_].reshape(nq * nq, -1)]) for a, b in zip((X, Xx, Xt, Xxx, Xxt, Xtt), tlv)]; pqx, pqt = [b[:, sl_].reshape(nq * nq, -1) for b in tlv[6:]]
                c_, d_, cx, dx, ct, dt = Xt, -(X + Xx), Xxt, -(Xx + Xxx), Xtt + X + Xx, -Xxt; M[nv:, nv:] -= gram(rows(cx, dx, ct, dt) * np.tile(wq, 4)[:, None])
                rU, rV = np.broadcast_to(r * np.cos(y), (nq, nq)), np.broadcast_to(-r * np.sin(y), (nq, nq)); N11, N12, N22 = np.full((nq, nq), -3 * gb), np.zeros((nq, nq)), np.full((nq, nq), gb); col = lambda a: a.ravel()[:, None]
                if inn:
                    f = {q: v[:, sl_] for q, v in fl.items()}; rU, rV = rU + f['rA'], rV + f['rB']; N11 = N11 + 2 * lam * f['rAx']; N12 = lam * (f['rAt'] - f['rB'] + f['rBx']); N22 = N22 + 2 * lam * (f['rBt'] + f['rA'])
                g1, g2 = -lam * (col(rU) * cx + col(rV) * ct), -lam * (col(rU) * dx + col(rV) * dt)
                if inn: g1 += lam * (col(f['rAx']) * c_ + col(f['rBx']) * d_); g2 += lam * (col(f['rAt'] - f['rB']) * c_ + col(f['rBt'] + f['rA']) * d_)
                if rg: g1[:, nw0:] += pqx; g2[:, nw0:] += pqt                 # v is orthogonal to the gradient of (ramp q), up to the circle Ro
                if rg and o['gpen']: N11 = N11 - o['th1']; N22 = N22 - o['th1']; ix = np.arange(nv + nw0, nl); M[ix, ix] -= s.nt / o['th1'] * o['gpen']**2 * ((g1[:, nw0:]**2 + g2[:, nw0:]**2) * (wq**2)[:, None]).sum(0)   # test: Young price of a relative error gpen in g of the tails
                Fv = np.zeros((2, nq * nq, nl)); Fv[0, :, :n1] = col(N11) * V; Fv[0, :, n1:nv] = col(N12) * V; Fv[1, :, :n1] = col(N12) * V; Fv[1, :, n1:nv] = col(N22) * V; Gv = np.zeros_like(Fv); Gv[0, :, nv:], Gv[1, :, nv:] = g1, g2
                Vw = V * (wq**2)[:, None]; Z = Fv + 2 * Gv; Y = np.zeros((nl, nl)); Y[:n1] = gemm(Vw, Z[0], ta=True); Y[n1:nv] = gemm(Vw, Z[1], ta=True); M += (Y + Y.T) / 2
                T = (Fv + Gv).reshape(2, nq, nq * nl); T = np.stack([gemm(rf.Ft, T[c]) for c in (0, 1)]).reshape(2, nq, nq, nl); T = np.einsum('jr,cirn->cijn', rf.Ft, T) * np.sqrt(hx * hy)
                sig = max(0., (-(N11 + N22) / 2 + np.hypot((N11 - N22) / 2, N12)).max()); hC = min(hx, hy); pr = [0., 0., 0.]
                def ell(Lh, B):                                       # Lam/2 w on the circle
                    e_ = np.zeros((2, nq, nl)); e_[0, :, nv:nv + nw0] = (np.einsum('i,rj->rij', B[0][0], By[1])).reshape(nq, nw0); e_[1, :, nv:nv + nw0] = -(np.einsum('i,rj->rij', B[0][0] + B[1][0], By[0])).reshape(nq, nw0); return e_ * Lh[None, :, None]
                if cutl or cutr: Lh = LA[sl_] / 2; s.edge(M, gb, Iu, cutl, np.array([Lh, Lh]), ell(Lh, BL), hx, hy, nv, pr, o['fl'] * np.abs(LA).max()); hC = hy
                if i == s.nx - 1:
                    le = np.zeros((2, nq, nl))
                    if rg: X_, Xx_, Xt_, Xxx_, Xxt_, Xtt_ = [a[0, sl_] for a in tle[:6]]; le[0, :, nv + nw0:] = -Xxt_; le[1, :, nv + nw0:] = Xx_ + Xxx_
                    s.edge(M, gb, Iu, True, np.array([np.full(nq, -2 * gb), np.zeros(nq)]), le, hx, hy, nv, pr); hC = hy
                gam = [gb - o['kt'] - sig * (rf.c * hx)**2, gb - o['kt'] - sig * (rf.c * hy)**2 - pr[0], gb - o['kt'] - sig * (rf.cc * hC)**2 - pr[1]]; s.gmin = min(s.gmin, *gam, gb - pr[2])
                if min(gam) <= 0 or gb <= pr[2]: s.bad = (i, j, gam, pr, sig, hx, hy); raise SystemExit('cell %d %d: gamma %s, trace %s, sigma %.3g, h %.3g %.3g' % (i, j, np.round(gam, 3), np.round(pr, 3), sig, hx, hy))
                for m, c, h, g in ((bA, rf.c, hx, gam[0]), (bB, rf.c, hy, gam[1]), (bC, rf.cc, hC, gam[2])): M -= o['tp'] * c * c * h * h / g * gram(T[:, m].reshape(-1, nl))
                if getattr(s, 'probe', None): s.probe(i, j, M, ixw, idy)
                # edge means from node values: a0 = (Psi_T - Psi_B)/sqrt(hy), sum_i c_i b_i + t tau = -(e^hx Psi_R - Psi_L); tau(th): moment of b against a unit chi orthogonal to P_p; |tau| <= c hx |b_xi|, so kt |grad b|^2 >= kt int tau'^2 + tau^2 / (c hx)^2, minimised for given end values
                T_ = np.zeros((nl, nl + 4)); T_[range(nl), range(nl)] = 1; ce = rf.Ft @ np.exp(hx * rf.x) * np.sqrt(hx); te = np.sqrt(max(0., rf.w @ (np.exp(hx * rf.x) - rf.F[:, :P] @ ce[:P] / np.sqrt(hx))**2 * hx)); mt = 1 / (rf.c * hx); kt = o['kt'] * mt
                for e in (0, 1):
                    q = P * P + e * P; T_[q] = 0; T_[q, nl + 2 * e:nl + 2 * e + 2] = -1 / np.sqrt(hy), 1 / np.sqrt(hy); q = n1 + P * P + (2 + e) * P; T_[q, q] = -te / ce[0]; T_[q, q + 1:q + P] = -ce[1:P] / ce[0]; T_[q, nl + e] = 1 / ce[0]; T_[q, nl + 2 + e] = -np.exp(hx) / ce[0]
                w_ = s.iw[np.ix_(ixw, idy)].ravel(); glo = np.full(nl + 4, -1)
                for c in (0, 1): glo[c * n1 + P * P:(c + 1) * n1] = np.r_[s.ex[i, j, c], s.ex[i + 1, j, c], s.ey[i, j, c], s.ey[i, j + 1, c]]
                glo[nv:nv + nw0] = np.where(w_ >= 0, w_ + s.ne, -1); glo[nv + nw0:nl] = s.ne + s.nw + np.arange(nwl - nw0); glo[nl:] = s.vx[i, j], s.vx[i, j + 1], s.vx[i + 1, j], s.vx[i + 1, j + 1]; kl = np.nonzero(glo >= 0)[0]
                Kt = np.zeros((nl + 4, nl + 4)); q = [n1 + P * P + 2 * P, n1 + P * P + 3 * P]; Kt[q, q] = kt / np.tanh(mt * hy); Kt[q, q[::-1]] = -kt / np.sinh(mt * hy); Tk = T_[np.ix_(keepl, kl)]; k2 = o['K2'] / (1 / hx**2 + 1 / hy**2); Ci, Ck = Cc[:, inter], Cc[:, keepl] @ Tk
                A_ = M[np.ix_(inter, inter)] + k2 * gram(Ci); B_ = M[np.ix_(inter, keepl)] @ Tk + k2 * Ci.T @ Ck; S = Tk.T @ gemm(M[np.ix_(keepl, keepl)], Tk) + Kt[np.ix_(kl, kl)] + k2 * gram(Ck)
                Lc = np.linalg.cholesky(A_); Yb = sl.solve_triangular(Lc, np.hstack([B_, Ci.T]), lower=True, check_finite=False); Yc = Yb[:, len(kl):]; Yb = Yb[:, :len(kl)]; Lm = np.linalg.cholesky(gram(Yc)); S = S - gram(Yb) + gram(sl.solve_triangular(Lm, Ck - Yc.T @ Yb, lower=True, check_finite=False))
                g_ = glo[kl]; a, c = np.triu_indices(len(g_)); u, v = g_[a], g_[c]; val = np.where((u == v) & (a != c), 2, 1) * S[a, c]; blk.append((np.minimum(u, v), np.maximum(u, v), val))
            n = s.ne + s.nw + s.nt; u, v, val = [np.concatenate(z) for z in zip(*blk)]; out.append(sp.coo_matrix((val, (u, v)), (n, n)).tocsc())
            while len(out) > 1 and out[-1].nnz > .5 * out[-2].nnz: z = out.pop(); out[-1] = out[-1] + z
        while len(out) > 1: z = out.pop(); out[-1] = out[-1] + z
        if s.nt: s.Go = s.outer(); s.Go = s.Go if not s.o['gof'] else s.o['gof'] * s.nt * np.diag(np.diag(s.Go)); a, c = np.triu_indices(s.nt); a0 = s.ne + s.nw; out[0] = out[0] + sp.coo_matrix((-(1 + 1 / gb) * s.Go[a, c], (a0 + a, a0 + c)), (n, n)).tocsc()
        return out[0], neg
    def excess(s, b):
        t = time.time(); U, neg = s.build(b); t1 = time.time(); d = np.abs(U.diagonal()); d = sp.diags(np.where(d > 0, d, 1)**-.5); s.Dg = np.abs(U.diagonal()); s.U1 = Uw = d @ U @ d; s.neg1 = neg
        if s.o['sh']: Uw = Uw - s.o['sh'] * sp.identity(Uw.shape[0], format='csc')                # the shift that has to cover all rounding
        s.negW = ldl.LDL(Uw[s.ne:, s.ne:].tocsc()).neg; Q = ldl.LDL(Uw); s.info = 'W-block neg %d of %d, ' % (s.negW, s.nw + s.nt) + 'interior neg %d, gamma min %.3f, nnz(L) %.1fM, min |pivot| %.1e, build %.0f s, LDL %.0f s' % (neg, s.gmin, Q.nnz / 1e6, Q.dmin, t1 - t, time.time() - t1); s.info += ', growth %.1e, row %d' % Q.growth(); return Q.neg + neg - s.nw - s.nt
if __name__ == '__main__':
    if C is None: raise SystemExit('Optional floating diagnostic requires cells. Use replay_near.py for Section 10.')
    o = opts(sys.argv[5:]); s = Cert(sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), o)
    print('%s R %g Ro %g cells %d (%d inside) x %d, edge unknowns %d, dim W %d, hx at cut %.3g, hy %.3g .. %.3g' % (*sys.argv[1:2], s.R, s.Ro, s.nx, s.ncut, s.ny, s.ne, s.nw, s.bx[s.ncut] - s.bx[s.ncut - 1], s.by[1], s.by[-1] - s.by[-2]), o, flush=True)
    for b in map(float, sys.argv[4].split(',')): e = s.excess(b); print('  b %.3f: excess %d   %s' % (b, e, s.info), flush=True)
