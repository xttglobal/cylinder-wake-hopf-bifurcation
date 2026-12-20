# Rigorous pieces of the eigen certificate (Section 14 §6).
# Piece 1 (coefficients): on every fem element E, for each flow field c below, a tensor Legendre polynomial c~_E of degree d (floats, interpolated from flow.Base) and a certified
# tau_E >= sup_E |c - c~_E| (balls, from the stored flow, resid.Stored).  Fields, order k of the flow in tau = lam - lam_c, without the factor lam:
#   px = Psi_x e^-2x, pt = Psi_t e^-2x, lp = (Psi_xx + Psi_tt) e^-2x, q1 = (Psi_xt - Psi_t) e^-2x, q2 = (Psi_tt - Psi_xx + 2 Psi_x) e^-2x;  em = e^-x, er = e^x, sm = e^-x sin, cm = e^-x cos.
# fem.tab: Px, Pt, Om = lam px, lam pt, lam lp;  fem.Cells: z = -lam e^2x (q1 + i q2 / 2) e^2it.
# Bound on a sub-rectangle Q (inside one fem element and one flow cell, where the spline part is a polynomial): every factor e^ax, sin, cos is its Taylor polynomial of degree n plus a
# remainder, so c = c_T + rho with c_T of degree < N in each variable; I_N (c - c~) = c_T - c~ + I_N rho, and sup |c_T - c~| <= sum |Legendre coefficients|, sup |I_N rho| <= N^2 sup |rho|
# per variable (|L_ki| summed over i is at most 2k + 1).  The coefficients come from the ball values at the N-point nodes y (extended precision) by L ~ V(y)^-1; the defect of L is bounded
# in intervals (lerr).
#    python3 tools/rig.py coef FLOW_STORED.npz FLOW.npz MESH.npz OUT.npz [d]      (MESH: bx, bt of fem.grid)
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time, functools, numpy as np, gmpy2, mpmath as mp
sys.path.insert(0, 'tools')
from numpy.polynomial import legendre as Le
from resid import B, LD, UL, SL, dot, gauss, legen, basis, expo, trig, rem, deg, ld
NAMES = ('px', 'pt', 'lp', 'q1', 'q2', 'em', 'er', 'sm', 'cm'); NF = len(NAMES)
# Cell fields (fem.Cells, the matrix N^ = iso I + Z(z) of Section 14 §1; unscaled, order 0):  r2 = e^2x, f1 = Psi_x^2 + Psi_t^2, LP = Psi_xx + Psi_tt, zr + i zi = (A + i Bh) e^2it,
# A = Psi_xt - Psi_t, Bh = (Psi_tt - Psi_xx + 2 Psi_x) / 2;  then iso = r2 (c kap - de om) + K1 f1 + K2 |LP|, z = -lam (zr + i zi), K1 = de^2 lam^2 / (4 eta), K2 = de lam / 2.
CNAMES = ('r2', 'f1', 'LP', 'zr', 'zi')
def cfields(P, x, t, k=0):
    assert k == 0; e2 = np.exp(2 * x)[:, None] * np.ones((1, len(t))); A = P['xt'] - P['t']; Bh = (P['tt'] - P['xx'] + 2 * P['x']) / 2; c2, s2 = np.cos(2 * t)[None], np.sin(2 * t)[None]
    return np.stack([e2, P['x']**2 + P['t']**2, P['xx'] + P['tt'], A * c2 - Bh * s2, A * s2 + Bh * c2])

def ffields(P, x, t, k=0):
    """the fields in floats on the tensor grid x, t (P: flow.Base derivatives of order k; the exp fields belong to order 0)"""
    e2 = np.exp(-2 * x)[:, None]; em = np.exp(-x)[:, None]; S, C = np.sin(t)[None], np.cos(t)[None]; o = np.ones((len(x), len(t))) * float(k == 0)
    return np.stack([P['x'] * e2, P['t'] * e2, (P['xx'] + P['tt']) * e2, (P['xt'] - P['t']) * e2, (P['tt'] - P['xx'] + 2 * P['x']) * e2, em * o, o / em, em * S * o, em * C * o])
def surr(Fl, bx, bt, d=10, k=0, fun=ffields):
    """Legendre coefficients a[f, i, j, :, :] of degree d on the fem element (i, j), interpolation at Gauss nodes (floats)"""
    g = Le.leggauss(d + 1)[0]; X = ((bx[:-1] + bx[1:])[:, None] / 2 + np.diff(bx)[:, None] / 2 * g).ravel(); T = ((bt[:-1] + bt[1:])[:, None] / 2 + np.diff(bt)[:, None] / 2 * g).ravel()
    V = fun(Fl(X, T), X, T, k); V = V.reshape(len(V), len(bx) - 1, d + 1, len(bt) - 1, d + 1); Li = np.linalg.inv(Le.legvander(g, d)); return np.einsum('ia,fxayb,kb->fxyik', Li, V, Li, optimize=True)
def fval(a, x, t, bx, bt):
    """floats of the surrogates at points x, t (each in the closed fem element given by searchsorted)"""
    i = np.clip(np.searchsorted(bx, x) - 1, 0, len(bx) - 2); j = np.clip(np.searchsorted(bt, t) - 1, 0, len(bt) - 2); X = (2 * x - bx[i] - bx[i + 1]) / (bx[i + 1] - bx[i]); Y = (2 * t - bt[j] - bt[j + 1]) / (bt[j + 1] - bt[j])
    d = a.shape[-1] - 1; PX, PY = Le.legvander(X, d), Le.legvander(Y, d); return np.einsum('xi,fxyik,yk->fxy', PX, a[:, i][:, :, j], PY)

@functools.lru_cache(None)
def lerr(N, dl=0.):
    """(|L|_inf, sup |V(z)^-1 - L|_inf) for L = legen(N)[0], over all nodes z with |z_i - y_i| <= dl, y = gauss(N)[0]: |I - L V| in 300-bit intervals"""
    iv = mp.iv; iv.prec = 300; y = gauss(N)[0]; L = legen(N)[0]; c = lambda m: mp.mpf(float(m)) + mp.mpf(float(m - LD(float(m)))); P = [[iv.mpf(1)] * N, [iv.mpf(c(v)) for v in y]]
    for k in range(2, N): P.append([((2 * k - 1) * t * a - (k - 1) * b) / k for t, a, b in zip(P[1], P[-1], P[-2])])
    # nodes moved by <= dl: |P_k(z) - P_k(y)| <= dl sup |P_k'| <= dl k (k + 1) / 2 (Markov; the segment stays in [-1, 1]); recursion on the perturbed intervals would wrap (3^k)
    assert max(abs(float(v)) for v in y) + dl < 1; P = [[p + iv.mpf([-1, 1]) * (mp.mpf(dl) * k * (k + 1) / 2) for p in row] for k, row in enumerate(P)]
    Li = [[iv.mpf([c(m) - mp.mpf(float(r)), c(m) + mp.mpf(float(r))]) for m, r in zip(L.m[k], L.r[k])] for k in range(N)]
    D = 0
    for k in range(N):
        s = 0
        for j in range(N): v = sum((Li[k][i] * P[j][i] for i in range(N)), iv.mpf(0)) - (1 if j == k else 0); s += max(abs(v.a), abs(v.b))
        D = max(D, iv.mpf(s).b)                                                            # upper end (for large N the sum is no longer a point interval)
    D = float(D) * (1 + 1e-12); assert D < .5; l = float(np.max((abs(L.m).astype(float) + L.r).sum(1))) * (1 + 1e-12); return l, l * D / (1 - D) * (1 + 1e-12)
def bucket(dl):
    return 2. ** max(-60, int(np.ceil(np.log2(dl))))
def lsum(v, dx=0., dt=0.):
    """upper bound, per leading index, of the sum of |Legendre coefficients| of the polynomial (degree < N in each variable) with the ball values v[..., Nx, Nt] at the nodes
    z (x) w, |z - y| <= dx, |w - y'| <= dt, y, y' the Gauss nodes of gauss(Nx), gauss(Nt) (reference coordinates)"""
    nx, nt = v.m.shape[-2:]; Lx, Lt = legen(nx)[0], legen(nt)[0]; (lx, ex), (lt, et) = lerr(nx, bucket(dx)), lerr(nt, bucket(dt)); s = dot(dot(Lx, v), Lt.T(1, 0)).a().sum((-1, -2)); mx = v.a().max((-1, -2))
    return (s + nx * nt * (ex * (lt + et) + lx * et) * mx) * (1 + 1e-12)
def legb(X, d):
    """ball values of P_0..P_d at the balls X: shape X.shape + (d + 1,)"""
    P = [B(np.ones(X.m.shape, LD)), X]
    for k in range(2, d + 1): P.append((X * P[-1] * LD(2 * k - 1) - P[-2] * LD(k - 1)) * B.f(LD(1) / LD(k)))
    return B(np.stack([p.m for p in P], -1), np.stack([p.r for p in P], -1))

def bfields(S, e, x, T, k=0, ab=None, dl=(0., 0.)):
    """ball values of the fields (order k) at the xi nodes x (extended, in [bx_e, bx_e+1]) times the rows T (nc, nt, t = nth th / pi, each row inside one cell of the merged theta mesh):
    list of NF balls (nc, nx, nt); and sup bounds (nc,) per field of the polynomial (spline) part times e^-2x and of the explicit part, for the Taylor remainder"""
    p = S.p; I = np.arange(e, e + p + 1); nc, nt = T.shape; nx = len(x); Bx = [v[0] for v in basis(S.tx, p, np.array([e + p]), x[None], 3)]
    pi_ = B.f(ld([gmpy2.mpfr(S.nth) / gmpy2.const_pi()])[0]); ps = [B(LD(1)), pi_, pi_ * pi_]; tab = {}; mid = T.mean(1)
    for l in {S.lev[i] for i in I}:
        K = S.K[l]; j = np.searchsorted(K, mid.astype(float)) - 1; assert (K[j] <= T.min(1)).all() and (T.max(1) <= K[j + 1]).all(), 'row across a flow cell'; tab[l] = (j[:, None] - p + np.arange(p + 1), basis(K, p, j, T, 3))
    ref = S.u[k][I[p // 2]][0][tab[S.lev[I[p // 2]]][0][:, p // 2]]; rp = lambda v: np.repeat(v, nt, 0)[:, :, None]; A = []
    for l in range(3):
        Y = []
        for i in I: c = B.f(S.u[k][i][0][tab[S.lev[i]][0]] - ref[:, None]); Y.append(dot(tab[S.lev[i]][1][l].re(nc * nt, 1, p + 1), B(rp(c.m), rp(c.r))))
        A.append(B(np.stack([v.m[:, 0, 0] for v in Y]), np.stack([v.r[:, 0, 0] for v in Y])) * ps[l])
    D = lambda i, l: dot(Bx[i], A[l]).re(nx, nc, nt).T(1, 0, 2); d = {m: D(*m) for m in ((1, 0), (0, 1), (2, 0), (0, 2), (1, 1))}
    ex = lambda v: B(v.m[None, :, None], v.r[None, :, None]); M = expo(x, -1); E = expo(x, 1); M3 = ex(M * M * M); e2 = ex(M * M); X = ex(B(x)); Mx, Ex = ex(M), ex(E)
    sp = [d[1, 0], d[0, 1], d[2, 0] + d[0, 2], d[1, 1] - d[0, 1], d[0, 2] - d[2, 0] + d[1, 0] * LD(2)]; F = [v * e2 for v in sp]
    x0, x1 = ab if ab else (S.bx[e], S.bx[e + 1]); sup = [lsum(v, *dl) * np.exp(-2 * x0) * (1 + 1e-9) for v in sp]; cf = 12 * (1 + abs(x1)) * np.exp(-x0) * (1 + 1e-9)
    if k == 0:
        Sn, Cs = trig(T, S.nth); et = lambda v: B(v.m[:, None, :], v.r[:, None, :]); Sn, Cs = et(Sn), et(Cs)
        F[0] = F[0] + (Mx - M3 + X * M3 * LD(2)) * Sn; F[1] = F[1] + (Mx - M3 - X * M3 * LD(2)) * Cs; F[2] = F[2] + M3 * Sn * LD(4); F[3] = F[3] + X * M3 * Cs * LD(4); F[4] = F[4] + (X * LD(8) - LD(4)) * M3 * Sn
        one = B(np.ones((nc, 1, nt), LD)); F += [Mx * one, Ex * one, Mx * Sn, Mx * Cs]; sup = [s + cf for s in sup] + [np.exp(-x0) * 1.01 + np.zeros(nc), np.exp(x1) * 1.01 + np.zeros(nc)] + [np.exp(-x0) * 1.01 + np.zeros(nc)] * 2
    else: z = B(np.zeros((nc, nx, nt), LD)); F += [z] * 4; sup += [np.zeros(nc)] * 4
    return F, np.array(sup)

def cbfields(S, e, x, T, ab, dl, hh, ht, n, nt):
    """ball values of the cell fields at x (x) rows T, and per field and row a bound R >= sup |c - c_T| over the sub-rectangle, c_T a polynomial of degree <= 2 max(p, n + 1) in x and
    <= 3 max(p, nt) in t: every e^ax, sin, cos of the explicit part (and e^2x of r2) replaced by its Taylor polynomial (degrees n, nt) at the centre, the spline part exact.
    Unscaled field u_a (a = x, t, xx + tt, A, 2 Bh) = P_a + rho_a, |rho_a| <= R1 = 3.3 (rem_x + rem_t) cfu (cfu >= the sum of |terms| of the explicit part without its trig factor,
    each term const x^j e^(+-x) trig), sup |u_a| <= Sa = sup_a(scaled) e^2x1;  products: |ab - a_T b_T| <= R_a S_b + (S_a + R_a) R_b, |cos 2t - (c_T^2 - s_T^2)|, |sin 2t - 2 s_T c_T| <= 5 rem_t"""
    F, sup = bfields(S, e, x, T, 0, ab, dl); x0, x1 = ab; nc = T.shape[0]; E2 = expo(x, 2); E2 = B(E2.m[None, :, None], E2.r[None, :, None]); U = [F[a] * E2 for a in range(5)]
    Sn, Cs = trig(T, S.nth); Sn, Cs = B(Sn.m[:, None, :], Sn.r[:, None, :]), B(Cs.m[:, None, :], Cs.r[:, None, :]); C2 = Cs * Cs - Sn * Sn; S2 = Sn * Cs * LD(2); Bh = U[4] * LD(.5)
    G = [E2 * B(np.ones((nc, 1, len(T[0])), LD)), U[0] * U[0] + U[1] * U[1], U[2], U[3] * C2 - Bh * S2, U[3] * S2 + Bh * C2]
    rx, rt = rem(3 * hh * 1.01, n), rem(ht * 1.01, nt); ef = np.exp(2 * x1) * 1.01; R = 3.3 * (rx + rt) * 12 * (1 + abs(x1)) * np.exp(-x0) * ef; Sa = sup[:5] * ef; t2 = 5 * rt
    Rz = R + (Sa[3] + R) * t2 + R / 2 + (Sa[4] + R) / 2 * t2
    return G, np.array([np.full(nc, 1.1 * rx * ef), (2 * Sa[0] + R) * R + (2 * Sa[1] + R) * R, np.full(nc, R), Rz, Rz])

def tau(S, bx, bt, A, k=0, tol=1e-24, els=None, say=True, cell=False):
    """tau[f, i, j] >= sup over the fem element (i, j) of |field f - surrogate|; the fem xi lines bx must lie in [0, bx_flow[-1]]"""
    assert 0 <= bx[0] and bx[-1] <= S.bx[-1] and bt[0] <= 0 and bt[-1] >= np.pi
    p = S.p; d = A.shape[-1] - 1; out = np.zeros(A.shape[:3]); pi_ = B.f(ld([gmpy2.const_pi()])[0]); nth = LD(S.nth); t0 = time.time(); tl = bt.astype(LD) * LD(S.nth) / (LD(3.14159265358979323846264338327950288)); fx = S.bx
    for i in (range(len(bx) - 1) if els is None else els):
        for e in range(len(fx) - 1):
            a, b = max(fx[e], bx[i]), min(fx[e + 1], bx[i + 1])
            if b <= a: continue
            I = np.arange(e, e + p + 1); t = np.unique(np.concatenate([S.ms[l] for l in {S.lev[q] for q in I}])); rows = []
            for j in range(len(bt) - 1):
                for c in range(len(t) - 1):
                    lo, hi = max(LD(t[c]), tl[j] - LD(1e-15)), min(LD(t[c + 1]), tl[j + 1] + LD(1e-15))
                    if hi > lo: rows.append((j, lo, hi))
            J0 = np.array([r[0] for r in rows]); L0 = np.array([r[1] for r in rows], LD); H0 = np.array([r[2] for r in rows], LD); hh = (b - a) / 2; ht = float((H0 - L0).max()) / 2 * np.pi / S.nth
            # rows grouped by the bucket of their node rounding (a sliver row, width ~1e-15 from the slack, would otherwise inflate dt for all rows)
            bk = np.array([bucket(2. ** -64 * (3 * S.nth + 1) * 1.01 / float((h - l) / 2)) for l, h in zip(L0, H0)])
            for g in np.unique(bk):
                jj, lo, hi = J0[bk == g], L0[bk == g], H0[bk == g]
                n = deg(3 * hh * 1.01, tol); nt = deg(ht * 1.01, tol); Nx = p + n + 1; Nt = max(p, nt, d) + 1
                if cell: Nx, Nt = 2 * max(p, n + 1) + 1, max(3 * max(p, nt), d) + 1
                gx, gt = gauss(Nx)[0], gauss(Nt)[0]
                # node rounding in the reference coordinates of [a, b] and of each row [lo, hi]: |fl(m + h g) - (m + h g)| <= 2^-64 (|m| + 2 h + |x|) (1.01)
                dx = 2. ** -64 * (3 * max(abs(a), abs(b)) + 2 * hh) * 1.01 / hh; dt = 2. ** -64 * (3 * S.nth + 1) * 1.01 / float((hi - lo).min() / 2)
                if say == 2: print(i, e, Nx, Nt, n, nt, dx, dt, flush=True)
                ex, et = lerr(Nx, bucket(dx))[1], lerr(Nt, bucket(dt))[1]
                x = (LD(a) + LD(b)) / 2 + (LD(b) - LD(a)) / 2 * gx; T = ((lo + hi) / 2)[:, None] + ((hi - lo) / 2)[:, None] * gt[None]; F, sup = cbfields(S, e, x, T, (a, b), (dx, dt), hh, ht, n, nt) if cell else bfields(S, e, x, T, k, (a, b), (dx, dt))
                # surrogate at the nodes, in balls: reference coordinates by the exact affine maps
                Xr = (B(x) - (B(LD(bx[i])) + B(LD(bx[i + 1]))) * LD(.5)) * B.f(LD(2) / (LD(bx[i + 1]) - LD(bx[i]))) * B(LD(1), 4 * UL); Th = B(T) * pi_ * B.f(LD(1) / nth)
                Yr = (Th - (B(LD(bt[jj])) + B(LD(bt[jj + 1]))).re(-1, 1) * LD(.5)) * B.f((LD(2) / (LD(bt[jj + 1]) - LD(bt[jj]))))[:, None] * B(LD(1), 4 * UL); PX, PY = legb(Xr, d), legb(Yr, d)
                ru = 3 * (rem(3 * hh * 1.01, n) + rem(ht * 1.01, nt)) * 1.1 * (1 + (Nx ** 2 + Nx * ex) * (Nt ** 2 + Nt * et))
                if cell: ru = (1 + (Nx ** 2 + Nx * ex) * (Nt ** 2 + Nt * et)) * 1.01           # sup |c - c~| <= lsum(I_N (c - c~)) + sup |I_N rho| + sup |rho|, sup[f] = R >= sup |rho|
                for f in range(len(A)):
                    cf = B(A[f, i][jj].astype(LD)); Ct = dot(dot(PX, cf), PY.T(0, 2, 1))           # (rows, Nx, Nt)
                    v = lsum(F[f] - Ct, dx, dt) + ru * sup[f]; np.maximum.at(out[f, i], jj, v)
        nm = CNAMES if cell else NAMES
        if say and (i % 10 == 0 or els is not None): print('  fem xi %d (r %.3g): %s  %.0f s' % (i, np.exp(bx[i]), ' '.join('%s %.1e' % (nm[f], out[f, i].max()) for f in range(len(A))), time.time() - t0), flush=True)
    return out

if __name__ == '__main__':
    import resid; from flow import Base
    if sys.argv[1] == 'coef':
        S = resid.Stored(sys.argv[2]); Fl = Base(sys.argv[3]); m = np.load(sys.argv[4]); bx, bt = m['bx'], m['bt']; d = int(sys.argv[6]) if len(sys.argv) > 6 else 10; t0 = time.time()
        A = surr(Fl, bx, bt, d); print('mesh %d x %d, d %d, surrogates %.0f s' % (len(bx) - 1, len(bt) - 1, d, time.time() - t0), flush=True); tu = tau(S, bx, bt, A)
        np.savez(sys.argv[5], A=A, tau=tu, bx=bx, bt=bt, d=d); print('tau max per field:', ' '.join('%s %.2e' % (NAMES[f], tu[f].max()) for f in range(NF)), '%.0f s' % (time.time() - t0))
    if sys.argv[1] == 'cellcoef':
        S = resid.Stored(sys.argv[2]); Fl = Base(sys.argv[3]); m = np.load(sys.argv[4]); bx, bt = m['bx'], m['bt']; d = int(sys.argv[6]) if len(sys.argv) > 6 else 10; t0 = time.time()
        els = None if len(sys.argv) <= 7 else [int(v) for v in sys.argv[7].split(',')]
        A = surr(Fl, bx, bt, d, fun=cfields); print('cell fields: mesh %d x %d, d %d, surrogates %.0f s' % (len(bx) - 1, len(bt) - 1, d, time.time() - t0), flush=True); tu = tau(S, bx, bt, A, cell=True, els=els)
        np.savez(sys.argv[5], A=A, tau=tu, bx=bx, bt=bt, d=d); print('tau max per field:', ' '.join('%s %.2e' % (CNAMES[f], tu[f].max()) for f in range(len(A))), '%.0f s' % (time.time() - t0))
