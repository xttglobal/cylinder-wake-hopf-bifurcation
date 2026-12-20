# NUMERICAL: element kernel of the certificate.  psi C^1 of degree p (Hermite + bubbles), H and p C^0 of degree p - 1, first-order least squares,
# bubbles eliminated per element, skeleton by CHOLMOD.  Run with LD_PRELOAD=runs/shim.so OMP_NUM_THREADS=cores OMP_WAIT_POLICY=passive
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import os, sys, time, warnings, numpy as np, scipy.linalg as sl
warnings.filterwarnings('ignore'); sys.path.insert(0, 'tools')
import cvxopt, cvxopt.cholmod as ch, chsolve
from numpy.polynomial import polynomial as Po, legendre as Le
ch.options['supernodal'] = 2; say = lambda *a: print(*a, flush=True)

def local1(p, x, h=1.):
    """1-d reference shapes on [0,1]: C^1 (val0, slope0, val1, slope1, bubbles) and C^0 of degree p - 1 (val0, val1, bubbles); arrays [der][shape, point]"""
    leg = lambda n: Po.Polynomial(Le.leg2poly([0] * n + [1]))(Po.Polynomial([-1, 2])).coef; X = [0, 1]; Y = [1, -1]; m = Po.polymul
    c1 = [[1, 0, -3, 2], [0, 1, -2, 1], [0, 0, 3, -2], [0, 0, -1, 1]] + [16 * m(m(m(X, X), m(Y, Y)), leg(n)) for n in range(p - 3)]; c0 = [Y, X] + [4 * m(m(X, Y), leg(n)) for n in range(p - 2)]
    ev = lambda cs, d: np.array([Po.polyval(x, Po.polyder(c, d) if d else c) * np.ones_like(x) for c in cs]); return [ev(c1, d) for d in range(3)], [ev(c0, d) for d in range(2)]

class Fem:
    def __init__(s, flow, bx, bt, par, kap, p=5, q=None, lam=None, adj=False, chunk=512):
        s.flow, s.bx, s.bt, s.par, s.kap, s.p, s.lam, s.adj, s.chunk = flow, bx, bt, par, kap, p, lam or flow.lam, adj, chunk; s.q = q = q or p + 2; s.nx, s.nt = nx, nt = len(bx) - 1, len(bt) - 1
        g, w = Le.leggauss(q); s.g, s.w = (g + 1) / 2, w / 2; s.c1, s.c0 = local1(p, s.g); s.n1, s.n0 = p + 1, p; s.hx, s.ht = np.diff(bx), np.diff(bt)
        s.x = (bx[:-1, None] + s.hx[:, None] * s.g).ravel(); s.t = (bt[:-1, None] + s.ht[:, None] * s.g).ravel(); P = flow(s.x, s.t); s.P = P; s.LP = P['xx'] + P['tt']; s.number()
        n1, n0 = s.n1, s.n0; bub1 = [i * n1 + j for i in range(4, n1) for j in range(4, n1)]; bub0 = [i * n0 + j for i in range(2, n0) for j in range(2, n0)]; a, b = n1 * n1, n0 * n0
        s.nl = a + 2 * b; s.B = np.array(bub1 + [a + i for i in bub0] + [a + b + i for i in bub0]); s.S = np.setdiff1d(np.arange(s.nl), s.B); s.els = [(e, min(e + chunk, nx * nt)) for e in range(0, nx * nt, chunk)]
    def number(s):
        """global numbers of the local shapes, -1 = constrained"""
        nx, nt, p, e = s.nx, s.nt, s.p, s.par == 'e'
        def one(n, per, nb):                                                           # 1-d dofs: per per node, nb bubbles per element
            loc = np.zeros((n, 2 * per + nb), int)
            for d in range(per): loc[:, d], loc[:, per + d] = np.arange(n) * (per + nb) + d, (np.arange(n) + 1) * (per + nb) + d
            for d in range(nb): loc[:, 2 * per + d] = np.arange(n) * (per + nb) + per + d
            return loc, n * (per + nb) + per
        (Xa, Na), (Ta, Ma), (Xb, Nb), (Tb, Mb) = one(nx, 2, p - 3), one(nt, 2, p - 3), one(nx, 1, p - 2), one(nt, 1, p - 2)
        A = np.arange(Na * Ma).reshape(Na, Ma); ends = lambda M, v: [0, M - v] if M else []
        for j in ((1, Ma - 1) if e else (0, Ma - 2)): A[:, j] = -1                                                # axes: psi_t = 0 (even), psi = 0 (odd)
        A[Na - 2:] = -1; A[:2] = -1
        if e: A[0, np.arange(0, Ma, p - 1)] = 0                                                                     # constant on the wall: the value dofs of xi = 0 share number 0
        F = lambda odd: np.arange(Nb * Mb).reshape(Nb, Mb)
        H, Q = F(0), F(0); H[Nb - 1] = -1; Q[Nb - 1] = -1; O = Q if e else H; O[:, 0] = O[:, Mb - 1] = -1
        off = [0, Na * Ma, Na * Ma + Nb * Mb]; sh = lambda G, X, T, o: np.where((g := G[X[:, None, :, None], T[None, :, None, :]]) >= 0, g + o, -1).reshape(nx * nt, -1)
        g = np.hstack([sh(A, Xa, Ta, 0), sh(H, Xb, Tb, off[1]), sh(Q, Xb, Tb, off[2])]); u, inv = np.unique(g, return_inverse=True); s.gm = inv.reshape(g.shape) - 1; assert u[0] == -1; s.N = len(u) - 1
        s.con = s.gm[0, 0] if e else None
    def tab(s, e0, e1):
        """(G0, G1, V): element matrices (elements, 3 q^2, local shapes), weights included; dual stress G = G0 + mu G1"""
        e = np.arange(e0, e1); ix, it = e // s.nt, e % s.nt; q = s.q; a, b = s.hx[ix], s.ht[it]; one = np.ones_like(a); lam, k = s.lam, 1 / np.sqrt(s.kap)
        def shp(c, d, h, herm):                                                        # d-th derivative scaled; slopes carry the factor h
            f = np.repeat((c[d][None] / h[:, None, None]**d), 1, 0); f = f.copy()
            if herm: f[:, 1] *= h[:, None]; f[:, 3] *= h[:, None]
            return f
        pr = lambda X, T: np.einsum('eix,ejt->extij', X, T).reshape(len(e), q * q, -1)
        A = [shp(s.c1, d, a, 1) for d in range(3)]; B = [shp(s.c1, d, b, 1) for d in range(3)]; C = [shp(s.c0, d, a, 0) for d in range(2)]; D = [shp(s.c0, d, b, 0) for d in range(2)]
        I, J = ix[:, None] * q + np.arange(q), it[:, None] * q + np.arange(q); pk = lambda M: M[I[:, :, None], J[:, None, :]].reshape(len(e), -1, 1); er = np.exp(s.x[I])[:, :, None] * np.ones(q); er = er.reshape(len(e), -1, 1)
        W = np.sqrt((s.w[:, None] * s.w).ravel()[None, :, None] * (a * b)[:, None, None]); fx, ft, L = pr(A[1], B[0]), pr(A[0], B[1]), pr(A[2], B[0]) + pr(A[0], B[2]); H0, Hx, Ht = pr(C[0], D[0]), pr(C[1], D[0]), pr(C[0], D[1])
        Px, Pt, Om = lam * pk(s.P['x']) / er**2, lam * pk(s.P['t']) / er**2, lam * pk(s.LP) / er**2; n, a1, b1 = len(e), s.n1**2, s.n0**2; Q = q * q; G0 = np.zeros((n, 3 * Q, s.nl)); G1 = np.zeros_like(G0); V = np.zeros((n, 3 * Q, a1))
        if not s.adj: r = L / er, k * (Pt * L + Om * ft), -k * (Px * L + Om * fx)
        else: r = L / er + er * (Pt * fx - Px * ft), -k * Om * ft, k * Om * fx
        for i in range(3): G0[:, i * Q:(i + 1) * Q, :a1] = W * r[i]
        G0[:, :Q, a1:a1 + b1] = W * er * H0; G0[:, Q:2 * Q, a1:a1 + b1] = k * W * Hx; G0[:, 2 * Q:, a1:a1 + b1] = k * W * Ht; G0[:, Q:2 * Q, a1 + b1:] = -k * W * Ht; G0[:, 2 * Q:, a1 + b1:] = k * W * Hx
        G1[:, Q:2 * Q, :a1] = k * W * fx; G1[:, 2 * Q:, :a1] = k * W * ft; V[:, :Q] = W * L / er; rk = np.sqrt(s.kap); V[:, Q:2 * Q] = rk * W * fx; V[:, 2 * Q:] = rk * W * ft; return G0, G1, V
    def dlam(s, e0, e1):
        """derivative of the stress of psi in lambda (affine base flow: U + lam U'): element matrix on the psi shapes"""
        f = s.flow; d = f.der(s.x, s.t) if not hasattr(s, 'dP') else s.dP; s.dP = d; P, L, l = s.P, s.LP, s.lam; new = {k: P[k] + l * d[k] for k in P}; s.P, s.LP, s.lam = new, new['xx'] + new['tt'], 1.; G0 = s.tab(e0, e1)[0]; s.P, s.LP, s.lam = P, L, l; s.lam = 0.; Z = s.tab(e0, e1)[0]; s.lam = l; return (G0 - Z)[:, :, :s.n1**2]
    # linear algebra -----------------------------------------
    def factor(s, mu, static=False, extra=None, ridge=0., price=0., mass=0.):
        """Cholesky of G*G + ridge^2 V*V; static: only (H, p), real part of the problem; extra = (weight, dofs, vector): adds weight * q q* on a few skeleton dofs"""
        t = time.time(); s.static = static; a1 = s.n1**2; s.mu = mu; s.fB, s.fW = [], []; I, J, A = [], [], []; gS = s.gm[:, s.S]; bad = s.gm < 0
        for e0, e1 in s.els:
            G0, G1, V = s.tab(e0, e1); G = G0 + mu * G1 if not static else G0; G = np.where(bad[e0:e1, None, :], 0, G)
            if static: G[:, :, :a1] = 0
            M = np.swapaxes(G.conj(), 1, 2) @ G
            if ridge:
                assert not static
                v = np.where(bad[e0:e1, None, :a1], 0., V*ridge)
                if mass:
                    v[:, s.q**2:] *= np.hypot(1., mass/(np.sqrt(s.kap)*ridge))
                M[:, :a1, :a1] += np.swapaxes(v, 1, 2) @ v
            if price:
                idx = np.arange(s.nl)
                M[:,idx,idx] *= 1 + price
            BB, BS, SS = M[:, s.B[:, None], s.B], M[:, s.B[:, None], s.S], M[:, s.S[:, None], s.S]
            if static: k = (s.p - 3)**2; BB[:, range(k), range(k)] = 1.
            iB = np.linalg.inv(BB); Wm = iB @ BS; SS = SS - np.swapaxes(BS.conj(), 1, 2) @ Wm; s.fB.append(iB); s.fW.append(Wm); g = gS[e0:e1]; i, j = np.broadcast_to(g[:, :, None], SS.shape), np.broadcast_to(g[:, None, :], SS.shape); m = (i >= j) & (j >= 0)
            assert s.N < 2**31
            I.append(i[m].astype(np.int32)); J.append(j[m].astype(np.int32)); A.append(SS[m])
        I = np.concatenate(I); J = np.concatenate(J); A = np.concatenate(A)
        sk = np.unique(gS[gS >= 0]) if not static else np.unique(I[abs(A) > 0])
        s.sk = sk; new = np.full(s.N, -1); new[sk] = np.arange(len(sk)); s.new = new
        ids = new.astype(np.int32)
        I = ids[I]; J = ids[J]
        if static:
            m = (I >= 0) & (J >= 0)
            I = I[m]; J = J[m]; A = A[m]
        ty = 'd' if static else 'z'
        av = cvxopt.matrix(A, tc=ty); del A
        iv = cvxopt.matrix(I.astype(np.int64), tc='i'); del I
        jv = cvxopt.matrix(J.astype(np.int64), tc='i'); del J
        S = cvxopt.spmatrix(av, iv, jv, (len(sk),) * 2, ty)
        del av, iv, jv
        s.F = ch.symbolic(S); t1 = time.time(); ch.numeric(S, s.F); s.nnz = len(S); say('   factor: N %d skeleton %d nnz %d  assembly %.0f s, factor %.0f s' % (s.N, len(sk), s.nnz, t1 - t, time.time() - t1))
    def load(s, fun, n, ty=complex):
        """right-hand side: fun(e0, e1) -> (elements, local shapes, n); returns (skeleton rhs, list of bubble parts)"""
        R = np.zeros((s.N + 1, n), ty); b = []
        for c, (e0, e1) in enumerate(s.els):
            f = np.where(s.gm[e0:e1, :, None] < 0, 0, fun(e0, e1))
            if s.static: f[:, :s.n1**2] = 0
            fb = f[:, s.B]; b.append(fb); np.add.at(R, s.gm[e0:e1][:, s.S], f[:, s.S] - np.swapaxes(s.fW[c].conj(), 1, 2) @ fb)
        return R[:-1][s.sk], b
    def solve(s, rhs):
        """local coefficient arrays, one (elements, local shapes, n) per chunk"""
        R, b = rhs; Y = csolve(s.F, R); X = np.zeros((s.N + 1, R.shape[1]), R.dtype); X[s.sk] = Y; out = []
        for c, (e0, e1) in enumerate(s.els):
            x = X[s.gm[e0:e1]]; x[s.gm[e0:e1] < 0] = 0; x[:, s.B] = s.fB[c] @ b[c] - s.fW[c] @ x[:, s.S]; x[s.gm[e0:e1] < 0] = 0; out.append(x)
        return out

    def lsq(s, mu, fun, n, refine=2, verbose=False):
        """argmin ||fun - G_mu x|| with refinement through the element-wise residual (corrected normal equations)"""
        X = None; ty = float if s.static else complex; a1 = s.n1**2
        for i in range(refine + 1):
            nr = [0.]
            def ld(e0, e1):
                G0, G1, _ = s.tab(e0, e1); G = G0 if s.static else G0 + mu * G1; f = fun(e0, e1)
                if s.static: G = G.copy(); G[:, :, :a1] = 0
                if X is not None: f = f - G @ X[e0 // s.chunk]
                nr[0] += (abs(f)**2).sum(); return np.swapaxes(G.conj(), 1, 2) @ f
            D = s.solve(s.load(ld, n, ty)); X = D if X is None else [a + b for a, b in zip(X, D)]
            if verbose: say('      refinement %d: ||f - G x|| before the step %.6e  size of the step %.2e of %.2e' % (i, np.sqrt(nr[0]), *(np.sqrt(sum((abs(a)**2).sum() for a in Z)) for Z in (D, X))))
        return X

def csolve(F, R):
    """(factor)^-1 R in place, by blocks: cvxopt computes byte offsets into the right side in 32 bits"""
    if os.environ.get('CSOLVE') != 'cvx': return chsolve.solve(F, R)                # one supernodal pass per block of columns
    k = max(1, 10**8 // (16 * max(1, len(R))))
    for i in range(0, R.shape[1], k): Y = cvxopt.matrix(np.asfortranarray(R[:, i:i + k])); ch.solve(F, Y); R[:, i:i + k] = np.array(Y)
    return R

# cells and rows ----------------------------------------------
def rates(om, lam, eta, th): de = 2 * eta * th * om / lam**2; return de, de * om - de**2 * lam**2 / (4 * eta)
def grid(Fl, hx=.12, ht=.06, hT=.2, hr=4., rmax=100., tw=.6, gx=.2, gw=None, rw=0., wall=None):
    """xi lines: spacing below min(hx, hr / r) for r < rmax, gw for rmax <= r < rw (the near-far wake, where the cells need short elements), gx beyond;  theta lines: below ht for theta < tw, growing to hT;  base lines kept.
    wall = (r1, hw, t0, t1, htw): also xi spacing below hw for r < r1 and theta spacing below htw for t0 <= theta <= t1 (the wall zone)"""
    def ref(br, h):
        out = [br[0]]
        for a, b in zip(br[:-1], br[1:]): n = int(np.ceil((b - a) / min(h(a), h(b)) - 1e-9)); out += list(a + (b - a) * np.arange(1, n + 1) / n)
        return np.array(out)
    r1, hw, t0, t1, htw = wall or (0, 1, 0, -1, 1)
    return (ref(Fl.bx, lambda x: min(hx, hr * np.exp(-x), hw if np.exp(x) < r1 else 9) if np.exp(x) < rmax else gw if np.exp(x) < rw else gx),
            ref(Fl.bt, lambda t: min(hT, ht + .25 * max(0, t - tw), htw if t0 <= t <= t1 else 9)))
def split(bx, bt, sub, rr=(2., 60.), tt=.25):
    """solve mesh finer than the cell mesh: the xi-intervals with r in rr and the theta-intervals below tt get extra lines at the relative positions sub; returns lines and the indices of the cell lines"""
    def one(b, sel):
        out, ix = [b[0]], [0]
        for a, c in zip(b[:-1], b[1:]):
            if sel(a, c): out += [a + (c - a) * u for u in sub]
            out.append(c); ix.append(len(out) - 1)
        return np.array(out), np.array(ix)
    (fx, cx), (ft, ct) = one(bx, lambda a, c: np.exp(c) > rr[0] and np.exp(a) < rr[1]), one(bt, lambda a, c: a < tt)
    return fx, ft, cx, ct
def poinc(M=14, n=40):
    """mu[m] = min int u'^2 / int u^2 over u on (0,1) orthogonal to polynomials of degree <= m (float; m = 0: pi^2, m = 1: 4 pi^2)"""
    g, w = Le.leggauss(n + 2); B = np.array([np.sqrt(2 * i + 1) * Le.legval(g, [0] * i + [1]) for i in range(n)]); D = np.array([2 * np.sqrt(2 * i + 1) * Le.legval(g, Le.legder([0] * i + [1])) for i in range(n)]); K = (D * w / 2) @ D.T
    return np.array([np.linalg.eigvalsh(K[m + 1:, m + 1:])[0] for m in range(M)])
class Cells:
    """Cells Q of the half strip with N = iso + tracefree(z), N v.v <= sum |Lambda_j v|^2 + (1 - eta - c) |grad v|^2 on each.  Unions of elements: the mean of v (Poincare, pi^2);
    a single element that is still too large: the moments of v against polynomials of degree mx, mt:  N v.v <= (N + (N - Nm)^2 / tau) Pv.Pv + (d + tau) |v - Pv|^2"""
    MU = np.array([9.869604, 39.478378, 87.862614, 150.894114, 225.504989, 310.193242, 404.344930, 507.719920, 620.217298, 741.785183, 872.388291, 1011.996752,
                   1160.582495, 1318.118266])   # verified lower bounds of M(m), m <= 13 (tools/poinc.py; control: 1.001 x the floats fails)
    MUP = np.array([9.869604, 39.478417, 80.762914, 132.869847, 195.324774, 267.817247, 350.124880, 442.078832, 543.545597])
    # certified lower bounds of the projection constant M'(m) = min int v'^2 / int |v - Pi_m v|^2, m <= 8 (proof/projpoinc.py; control: 1.000001 z^2 fails).
    # This, not MU, is the constant of the cell remainder bound (Section 14.1 of the paper); MU is kept only as a heuristic for choosing degrees.
    def __init__(s, F, om, eta=.35, th=.5, c=.3, mcap=99, cx=None, ct=None, loss=0., safety=0., upper=None, rotation=None, weight=None):
        """cx, ct: indices of the lines of F.bx, F.bt that cells may use (default all): the rows then live on a coarser mesh than the solves"""
        lam, P = F.lam, F.P; de, kap = rates(om, lam, eta, th)
        if weight is not None: kap = weight
        s.de, s.kap, s.c = de, kap, c; assert abs(kap - F.kap) < 1e-12; er = np.exp(F.x)[:, None]; q = F.q; W = np.outer((F.hx[:, None] * F.w).ravel(), (F.ht[:, None] * F.w).ravel())
        if rotation is not None: s.de = de = rates(om, lam, eta, rotation)[0]
        U2 = (P['x']**2 + P['t']**2) / er**2; m = de * om - de**2 * lam**2 * U2 / (4 * eta) - de * lam * abs(F.LP) / er**2 / 2; z = -lam * ((P['xt'] - P['t']) + .5j * (P['tt'] - P['xx'] + 2 * P['x'])) * np.exp(2j * F.t); iso = -er**2 * (m - c * kap - loss); top = abs(z) + iso
        s.bad, s.n, st, s.cells = [], 0, [(0, F.nx, 0, F.nt)], []; bx, bt = F.bx, F.bt; lim = 1 - eta - c; rows = [[] for _ in range(F.nx * F.nt)]; s.poly = {}; s.pc = {}; s.mxt = {}; nj = 0; s.w, s.e = [], []; s.mom = 0; leg = np.array([np.sqrt(2 * i + 1) * Le.legval(2 * F.g - 1, [0] * i + [1]) for i in range(len(s.MU))])
        cx = np.arange(F.nx + 1) if cx is None else np.asarray(cx); ct = np.arange(F.nt + 1) if ct is None else np.asarray(ct); lg = lambda u: np.array([np.sqrt(2 * i + 1) * Le.legval(2 * u - 1, [0] * i + [1]) for i in range(len(s.MU))])
        s.loss=loss
        s.eta=eta
        s.choice=dict(eta=eta,th=th,c=c,mcap=mcap,cx=cx,ct=ct,loss=loss,safety=safety,rotation=rotation,weight=weight)
        lim-=safety
        while st:
            i0, i1, j0, j1 = st.pop(); k = np.s_[i0 * q:i1 * q, j0 * q:j1 * q]; d = top[k].max(); kx, kt = cx[(cx > i0) & (cx < i1)], ct[(ct > j0) & (ct < j1)]
            if upper is not None: d=upper[i0:i1,j0:j1].max()
            if d <= 0: s.n += 1; s.cells.append((i0, i1, j0, j1, 0, 0., 0., 0j)); continue
            w, zz, o = W[k], z[k], iso[k]; A = w.sum(); zb, ob = (w * zz).sum() / A, (w * o).sum() / A; dv = abs(zz - zb) + abs(o - ob); sg = np.sqrt((w * dv**2).sum() / A); a, b = bx[i1] - bx[i0], bt[j1] - bt[j0]
            taus = [u for u in (8, 4, 2, 1, .5, .25) if (max(d, 0) + sg * u) * max(a, b)**2 / np.pi**2 <= lim]
            if not taus:
                if not len(kx) and not len(kt):                                            # moments on one cell element (one or more solve elements)
                    best = None
                    for tau in dv.max() * np.array([.25, .5, 1, 2, 4]):
                        mx, mt = [np.searchsorted(s.MU, (d + tau) * u**2 / lim) for u in (a, b)]
                        if max(mx, mt) >= min(len(s.MU), q - 2, mcap + 1): continue
                        if best is None or (mx + 1) * (mt + 1) < best[0]: best = (mx + 1) * (mt + 1), tau, mx, mt
                    if best is None: s.bad.append((round(float(np.exp(bx[i0])), 1), round(float(bt[j0]), 3))); best = 4, dv.max(), 1, 1
                    _, tau, mx, mt = best; lx, lt = lg((F.x[i0 * q:i1 * q] - bx[i0]) / a), lg((F.t[j0 * q:j1 * q] - bt[j0]) / b); B = (lx[:mx + 1, None, :, None] * lt[None, :mt + 1, None, :]).reshape(-1, (i1 - i0) * (j1 - j0) * q * q) / np.sqrt(A); nb = len(B); ww = w.ravel(); ii, rr, im = [(u + dv**2 / tau * (n < 1)).ravel() * ww for n, u in enumerate((o, zz.real, zz.imag))][0], zz.real.ravel() * ww, zz.imag.ravel() * ww
                    S = lambda u: (B * u) @ B.T; M = np.block([[S(ii + rr), S(im)], [S(im), S(ii - rr)]]); l, Y = np.linalg.eigh(M); Y, l = Y[:, l > 0], l[l > 0]; P4 = np.stack([B.T @ (Y[:nb] * np.sqrt(l)), B.T @ (Y[nb:] * np.sqrt(l))], 1).reshape((i1 - i0) * q, (j1 - j0) * q, 2, -1)
                    for u in range(i0, i1):
                        for v in range(j0, j1): e = u * F.nt + v; s.mxt[e] = (mx, mt); s.pc[e] = (i1 - i0, j1 - j0, Y[:nb] * np.sqrt(l / A), Y[nb:] * np.sqrt(l / A)); s.poly[e] = P4[(u - i0) * q:(u - i0 + 1) * q, (v - j0) * q:(v - j0 + 1) * q].reshape(q * q, 2, -1); rows[e] = list(range(nj, nj + len(l)))
                    nj += len(l); s.cells.append((i0, i1, j0, j1, 2, tau, ob, zb)); s.w += [0.] * len(l); s.e += [(0., 0.)] * len(l); s.n += 1; s.mom += 1; continue
                elif (a >= b and len(kx)) or not len(kt): i = kx[min(np.searchsorted(bx[kx], (bx[i0] + bx[i1]) / 2), len(kx) - 1)]; st += [(i0, i, j0, j1), (i, i1, j0, j1)]; continue
                else: j = kt[min(np.searchsorted(bt[kt], (bt[j0] + bt[j1]) / 2), len(kt) - 1)]; st += [(i0, i1, j0, j), (i0, i1, j, j1)]; continue
            s.n += 1; s.cells.append((i0, i1, j0, j1, 1, sg * taus[0], ob, zb)); ob += sg / taus[0]; ph = np.angle(zb) / 2
            for l, e in ((ob + abs(zb), (np.cos(ph), np.sin(ph))), (ob - abs(zb), (-np.sin(ph), np.cos(ph)))):
                if l > 0:
                    for el in (np.arange(i0, i1)[:, None] * F.nt + np.arange(j0, j1)).ravel(): rows[el].append(nj)
                    nj += 1; s.w.append(np.sqrt(l / A)); s.e.append(e)
        s.rows = range(nj); s.el = rows; s.w, s.e, s.F = np.array(s.w), np.array(s.e), F
    def F_(s, e0, e1):
        """(m, f): numbers of the rows living on the elements e0..e1 (padded by n) and their stress, (elements, 3 q^2, rows)"""
        F, q = s.F, s.F.q; e = np.arange(e0, e1); n = len(e); nj = len(s.w); ix, it = e // F.nt, e % F.nt; I, J = ix[:, None] * q + np.arange(q), it[:, None] * q + np.arange(q); K = max(1, max(len(s.el[i]) for i in e)); m = np.full((n, K), nj); a, b = np.zeros((n, q * q, K)), np.zeros((n, q * q, K))
        for i, u in enumerate(e):
            r = s.el[u]; m[i, :len(r)] = r
            if u in s.poly: a[i, :, :len(r)], b[i, :, :len(r)] = s.poly[u][:, 0], s.poly[u][:, 1]
            elif r: a[i, :, :len(r)], b[i, :, :len(r)] = s.w[r] * s.e[r, 0], s.w[r] * s.e[r, 1]
        t = np.broadcast_to(F.t[J][:, None, :], (n, q, q)).reshape(n, -1, 1); er = np.broadcast_to(np.exp(F.x[I])[:, :, None], (n, q, q)).reshape(n, -1, 1); W = np.sqrt((F.w[:, None] * F.w).ravel()[None, :, None] * (F.hx[ix] * F.ht[it])[:, None, None]) / er / np.sqrt(F.kap); c, si = np.cos(t), np.sin(t)
        return m, np.concatenate([0 * a, W * (a * si - b * c), W * (a * c + b * si)], 1)

def reduce(F, C, red):
    """directions of the rows whose V*-norm^2 exceeds red: static least squares in (H, p), real.  Gram = <F_i, F_j> - <G*F_i, (G*G)^-1 G*F_j>"""
    n = len(C.rows); F.factor(0., static=True); G = np.zeros((n, n)); ns = len(F.sk); R = np.zeros((ns + 1, n)); new = np.where(F.new < 0, ns, F.new); new = np.r_[new, ns]; gm = new[F.gm]
    for c, (e0, e1) in enumerate(F.els):
        m, f = C.F_(e0, e1); u = np.unique(m[m < n])
        if not len(u): continue
        f2 = np.zeros((e1 - e0, f.shape[1], len(u)))
        for k in range(m.shape[1]): i = np.nonzero(m[:, k] < n)[0]; f2[i, :, np.searchsorted(u, m[i, k])] = f[i, :, k]
        G0 = F.tab(e0, e1)[0]; g = np.where(F.gm[e0:e1, :, None] < 0, 0, np.swapaxes(G0, 1, 2) @ f2); g[:, :F.n1**2] = 0; fb = g[:, F.B]; gs, inv = np.unique(gm[e0:e1][:, F.S], return_inverse=True); Z = np.zeros((len(gs), len(u)))
        np.add.at(Z, inv.reshape(e1 - e0, -1), g[:, F.S] - np.swapaxes(F.fW[c], 1, 2) @ fb); R[np.ix_(gs, u)] += Z; G[np.ix_(u, u)] += (np.swapaxes(f2, 1, 2) @ f2 - np.swapaxes(fb, 1, 2) @ (F.fB[c] @ fb)).sum(0)
    R = R[:-1]; G -= R.T @ csolve(F.F, R.copy()); w, Y = np.linalg.eigh((G + G.T) / 2); k = w > red; F.Zr = Y[:, ~k]; return Y[:, k], (w[~k].max() if (~k).any() else 0.), w[::-1]

def sweep(F, fun, n):
    """solve (G*G) X = fun and recover X chunk by chunk (only the skeleton part is stored)"""
    ns = len(F.sk); R = np.zeros((ns + 1, n), complex); gm = np.r_[np.where(F.new < 0, ns, F.new), ns][F.gm]; z = lambda e0, e1: np.where(F.gm[e0:e1, :, None] < 0, 0, fun(e0, e1))
    for c, (e0, e1) in enumerate(F.els): f = z(e0, e1); np.add.at(R, gm[e0:e1][:, F.S], f[:, F.S] - np.swapaxes(F.fW[c].conj(), 1, 2) @ f[:, F.B])
    R[-1] = 0; csolve(F.F, R[:-1])
    for c, (e0, e1) in enumerate(F.els):
        f = z(e0, e1); g = F.gm[e0:e1]; x = R[gm[e0:e1]]; x[g < 0] = 0; x[:, F.B] = F.fB[c] @ f[:, F.B] - F.fW[c] @ x[:, F.S]; x[g < 0] = 0; yield c, e0, e1, x

def certify(F, C, mu, red=.05, vb=None, Rmu=0., loc=False):
    """float value of the bound.  Without vb: beta of ||A* v|| >= beta ||v||.  With vb (a mode, list of chunk arrays): K of the bordered operator
    M(v, nu) = (A v + nu B vb, <vb, v>_V), B = d/dmu A; K of Section 14 over |mu' - mu| <= Rmu (nu = ||vb||_V = 1);  x_j = y_j - c_j y_b - s_j y_l with <vb, x_j> = 0, c_j optimal"""
    t = time.time(); Y, th, sp = reduce(F, C, red); Yz = np.vstack([Y, 0 * Y[:1]]); n = Y.shape[1]; t1 = time.time(); F.factor(mu); a1 = F.n1**2; nb = 0 if vb is None else 2; q3 = 3 * F.q**2; n2 = n + nb
    if nb: s = np.sqrt(nV(F, vb, vb).real); vb = [a / s for a in vb]; rv = np.sqrt(sum((abs((G0 + mu * G1) @ vb[c])**2).sum() for c, e in enumerate(F.els) for G0, G1, _ in (F.tab(*e),)))
    def fun(e0, e1):
        G0, G1, V = F.tab(e0, e1); Gs = np.swapaxes((G0 + mu * G1).conj(), 1, 2); o = np.zeros((e1 - e0, F.nl, n2), complex); m, f = C.F_(e0, e1); o[:, :, :n] = (Gs @ f) @ Yz[m]
        if nb: x = vb[e0 // F.chunk]; o[:, :, n:n + 1] = Gs @ (G1 @ x); o[:, :a1, n + 1:] = np.swapaxes(V, 1, 2) @ (V @ x[:, :a1])
        return o
    R, Vg = np.zeros((n2, n2), complex), np.zeros((n2 + 1, n2 + 1), complex)
    for c, e0, e1, x in sweep(F, fun, n2):
        G0, G1, V = F.tab(e0, e1); r = -((G0 + mu * G1) @ x); m, f = C.F_(e0, e1); r[:, :, :n] += f @ Yz[m]; v = np.zeros((e1 - e0, q3, n2 + 1), complex); v[:, :, :n2] = V @ x[:, :a1]
        if nb: r[:, :, n:n + 1] += G1 @ vb[c]; v[:, :, n2:] = V @ vb[c][:, :a1]
        r, v = r.reshape(-1, n2), v.reshape(-1, n2 + 1); R += r.conj().T @ r; Vg += v.conj().T @ v
    t2 = time.time(); cj = np.zeros((1, n))
    if nb:
        l1, l2, r1 = Vg[n2, n], Vg[n2, n + 1].real, R[n, n].real; pj, hj = Vg[n2, :n], R[n, :n]; cj = (np.conj(l1) * pj + hj * l2) / (abs(l1)**2 + r1 * l2); sj = (pj - cj * l1) / l2; T = np.vstack([np.eye(n), -cj, -sj]); cj = cj[None]
        Vg = T.conj().T @ Vg[:n2, :n2] @ T; R = T.conj().T @ R @ T
    Vg = Vg[:n, :n] + cj.conj().T @ cj; e2, W2 = np.linalg.eigvalsh(R[:n, :n]), np.linalg.eigvalsh(Vg); eps, Wn = np.sqrt(e2[-1]), np.sqrt(W2[-1]); d = np.sqrt(1 + C.de**2)
    if nb: a, b_, c_ = C.c - th - eps**2 - d * rv, d * (2 + Rmu) + 2 * Wn * eps, Wn**2; K = (b_ + np.sqrt(b_**2 + 4 * a * c_)) / (2 * a) if a > 0 else np.inf; be = np.hypot(K, 1 + Rmu + rv * K); tx = 'residual of vb %.2e  |c| %.2f  BORDERED K %.2f' % (rv, np.linalg.norm(cj), be)
    else: A_, B_, C_ = Wn**2, d + 2 * Wn * eps, eps**2 + th - C.c; be = (-B_ + np.sqrt(max(0, B_**2 - 4 * A_ * C_))) / (2 * A_); tx = 'BETA %.4f' % be
    if loc and not nb: locate(F, C, mu, Yz, np.linalg.eigh(R[:n, :n])[1][:, -1])
    say('mu %.4f%+.4fi par %s p %d mesh %dx%d N %d kap %.4f c %.2f th %.3f cells %d (bad %d) rows %d -> %d | eps %s W %s | %s | s %.0f %.0f %.0f' % (mu.real, mu.imag, F.par, F.p, F.nx, F.nt, F.N, F.kap, C.c, th, C.n, len(C.bad), len(C.rows), n, np.round(np.sqrt(abs(e2[::-1][:4])), 4), np.round(np.sqrt(W2[::-1][:4]), 3), tx, t1 - t, t2 - t1, time.time() - t2)); return be, sp

def locate(F, C, mu, Yz, y):
    """where the residual of the worst row combination y lives: |r|^2 by part (b, a), by r, by theta, on moment elements (one more sweep, one right side)"""
    g = Yz @ y; q2 = F.q**2; D = np.zeros((F.nx * F.nt, 3))
    def fun(e0, e1): G0, G1, _ = F.tab(e0, e1); m, f = C.F_(e0, e1); return np.swapaxes((G0 + mu * G1).conj(), 1, 2) @ (f @ g[m][:, :, None])
    for c, e0, e1, x in sweep(F, fun, 1):
        G0, G1, _ = F.tab(e0, e1); m, f = C.F_(e0, e1); r = (f @ g[m][:, :, None] - (G0 + mu * G1) @ x)[:, :, 0]; D[e0:e1] = np.stack([(abs(r[:, i * q2:(i + 1) * q2])**2).sum(1) for i in range(3)], 1)
    T = D.sum(); ix, it = np.divmod(np.arange(F.nx * F.nt), F.nt); rr, tt = np.exp(F.bx[ix]), F.bt[it]; mo = np.isin(np.arange(F.nx * F.nt), list(C.poly)); s = D.sum(1) / T
    say('   locate: eps^2 %.4f  parts b %.3f a1 %.3f a2 %.3f  moment elements %.3f | by r %s | by theta %s' % (T, *(D.sum(0) / T), s[mo].sum(), ' '.join('%.0f:%.3f' % (u, s[(rr >= u) & (rr < 3 * u)].sum()) for u in 3.**np.arange(0, 8)), ' '.join('%.1f:%.3f' % (u, s[(tt >= u) & (tt < u + .5)].sum()) for u in np.arange(0, 3.2, .5))))
    top = np.argsort(D.sum(1))[::-1][:8]; say('   locate: top elements (r, theta, share, moment) %s' % ' '.join('(%.1f %.2f %.3f %d)' % (rr[e], tt[e], s[e], mo[e]) for e in top))

def nV(F, x, y): return sum(np.vdot(V @ x[c][:, :F.n1**2], V @ y[c][:, :F.n1**2]) for c, e in enumerate(F.els) for V in (F.tab(*e)[2],))
def mode(F, mu, it=6, x=None, first=3, tol=1e-3):
    """Gauss-Newton for min ||G_mu x|| over (v, H, p, mu) with <v_old, v>_V = 1.  Two solves: y1 = G+ (G1 v_old), y2 = (G*G)^-1 V v_old, x = -nu y1 + s y2, mu <- mu + nu.
    (Plain inverse iteration fails here: at distance d from the eigenvalue least squares amplifies the mode by d / (d^2 + residual^2) only.)"""
    t = time.time(); rr = np.exp(F.bx[:-1])
    if x is None: rng = np.random.default_rng(0); w = rng.normal(size=F.N + 1) * 1.; x = [np.where((F.gm[a:b] >= 0) & ((np.exp(F.bx[np.arange(a, b) // F.nt]) < 6)[:, None]), w[F.gm[a:b]], 0)[:, :, None] + 0j for a, b in F.els]; st = first
    else: st = 0
    def rhs(e0, e1):
        c = e0 // F.chunk; G0, G1, V = F.tab(e0, e1); g = G1 @ x[c]; o = np.zeros((e1 - e0, F.nl, 2), complex); o[:, :, :1] = np.swapaxes((G0 + mu * G1).conj(), 1, 2) @ g; o[:, :F.n1**2, 1:] = np.swapaxes(V, 1, 2) @ (V @ x[c][:, :F.n1**2]); return o
    for i in range(it + st):
        if i == 0 or i > st: F.factor(mu)
        n = np.sqrt(nV(F, x, x).real); x = [a / n for a in x]; y = F.solve(F.load(rhs, 2)); y1, y2 = [a[:, :, :1] for a in y], [a[:, :, 1:] for a in y]; l1, l2 = nV(F, x, y1), nV(F, x, y2); r1 = 0.
        for c, e in enumerate(F.els): G0, G1, _ = F.tab(*e); r1 += (abs(G1 @ x[c] - (G0 + mu * G1) @ y1[c])**2).sum()
        if i < st: nu, s = 0., 1 / l2                                                  # singular vector first, mu fixed
        else: s = 1 / (l2 + abs(l1)**2 / r1); nu = -s * np.conj(l1) / r1
        x = [-nu * a + s * b for a, b in zip(y1, y2)]; n = np.sqrt(nV(F, x, x).real); ch_ = np.sqrt(max(0, 1 - 1 / n**2)); mu = mu + nu; x = [a / n for a in x]; D = np.zeros(F.nx); VD = np.zeros(F.nx)
        for c, e in enumerate(F.els): G0, G1, V = F.tab(*e); j = np.arange(*e) // F.nt; np.add.at(D, j, (abs((G0 + mu * G1) @ x[c])**2).sum((1, 2))); np.add.at(VD, j, (abs(V @ x[c][:, :F.n1**2])**2).sum((1, 2)))
        by = lambda D: ' '.join('%.0f:%.0e' % (u, np.sqrt(D[(rr >= u) & (rr < 3 * u)].sum())) for u in 3.**np.arange(0, 9)); say('   mode %d  mu %+.8f %+.8fi  step %.1e  change %.1e  residual %.3e  proj %.1e | residual by r %s | V norm by r %s | s %.0f' % (i, mu.real, mu.imag, abs(nu), ch_, np.sqrt(D.sum()), np.sqrt(r1), by(D), by(VD), time.time() - t))
        if i >= st and ch_ < tol and abs(nu) < tol: break
    return mu, x, np.sqrt(D.sum())

if __name__ == '__main__':
    from cert import Flow
    from flow import Base
    kw = eval('dict(%s)' % sys.argv[1]); g = lambda n, d: kw.pop(n, d); bn = g('base', 'runs/baseC.npz'); Fl = Base(bn) if {'c', 'cs', 'flow_sha256'} & set(np.load(bn).files) else Flow(bn); bx, bt = grid(Fl, **{n: kw.pop(n) for n in ('hx', 'ht', 'hT', 'hr', 'rmax', 'tw', 'gx', 'gw', 'rw', 'wall') if n in kw}); k, par, job, red = g('k', 1), g('par', 'e'), g('job', 'run'), g('red', .05); ex = {n: kw.pop(n) for n in ('mu', 'it', 'first', 'out', 'vec') if n in kw}; g0 = lambda n, d: ex.get(n, d)
    sub = kw.pop('sub', None); cx = ct = None
    if sub: bx, bt, cx, ct = split(bx, bt, sub, kw.pop('rr', (2., 60.)), kw.pop('tt', .25))
    pr = {n: kw.pop(n) for n in ('eta', 'th', 'c', 'mcap') if n in kw}; pr.update(cx=cx, ct=ct) if sub else None; loc = kw.pop('loc', False); om = k * Fl.mu.imag; kap = rates(om, Fl.lam, pr.get('eta', .35), pr.get('th', .5))[1]; F = Fem(Fl, bx, bt, par, kap, **kw)
    if job == 'mode': mu, x, res = mode(F, g0('mu', 1j * om), it=g0('it', 0), first=g0('first', 3)); out = g0('out', 0); out and np.savez(out, x=np.concatenate(x), mu=mu, bx=bx, bt=bt, p=F.p, lam=F.lam)
    else:
        C = Cells(F, om, **pr); say('mesh %dx%d cells %d with moments %d bad %d rows %d %s' % (F.nx, F.nt, C.n, C.mom, len(C.bad), len(C.rows), C.bad[:5])); u = np.array(list(C.mxt.values()) or [(0, 0)]); say('moment degrees (mx, mt): %s' % ' '.join('%d,%d:%d' % (a, b, ((u[:, 0] == a) & (u[:, 1] == b)).sum()) for a, b in sorted(set(map(tuple, u)))))
        vb = None
        if job == 'bord': z = np.load(g0('vec', 'runs/v1.npz')); x = z['x']; vb = [x[a:b] for a, b in F.els]; assert len(x) == F.nx * F.nt
        if job == 'gram': t = time.time(); Y, th, sp = reduce(F, C, red); say('GRAM G %.4f (k %d par %s kap %.3f c %.2f rows %d, kept %d above red %.2f) s %.0f' % (sp[0], k, par, F.kap, C.c, len(C.rows), Y.shape[1], red, time.time() - t)); say(np.round(sp[:12], 4))
        elif job != 'cells': be, sp = certify(F, C, 1j * om, red, vb, loc=loc); say(np.round(sp[::max(1, len(sp) // 15)], 3))
