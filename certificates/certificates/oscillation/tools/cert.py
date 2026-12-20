# NUMERICAL prototype of the one-sided certificate (Section 14): lower bound beta of ||(i om - L(lam))* v||_{V*} / ||v||_V from direct approximate solves.
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time, warnings, numpy as np, scipy.sparse as sp, scipy.linalg as sl
warnings.filterwarnings('ignore'); sys.path.insert(0, 'tools')
import blas
from scipy.interpolate import BSpline

def basis(br, p, m, q, dmax=3):
    """B-splines of degree p, interior knots of multiplicity m; values at q Gauss points per element"""
    t = np.r_[[br[0]] * (p + 1), np.repeat(br[1:-1], m), [br[-1]] * (p + 1)]; g, w = np.polynomial.legendre.leggauss(q); h = np.diff(br); n = len(t) - p - 1
    x = (br[:-1, None] + h[:, None] * (g + 1) / 2).ravel(); W = (h[:, None] * w / 2).ravel(); S = BSpline(t, np.eye(n), p)
    return x, W, [sp.csr_matrix(np.where(abs(v := (S(x, nu=d) if d else S(x))) > 0, v, 0)) for d in range(dmax)]

def refine(br, h):
    """split the base lines so that the spacing is below h(line)"""
    out = [br[0]]
    for a, b in zip(br[:-1], br[1:]): n = int(np.ceil((b - a) / min(h(a), h(b)) - 1e-9)); out += list(a + (b - a) * np.arange(1, n + 1) / n)
    return np.array(out)
def grids(Fl, hx=.12, ht=.07, hT=.16, hr=3., rmax=100., tw=.6):
    """xi: below hx, and below hr / r for r < rmax;  theta: ht for theta < tw, growing to hT"""
    return refine(Fl.bx, lambda x: min(hx, hr * np.exp(-x)) if np.exp(x) < rmax else 2 * hx), refine(Fl.bt, lambda t: min(hT, ht + .25 * max(0, t - tw)))

class Flow:
    """explicit base flow of base.py at the parameter lam: r sin th + spline"""
    def __init__(s, f, lam=None):
        z = np.load(f); p = int(z['p']); s.bx, s.bt = z['bx'], z['bt']; s.lam, s.L = float(z['lam']), z['bx'][-1]; tx, tt = [np.r_[[b[0]] * p, b, [b[-1]] * p] for b in (z['bx'], z['bt'])]
        c = (z['psi'] + ((lam - s.lam) * z['psi1'] if lam else 0)).reshape(len(tx) - p - 1, -1); s.lam = lam or s.lam; s.d = {}; s.tx, s.tt, s.p, s.c = tx, tt, p, c; s.mu = complex(z['mu'])
    def __call__(s, x, t):
        B = lambda i, j: BSpline(s.tx, s.c, s.p)(x, nu=i) @ BSpline(s.tt, np.eye(s.c.shape[1]), s.p)(t, nu=j).T; r = np.exp(x)[:, None]; S, Co = r * np.sin(t), r * np.cos(t)
        return dict(x=B(1, 0) + S, t=B(0, 1) + Co, xx=B(2, 0) + S, tt=B(0, 2) - S, xt=B(1, 1) + Co)

class Cert:
    def __init__(s, flow, bx, bt, k, par, lam=None, om=None, p=3, q=6, eta=.35, th=.5, c=.3, kap=None, mu=None):
        """par: 'e' / 'o' parity of psi in theta;  th: delta = 2 eta th om /lam^2"""
        s.lam = lam = lam or flow.lam; s.om = om = om or k * flow.mu.imag; s.bx, s.bt, s.par, s.p = bx, bt, par, p; s.c = c
        s.x, s.wx, s.Bx = basis(bx, p, p - 1, q); s.t, s.wt, s.Bt = basis(bt, p, p - 1, q); s.q = q; s.nx, s.nt = s.Bx[0].shape[1], s.Bt[0].shape[1]     # psi: C^1 degree p
        s.Cx, s.Ct = basis(bx, p - 1, p - 1, q, 2)[2], basis(bt, p - 1, p - 1, q, 2)[2]; s.mx, s.mt = s.Cx[0].shape[1], s.Ct[0].shape[1]                              # H, p: C^0 degree p - 1
        P = s.P = flow(s.x, s.t); s.LP = P['xx'] + P['tt']; s.er = np.exp(s.x)[:, None]; s.W = np.outer(s.wx, s.wt)
        s.de = de = 2 * eta * th * om / lam**2; s.eta = eta; U2 = (P['x']**2 + P['t']**2) / s.er**2
        s.m = de * om - de**2 * lam**2 * U2 / (4 * eta) - de * lam * abs(s.LP) / s.er**2 / 2; s.kap = kap or (de * om - de**2 * lam**2 / (4 * eta))
        s.z = -lam * ((P['xt'] - P['t']) + .5j * (P['tt'] - P['xx'] + 2 * P['x'])) * np.exp(2j * s.t); s.iso = -s.er**2 * (s.m - c * s.kap)     # N = iso + tracefree(z)
    # cells -------------------------------------------------
    def cells(s):
        """greedy bisection along element lines; returns [(i0,i1,j0,j1, weight, (e1,e2))]"""
        q = s.q; out = []; s.bad = 0; s.badl = []; st = [(0, len(s.bx) - 1, 0, len(s.bt) - 1)]; s.ncell = 0; top = abs(s.z) + s.iso
        while st:
            i0, i1, j0, j1 = st.pop(); sl_ = np.s_[i0 * q:i1 * q, j0 * q:j1 * q]; d = top[sl_].max()
            if d <= 0: s.ncell += 1; continue
            w = s.W[sl_]; A = w.sum(); z, o = s.z[sl_], s.iso[sl_]; zb, ob = (w * z).sum() / A, (w * o).sum() / A; sg = np.sqrt((w * (abs(z - zb) + abs(o - ob))**2).sum() / A)
            a, b = s.bx[i1] - s.bx[i0], s.bt[j1] - s.bt[j0]
            def count(tau): return (max(d, 0) + sg * tau) * max(a, b)**2 / np.pi**2 <= 1 - s.eta - s.c
            taus = [u for u in (8, 4, 2, 1, .5, .25) if count(u)]
            if not taus:
                if i1 - i0 == 1 and j1 - j0 == 1: s.bad += 1; s.badl.append((round(float(np.exp(s.bx[i0])), 1), round(float(s.bt[j0]), 3))); taus = [1.]
                elif (a >= b and i1 - i0 > 1) or j1 - j0 == 1: i = min(max(np.searchsorted(s.bx, (s.bx[i0] + s.bx[i1]) / 2), i0 + 1), i1 - 1); st += [(i0, i, j0, j1), (i, i1, j0, j1)]; continue
                else: j = min(max(np.searchsorted(s.bt, (s.bt[j0] + s.bt[j1]) / 2), j0 + 1), j1 - 1); st += [(i0, i1, j0, j), (i0, i1, j, j1)]; continue
            s.ncell += 1; ob += sg / taus[0]; ph = np.angle(zb) / 2                       # eigenvectors of tracefree(zb): (cos ph, sin ph): +|zb|
            for lamv, e in ((ob + abs(zb), (np.cos(ph), np.sin(ph))), (ob - abs(zb), (-np.sin(ph), np.cos(ph)))):
                if lamv > 0: out.append((i0, i1, j0, j1, np.sqrt(lamv / A), e))
        s.cl = out; return out
    # least squares ------------------------------------------
    def build(s, adj=False, rhs=True):
        lam, P, er = s.lam, s.P, s.er; nx, nt = s.nx, s.nt; K = lambda a, b: sp.kron(s.Bx[a], s.Bt[b], format='csr')
        D = {'0': K(0, 0), 'x': K(1, 0), 't': K(0, 1)}; D['L'] = K(2, 0) + K(0, 2); J = lambda a, b: sp.kron(s.Cx[a], s.Ct[b], format='csr'); C = {'0': J(0, 0), 'x': J(1, 0), 't': J(0, 1)}
        dg = lambda a: sp.diags(np.broadcast_to(a, s.W.shape).ravel()); sw = np.sqrt(s.W); k = 1 / np.sqrt(s.kap); Om = lam * s.LP / er**2; Px, Pt = lam * P['x'] / er**2, lam * P['t'] / er**2
        if not adj: r0, r1, r2 = dg(sw / er) @ D['L'], dg(k * sw * Pt) @ D['L'] + dg(k * sw * Om) @ D['t'], -dg(k * sw * Px) @ D['L'] - dg(k * sw * Om) @ D['x']
        else: r0, r1, r2 = dg(sw / er) @ D['L'] + dg(sw * er * Pt) @ D['x'] - dg(sw * er * Px) @ D['t'], -dg(k * sw * Om) @ D['t'], dg(k * sw * Om) @ D['x']
        R = [[r0, dg(sw * er) @ C['0'], None], [r1, dg(k * sw) @ C['x'], -dg(k * sw) @ C['t']], [r2, dg(k * sw) @ C['t'], dg(k * sw) @ C['x']]]
        # constraints. psi: constant / zero on the wall with slope 0, value and slope 0 at the outer circle; axes by parity
        I = lambda n: sp.identity(n, format='csc'); e = s.par == 'e'; It = I(nt); p = s.p; mx, mt = s.mx, s.mt
        Z0 = It[:, 1:-1]; Ze = It.tolil(); Ze[0, 1] = 1; Ze[nt - 1, nt - 2] = 1; Ze = Ze.tocsc()[:, 1:-1]; one = sp.csc_matrix(np.ones((nt, 1)))
        inn = I(nx)[:, 2:-2]; wall = np.zeros((nx, 1)); wall[:2] = 1; Cf, C0 = I(mt), I(mt)[:, 1:-1]; Cr = I(mx)[:, :-1]
        psi = sp.hstack([sp.kron(wall, one), sp.kron(inn, Ze)]) if e else sp.kron(inn, Z0); H = sp.kron(Cr, Cf if e else C0); P_ = sp.kron(Cr, C0 if e else Cf); Z = sp.block_diag([psi, H, P_], format='csc')
        ne = len(s.bx) - 1; lastel = lambda S: np.array([S.tocsc()[:, j].indices[-1] // s.q for j in range(S.shape[1])]); lp, lc = lastel(s.Bx[0]), lastel(s.Cx[0])
        def xi(M, l, n): M = M.tocsc(); M.sort_indices(); return l[M.indices[M.indptr[1:] - 1] // n]                     # last element column touched
        pos = np.concatenate([xi(psi, lp, nt), xi(H, lc, mt), xi(P_, lc, mt)]); o = np.argsort(pos, kind='stable'); s.pos = pos[o]; s.Z = Z[:, o]; n3 = [D['0'].shape[1], C['0'].shape[1], C['0'].shape[1]]
        ext = lambda d: sp.hstack([d, sp.csr_matrix((d.shape[0], n3[1] + n3[2]))]).tocsr() @ s.Z
        s.G0 = [sp.hstack([a if a is not None else sp.csr_matrix((s.W.size, n3[i])) for i, a in enumerate(r)]).tocsr() @ s.Z for r in R]; V = [ext(dg(sw / er) @ D['L']), ext(dg(sw) @ D['x']), ext(dg(sw) @ D['t'])]
        s.G1 = [0 * V[0], k * V[1], k * V[2]]; s.V = [V[0], np.sqrt(s.kap) * V[1], np.sqrt(s.kap) * V[2]]; dot = lambda A, B: sum((g.T @ h for g, h in zip(A, B))).tocsr()
        s.M00, s.M01, s.M11, s.V = dot(s.G0, s.G0), dot(s.G0, s.G1), dot(s.G1, s.G1), dot(s.V, s.V); s.N = s.V.shape[0]; s.setmu(1j * s.om)
    def setmu(s, mu): s.mu = mu; s.M = (s.M00 + mu * s.M01 + np.conj(mu) * s.M01.T + abs(mu)**2 * s.M11).tocsr()
    def rhs(s):
        """F_j = (0, f_j / sqrt(kap)) and B = G^* F"""
        q, nt = s.q, len(s.t); k = 1 / np.sqrt(s.kap); ir, jc, v1, v2 = [], [], [], []; sw = np.sqrt(s.W); co, si = np.cos(s.t), np.sin(s.t)
        for j, (i0, i1, j0, j1, w, (a, b)) in enumerate(s.cl):
            ii, jj = np.arange(i0 * q, i1 * q), np.arange(j0 * q, j1 * q); ir.append((ii[:, None] * nt + jj).ravel()); jc.append(np.full(ir[-1].size, j)); f = k * w * sw[np.ix_(ii, jj)] / s.er[ii]
            v1.append((f * (a * si[jj] - b * co[jj])).ravel()); v2.append((f * (a * co[jj] + b * si[jj])).ravel())                                   # v1 = chi_y, v2 = -chi_x
        sh = (s.W.size, len(s.cl)); ir, jc = np.concatenate(ir), np.concatenate(jc); F1, F2 = (sp.csr_matrix((np.concatenate(v), (ir, jc)), shape=sh) for v in (v1, v2))
        s.FF = (F1.T @ F1 + F2.T @ F2).toarray(); s.B0, s.B1 = [(G[1].T @ F1 + G[2].T @ F2).tocsr() for G in (s.G0, s.G1)]
    def factor(s, M, pos):
        """block tridiagonal Cholesky of M (blocks = element columns)"""
        cuts = [int(np.searchsorted(pos, a)) for a in range(pos.max() + 2)]; L, E = [], []; ty = complex if np.iscomplexobj(M.data) else float
        for b in range(len(cuts) - 1):
            r = slice(cuts[b], cuts[b + 1]); A = M[r, r].toarray()
            if b: C = blas.trsm(L[-1], M[slice(cuts[b - 1], cuts[b]), r].toarray()); E.append(C); A = A - blas.gemm(C, C, ca=True)
            L.append(blas.chol(A))
        return cuts, L, E, ty
    def solve(s, M, B, pos, fac=None):
        cuts, L, E, ty = fac or s.factor(M, pos); nb = len(L); Y = []
        for b in range(nb):
            Yb = B[slice(cuts[b], cuts[b + 1])]; Yb = (Yb.toarray() if sp.issparse(Yb) else Yb).astype(ty)
            if b: Yb = Yb - blas.gemm(E[b - 1], Y[-1], ca=True)
            Y.append(blas.trsm(L[b], Yb))
        for b in range(nb - 1, -1, -1):
            if b < nb - 1: Y[b] = Y[b] - blas.gemm(E[b], Y[b + 1])
            Y[b] = blas.trsm(L[b], Y[b], True)
        return np.vstack(Y)
    def reduce(s, th):
        """directions of (Lambda_j) whose V* norm^2 exceeds th: least squares in (H, p) alone"""
        n0 = s.Bx[0].shape[1] * s.Bt[0].shape[1]; z = s.Z.tocsc(); first = z.indices[z.indptr[:-1]]; i = np.where(first >= n0)[0]; M = s.M[i][:, i].real.tocsr(); B = s.B0[i]
        X = s.solve(M, B, s.pos[i]); G = s.FF - np.asarray(B.T @ X); w, Y = np.linalg.eigh((G + G.T) / 2); s.isp = np.ones(s.N, bool); s.isp[i] = False; k = w > th; s.spec = w[::-1]; s.th = w[~k].max(); return Y[:, k]
    def run(s, th=.05):
        t = time.time(); s.cells(); s.build(); s.rhs(); Y = s.reduce(th); FF = Y.T @ s.FF @ Y; B = np.asarray(s.B0 @ Y) + np.conj(s.mu) * np.asarray(s.B1 @ Y); t1 = time.time(); X = s.solve(s.M, B, s.pos); t2 = time.time()
        BX = blas.gemm(B.astype(complex), X, ca=True); Rg = FF - BX - BX.conj().T + blas.gemm(X, np.asarray(s.M @ X), ca=True); Vg = blas.gemm(X, np.asarray(s.V @ X).astype(complex), ca=True); s.X = X
        n = len(FF); ew = lambda A: sl.eigh((A + A.conj().T) / 2, eigvals_only=True, subset_by_index=[n - 3, n - 1]); e2, W2 = ew(Rg), ew(Vg); t3 = time.time()
        eps, Wn = np.sqrt(abs(e2[-1])), np.sqrt(W2[-1]); d = np.sqrt(1 + s.de**2); A_, B_, C_ = Wn**2, d + 2 * Wn * eps, eps**2 + s.th - s.c; be = (-B_ + np.sqrt(B_**2 - 4 * A_ * C_)) / (2 * A_)
        print('om %.4f par %s mesh %dx%d N %d kap %.4f c %.2f th %.3f cells %d (bad %d) rows %d -> %d | eps %s W %s | BETA %.4f | s %.0f %.0f %.0f' % (s.om, s.par, len(s.bx) - 1, len(s.bt) - 1, s.N, s.kap, s.c, s.th, s.ncell, s.bad, len(s.cl), n, np.round(np.sqrt(abs(e2[::-1])), 4), np.round(np.sqrt(W2[::-1]), 3), be, t1 - t, t2 - t1, t3 - t2), flush=True); return be, Rg, Vg

    # eigenpair by least squares: inverse iteration A_mu v = v_old, then mu minimising the residual ------------------
    def mode(s, it=3, sub=4, adj=False):
        """(mu, x): start load supported in r < 6, mu fixed for sub solves with one factorisation, then updated"""
        x, t = None, time.time(); nz = lambda x: x / np.sqrt((x.conj() @ (s.V @ x)).real)
        for i in range(it):
            m = s.mu; fac = s.factor(s.M, s.pos); load = lambda x: np.asarray(s.M01 @ x) + np.conj(m) * np.asarray(s.M11 @ x)                        # G* (stress of v) = (G0 + m G1)* G1 x
            if x is None: x = np.where(s.pos < np.searchsorted(s.bx, 1.8), np.random.default_rng(0).normal(size=s.N), 0) + 0j
            for j in range(sub if i == 0 else 2): x = nz(s.solve(s.M, load(x)[:, None], s.pos, fac)[:, 0])
            a, h = (x.conj() @ (s.M11 @ x)).real, x.conj() @ (s.M01.T @ x); s.setmu(-h / a); mu = s.mu; r = np.sqrt(abs((x.conj() @ (s.M @ x)).real)); R = np.array([(abs(u)**2).reshape(len(s.x), -1).sum(1) for u in [G @ x + mu * (K @ x) for G, K in zip(s.G0, s.G1)]]).sum(0)
            print('   mode %d  mu %+.8f %+.8fi  residual %.3e (V norm 1)  largest by r:' % (i, mu.real, mu.imag, r), ' '.join('%.0f:%.1e' % (u, np.sqrt(R[(np.exp(s.x) >= u) & (np.exp(s.x) < 3 * u)].sum())) for u in 3.**np.arange(0, 9)), ' s %.0f' % (time.time() - t), flush=True)
        s.vb, s.res = x, r; return mu, x, r
    def bordered(s, x, th=.05):
        """K for (v, nu) -> (A_mu v + nu vbar, l(v)), l = V product with vbar, mu = s.mu"""
        t = time.time(); s.cells(); s.rhs(); Y = s.reduce(th); FF = Y.T @ s.FF @ Y; B = (np.asarray(s.B0 @ Y) + np.conj(s.mu) * np.asarray(s.B1 @ Y)).astype(complex); n = len(FF); z = np.zeros(s.N, complex)
        psi = s.isp; v = np.where(psi, x, 0); l = np.asarray(s.V @ v); g = np.asarray(s.M01 @ v) + np.conj(s.mu) * np.asarray(s.M11 @ v); gg = (v.conj() @ (s.M11 @ v)).real            # column of the border: G1 v
        c = np.searchsorted(s.pos, np.searchsorted(np.exp(s.bx), 3.)); c1 = np.searchsorted(s.pos, s.pos[c], 'right'); q = z.copy(); q[c:c1] = v[c:c1]; q *= np.sqrt(abs(s.M).max()) / np.linalg.norm(q)
        Mq = (s.M + sp.csr_matrix((np.outer(q[c:c1], q[c:c1].conj()).ravel(), (np.repeat(np.arange(c, c1), c1 - c), np.tile(np.arange(c, c1), c1 - c))), shape=s.M.shape)).tocsr()
        S = s.solve(Mq, np.c_[B, g, l, q], s.pos); X, a = S[:, :n], S[:, n:]                             # x = X - c a_g - eta a_l + t a_q
        # rows: g*x + c gg = (G1 v)* F;  l* x = 0;  q* x = t
        gF = v.conj() @ np.asarray(s.B1 @ Y); T = np.array([[gg - g.conj() @ a[:, 0], -g.conj() @ a[:, 1], g.conj() @ a[:, 2]], [-l.conj() @ a[:, 0], -l.conj() @ a[:, 1], l.conj() @ a[:, 2]], [-q.conj() @ a[:, 0], -q.conj() @ a[:, 1], q.conj() @ a[:, 2] - 1]])
        C = np.linalg.solve(T, np.vstack([gF - g.conj() @ X, -l.conj() @ X, -q.conj() @ X])); X = X + a @ (np.array([-1, -1, 1])[:, None] * C); C = C[0]
        # residual Gram with the border column
        H = lambda A: (A + A.conj().T) / 2; BX = blas.gemm(B, X, ca=True) + np.outer(gF.conj(), C); gX = np.outer((g.conj() @ X).conj(), C); Rg = H(FF - BX - BX.conj().T + blas.gemm(X, np.asarray(s.M @ X), ca=True) + gX + gX.conj().T + gg * np.outer(C.conj(), C))
        Vg = H(blas.gemm(X, np.asarray(s.V @ X).astype(complex), ca=True)); ew = lambda A: sl.eigh(A, eigvals_only=True, subset_by_index=[n - 3, n - 1]); e2, W2 = ew(Rg), ew(Vg); eps, Wn, Cn = np.sqrt(abs(e2[-1])), np.sqrt(W2[-1]), np.linalg.norm(C)
        d = np.sqrt(1 + s.de**2); K = [max(np.roots([s.c - s.th - eps**2 - d * s.res, -(2 * d * a_ + 2 * eps * (Wn * a_ + Cn * b_)), -(Wn * a_ + Cn * b_)**2]).real) for a_, b_ in ((1, 0), (0, 1), (1, 1))]
        print('BORDER mu %.6f%+.6fi par %s mesh %dx%d N %d kap %.4f c %.2f th %.3f cells %d (bad %d) rows %d -> %d | eps %s W %s C %.3f | K(g) %.3f K(t) %.3f | s %.0f' % (s.mu.real, s.mu.imag, s.par, len(s.bx) - 1, len(s.bt) - 1, s.N, s.kap, s.c, s.th, s.ncell, s.bad, len(s.cl), n, np.round(np.sqrt(abs(e2[::-1])), 4), np.round(np.sqrt(W2[::-1]), 3), Cn, K[0], K[1], time.time() - t), flush=True)
        s.X, s.C = X, C; return K

if __name__ == '__main__':
    kw = eval('dict(%s)' % sys.argv[1]); blas.threads(kw.pop('thr', 1)); Fl = Flow(kw.pop('base', 'runs/baseA.npz')); bx, bt = grids(Fl, **{n: kw.pop(n) for n in ('hx', 'ht', 'hT', 'hr', 'rmax', 'tw') if n in kw})
    red, job = kw.pop('red', .1), kw.pop('job', 'run'); C = Cert(Fl, bx, bt, **kw)
    if job == 'border': C.build(); mu, x, r = C.mode(); C.bordered(x, red)
    elif job == 'mode': C.build(); C.mode()
    elif job == 'run': C.run(red); print(np.round(C.spec[::max(1, len(C.spec) // 20)], 3))
    elif job == 'cells':
        C.cells(); l = C.cl; o = np.exp(np.array([bx[a[1]] for a in l])); print('k %.2f kap %.4f mesh %dx%d cells %d bad %d rows %d | rows with r_out beyond %s | bad at (r, theta) %s' % (C.om / Fl.mu.imag, C.kap, len(bx) - 1, len(bt) - 1, C.ncell, C.bad, len(l), ' '.join('%g:%d' % (u, (o > u).sum()) for u in (3, 10, 30, 100, 300, 1000, 3000)), C.badl[:6]))
