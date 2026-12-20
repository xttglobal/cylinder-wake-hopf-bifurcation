# Rigorous Theorem 1 of Section 14, piece 2a: upper bounds on eps (V* residual of the row solves) and W (V-norm of the solves) for the functions the float sweep defines.
# The functions: psi, H, p are the exact piecewise polynomials with the float dofs x of fem.sweep and the integer-coefficient shapes below (Hermite + 16 X^2 (1-X)^2 P~_n, C^0 + 4 X (1-X) P~_n,
# P~_n the shifted Legendre polynomial; slopes scaled by the exact element length); the rows are the float row data of fem.Cells (constants, or Legendre polynomials on moment elements)
# combined by the float Yz.  The flow fields are the certified surrogates of tools/rig.py (coef file: A, tau per fem element).  Then on each element the surrogate residual r~ is a
# polynomial of degree <= 17 per variable, |r~|^2 is integrated exactly by the 18-point rule with the exact Gram M of the Lagrange basis at the float nodes (|M - diag w| <= eM, exact
# rationals), and   ||T|| <= sqrt(1 + rq) (sqrt(lmax(R_fl) + dR) + HS_round) + HS_tau,   T: t -> sum t_j r_j  (residual of (4) in L^2; the same for V).
# Rounding: every node value is a sum of products of float tables; |fl - exact| <= 1e-11 x (the same expression in absolute values with sup bounds of the fields) (the chain has
# fewer than 400 roundings: gamma_400 < 1e-13).  R_fl accumulated over K terms: |dR|_2 <= 4 gamma_K trace.  lmax: Bauer-Fike with the float eigenvectors, rounding bounded a priori.
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time, functools, numpy as np
from fractions import Fraction as Fr
from math import comb, perm
sys.path.insert(0, 'tools')
from numpy.polynomial import polynomial as Po, legendre as Le
import fem
say = fem.say; U = 2.**-53; NQ = 18
def gam(n): return n * U / (1 - n * U)
up = lambda v: float(v) * (1 + 1e-12) + 1e-300                                         # an upper bound of a nonnegative float sum computed with fewer than 1e3 roundings

@functools.lru_cache(None)
def quad(N=NQ):
    """float nodes z, weights w on [0,1] and rq: |int_[0,1]^2 |u|^2 - sum w_i w_j |u(z_i, z_j)|^2| <= rq sum w_i w_j |u|^2 for every polynomial u of degree < N per variable"""
    g, w = Le.leggauss(N); z, w = (g + 1) / 2, w / 2; Z = [Fr(float(v)) for v in z]
    def pmul(a, b):
        o = [Fr(0)] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b): o[i + j] += u * v
        return o
    L = []
    for i in range(N):
        c, d = [Fr(1)], Fr(1)
        for j in range(N):
            if j != i: c = pmul(c, [-Z[j], Fr(1)]); d *= Z[i] - Z[j]
        L.append([u / d for u in c])
    H = [Fr(1, k + 1) for k in range(2 * N)]; e2 = Fr(0)
    for i in range(N):
        for j in range(i, N):
            m = sum(a * sum(b * H[k + l] for l, b in enumerate(L[j])) for k, a in enumerate(L[i])) - (Fr(float(w[i])) if i == j else 0); e2 += m * m * (1 if i == j else 2)
    eM = float(e2)**.5 * (1 + 1e-12); return z, w, eM * (2 * w.max() + eM) / w.min()**2 * (1 + 1e-12)

def shapes(p):
    """integer monomial coefficients: C^1 (val0, slope0, val1, slope1, bubbles), C^0 (val0, val1, bubbles)"""
    sl = lambda n: [(-1)**(n + k) * comb(n, k) * comb(n + k, k) for k in range(n + 1)]; X, Y = [0, 1], [1, -1]
    pm = lambda *a: [int(v) for v in functools.reduce(lambda u, v: [sum(u[i] * v[k - i] for i in range(len(u)) if 0 <= k - i < len(v)) for k in range(len(u) + len(v) - 1)], a)]
    c1 = [[1, 0, -3, 2], [0, 1, -2, 1], [0, 0, 3, -2], [0, 0, -1, 1]] + [pm([16], X, X, Y, Y, sl(n)) for n in range(p - 3)]; c0 = [[1, -1], [0, 1]] + [pm([4], X, Y, sl(n)) for n in range(p - 2)]
    return c1, c0
def tabs(c, z, nd):
    """[der][shape, node] floats and their absolute versions (sum |c_k| z^k, z >= 0)"""
    der = lambda a, d: [a[k] * perm(k, d) for k in range(d, len(a))] or [0]
    return np.array([[Po.polyval(z, np.array(der(a, d), float)) for a in c] for d in range(nd)]), np.array([[Po.polyval(z, np.abs(np.array(der(a, d), float))) for a in c] for d in range(nd)])

class Cert:
    def __init__(s, F, C, coef, z=None):
        """F: fem.Fem, C: fem.Cells on F, coef: rig coef npz on F's mesh; z: nodes (default the 18-point rule)"""
        s.F, s.C = F, C; d = np.load(coef); assert np.array_equal(d['bx'], F.bx) and np.array_equal(d['bt'], F.bt); s.A, s.tau = d['A'], d['tau']; s.S = np.abs(s.A).sum((-1, -2))   # sup |c~| <= S
        if z is None: s.z, s.w, s.rq = quad()
        else: s.z, s.w, s.rq = z, None, None
        c1, c0 = shapes(F.p); s.t1, s.a1 = tabs(c1, s.z, 3); s.t0, s.a0 = tabs(c0, s.z, 2); dg = s.A.shape[-1] - 1; s.PL = Le.legvander(2 * s.z - 1, dg)
        lf, _ = fem.local1(F.p, s.z); assert max(abs(lf[d] - s.t1[d]).max() for d in range(3)) < 1e-9, 'shapes differ from fem.local1'
        s.lg = Le.legvander(2 * s.z - 1, len(C.MU) - 1) * np.sqrt(2 * np.arange(len(C.MU)) + 1); s.lgb = np.sqrt(2 * np.arange(len(C.MU)) + 1.)
    def el(s, e0, e1):
        """per element: 1-d tables scaled (x: (E, d, shape, node)), fields (f, E, nx, nt) and their sups S, taus"""
        F = s.F; e = np.arange(e0, e1); ix, it = e // F.nt, e % F.nt; hx, ht = F.hx[ix], F.ht[it]
        def sc(T, h, herm, nd):
            o = np.array([T[d][None] / h[:, None, None]**d for d in range(nd)]).transpose(1, 0, 2, 3).copy()
            if herm: o[:, :, 1] *= h[:, None, None]; o[:, :, 3] *= h[:, None, None]
            return o
        X = [sc(s.t1, hx, 1, 3), sc(s.a1, hx, 1, 3), sc(s.t0, hx, 0, 2), sc(s.a0, hx, 0, 2)]; T = [sc(s.t1, ht, 1, 3), sc(s.a1, ht, 1, 3), sc(s.t0, ht, 0, 2), sc(s.a0, ht, 0, 2)]
        fl = np.einsum('xa,feab,tb->fext', s.PL, s.A[:, ix, it], s.PL, optimize=True); return ix, it, hx, ht, X, T, fl, s.S[:, ix, it], s.tau[:, ix, it]
    def rows(s, e0, e1, Yz):
        """row parts (a, b) at the nodes for the combinations Yz (rows + 1 zero row, n): values (E, Q, n) and absolute bounds"""
        C, F = s.C, s.F; e = np.arange(e0, e1); nj = len(C.w); K = max(1, max(len(C.el[i]) for i in e)); Q = len(s.z)**2; m = np.full((len(e), K), nj); a, b = np.zeros((2, len(e), Q, K)); aa, ba = np.zeros((2, len(e), 1, K))
        for i, u in enumerate(e):
            r = C.el[u]; m[i, :len(r)] = r
            if u in C.pc:
                nx_, nt_, Ya, Yb = C.pc[u]; assert nx_ == 1 and nt_ == 1; mx, mt = C.mxt[u]; B = np.einsum('xp,tq->xtpq', s.lg[:, :mx + 1], s.lg[:, :mt + 1]).reshape(Q, -1); Bb = np.outer(s.lgb[:mx + 1], s.lgb[:mt + 1]).ravel()
                a[i, :, :len(r)], b[i, :, :len(r)] = B @ Ya, B @ Yb; aa[i, 0, :len(r)], ba[i, 0, :len(r)] = Bb @ abs(Ya), Bb @ abs(Yb)
            elif r: a[i, :, :len(r)], b[i, :, :len(r)] = C.w[r] * C.e[r, 0], C.w[r] * C.e[r, 1]; aa[i, 0, :len(r)], ba[i, 0, :len(r)] = abs(C.w[r] * C.e[r, 0]), abs(C.w[r] * C.e[r, 1])
        if Yz is None: return a, b, aa, ba, m                                              # raw: the K row slots of each element
        Ym = Yz[m]; Ya_ = abs(Ym); return a @ Ym, b @ Ym, aa @ Ya_, ba @ Ya_
    def parts(s, e0, e1, x, Yz, mu):
        """node values (E, nx, nt, n) of the residual (r0, r1, r2), the V-integrand (v0, v1, v2), the factors g of the tau terms, with absolute bounds"""
        F = s.F; lam, k, rk = F.lam, 1 / np.sqrt(F.kap), np.sqrt(F.kap); E = e1 - e0; n1, n0 = F.n1, F.n0; a1, b1 = n1 * n1, n0 * n0; N = len(s.z)
        if x is None:                                                                      # basis mode: columns = the F.nl local dofs, then the K row slots (u = [x; Yz[m]])
            ra = s.rows(e0, e1, None); K = ra[0].shape[-1]; n = F.nl + K; x = np.zeros((E, F.nl, n)); x[:, np.arange(F.nl), np.arange(F.nl)] = 1; s._m = ra[4]
            z_ = lambda u, Q_: np.concatenate([np.zeros(u.shape[:2] + (F.nl,)), u], 2); rr = (z_(ra[0], 0), z_(ra[1], 0), z_(ra[2], 0), z_(ra[3], 0))
        else: n = x.shape[-1]; rr = None
        ix, it, hx, ht, X, T, fl, S, tau = s.el(e0, e1); xp, xh, xq = x[:, :a1].reshape(E, n1, n1, n), x[:, a1:a1 + b1].reshape(E, n0, n0, n), x[:, a1 + b1:].reshape(E, n0, n0, n)
        ev = lambda TX, TT, Z: np.einsum('eix,ejt,eijn->extn', TX, TT, Z, optimize=True)
        P = lambda dx, dt: ev(X[0][:, dx], T[0][:, dt], xp); Pa = lambda dx, dt: ev(X[1][:, dx], T[1][:, dt], abs(xp))
        Q_ = lambda Z, dx, dt: ev(X[2][:, dx], T[2][:, dt], Z); Qa = lambda Z, dx, dt: ev(X[3][:, dx], T[3][:, dt], abs(Z))
        L, Lb = P(2, 0) + P(0, 2), Pa(2, 0) + Pa(0, 2); px_, pxb, pt_, ptb = P(1, 0), Pa(1, 0), P(0, 1), Pa(0, 1)
        H, Hb, Hx, Hxb, Ht, Htb = Q_(xh, 0, 0), Qa(xh, 0, 0), Q_(xh, 1, 0), Qa(xh, 1, 0), Q_(xh, 0, 1), Qa(xh, 0, 1); qx, qxb, qt, qtb = Q_(xq, 1, 0), Qa(xq, 1, 0), Q_(xq, 0, 1), Qa(xq, 0, 1)
        a, b, ab, bb = s.rows(e0, e1, Yz) if rr is None else rr; a, b = a.reshape(E, N, N, n), b.reshape(E, N, N, n); ab, bb = ab[:, :, None], bb[:, :, None]   # (E,1,1,n)
        f = lambda i: fl[i][..., None]; Sf = lambda i: S[i][:, None, None, None]; ma = abs(mu)
        r0 = -(f(5) * L + f(6) * H); r0b = Sf(5) * Lb + Sf(6) * Hb
        r1 = k * (a * f(7) - b * f(8) - (lam * (f(1) * L + f(2) * pt_) + mu * px_ + Hx - qt)); r1b = k * (ab * Sf(7) + bb * Sf(8) + lam * (Sf(1) * Lb + Sf(2) * ptb) + ma * pxb + Hxb + qtb)
        r2 = k * (a * f(8) + b * f(7) - (-lam * (f(0) * L + f(2) * px_) + mu * pt_ + Ht + qx)); r2b = k * (ab * Sf(8) + bb * Sf(7) + lam * (Sf(0) * Lb + Sf(2) * pxb) + ma * ptb + Htb + qxb)
        v = (f(5) * L, rk * px_, rk * pt_); vb = (Sf(5) * Lb, rk * pxb, rk * ptb)
        g = dict(L=(L, Lb), H=(H, Hb), px=(px_, pxb), pt=(pt_, ptb), a=(a, ab), b=(b, bb)); return (r0, r1, r2), (r0b, r1b, r2b), v, vb, g, tau, hx, ht
    def run(s, Y, mu, sweep, local=True):
        """accumulate over the sweep (yields c, e0, e1, x): rigorous eps, W"""
        if local: return s.run_loc(Y, mu, sweep)
        F = s.F; n = Y.shape[1]; Yz = np.vstack([Y, 0 * Y[:1]]); w2 = np.outer(s.w, s.w)[None, :, :, None]; lam, k = F.lam, 1 / np.sqrt(F.kap)
        R, Vg = np.zeros((n, n), complex), np.zeros((n, n), complex); acc = dict(trR=0., trV=0., hr=0., hv=0., tr=0., tv=0., K=0); t0 = time.time()
        for c, e0, e1, x in sweep:
            (r, rb, v, vb, g, tau, hx, ht) = s.parts(e0, e1, x, Yz, mu); wt = (w2 * (hx * ht)[:, None, None, None])
            for u, ub, M, nm in ((r, rb, R, 'r'), (v, vb, Vg, 'v')):
                Z = np.concatenate([(np.sqrt(wt) * q).reshape(-1, n) for q in u]); M += Z.conj().T @ Z; acc['trR' if nm == 'r' else 'trV'] += (abs(Z)**2).sum()
                acc['h' + nm] += sum((wt * (1e-11 * qb)**2).sum() for qb in ub)
            acc['K'] += Z.shape[0]
            G = {nm: (wt * (abs(u) + 1e-11 * ub)**2).sum((1, 2, 3)) for nm, (u, ub) in g.items()}; t2 = lambda i: tau[i]**2   # per element: sum over nodes and columns of |g|^2
            acc['tr'] += (2 * (t2(5) * G['L'] + t2(6) * G['H']) + 4 * k**2 * (t2(7) * G['a'] + t2(8) * G['b'] + lam**2 * (t2(1) * G['L'] + t2(2) * G['pt']))
                          + 4 * k**2 * (t2(8) * G['a'] + t2(7) * G['b'] + lam**2 * (t2(0) * G['L'] + t2(2) * G['px']))).sum()
            acc['tv'] += (t2(5) * G['L']).sum()
            if c % 10 == 0: say('   cert2 chunk %d  elements %d  s %.0f' % (c, e1, time.time() - t0))
        return s.fin(R, Vg, acc)
    def fin(s, R, Vg, acc):
        q = np.sqrt(1 + s.rq); out = {}
        for M, tr, h, ts, nm in ((R, acc['trR'], acc['hr'], acc['tr'], 'eps'), (Vg, acc['trV'], acc['hv'], acc['tv'], 'W')):
            l = lmax(M); dM = 4 * gam(acc['K'] + 4) * up(tr); out[nm] = up(q * (np.sqrt(up(l + dM)) + np.sqrt(up(h))) + np.sqrt(up(q * q * ts)))
            out[nm + '_fl'] = np.sqrt(np.linalg.eigvalsh(M)[-1]); out[nm + '_parts'] = (l, dM, np.sqrt(h), np.sqrt(q * q * ts))
        return out

    def run_loc(s, Y, mu, sweep, ub=None):
        """run() with the element Grams formed on the local basis: per element A (weighted node values of the residual of the F.nl dofs and the K row slots, 3Q x nl'), the
        combinations u = [x; Yz[m]] (nl' x n), R += u^H (A^H A) u: nl' n^2 instead of 3Q n^2 per element.  Same exact quantity sum_e int |r|^2 (quadrature identity).
        Rounding: |fl(A^H A) - A^H A| <= gam_3Q |A|^T|A|, then the product with u, the sum over the chunk (E nl' terms) and over the chunks: entrywise
        |dR| <= 4 gam_K |u|^T (|A|^T|A|) |u| summed (A = the float node values), K = 3Q + nl' + E nl' + chunks + 20; a PSD bound, 2-norm <= trace = sum (|A|^T|A|) o (|u||u|^T).
        Node errors |A_ex - A_fl| <= 1e-11 Ab (Ab = sqrt(wt) x the abs bounds): ||(A_ex - A_fl) u||^2 <= 1e-22 sum Ab^T Ab o |u||u|^T (as rb = Ab|u| in run()).
        tau terms: sum wt |g_ex|^2 <= sum wt (|G||u| + 1e-11 Gb|u|)^2 (g = L, H, px, pt, a, b).  Positive float sums: relative error < 1e-9, covered.
        ub (bordered, Section 14): list of the mode's chunk arrays (E, nl, 1); the sweep then has the columns rows (n), y_b, y_l; one more column u = the mode, and one more
        basis function, the source +B u of the y_b column (node values (0, k px(u), k pt(u)), no flow field: no tau term, rounding as the rest).  The abs traces are kept apart for the
        columns 0..n+1 (acc) and for u (accu).  Returns fin(...) without ub, (R, Vg, acc, accu) with it."""
        F = s.F; n = Y.shape[1]; Yz = np.vstack([Y, 0 * Y[:1]]); w2 = np.outer(s.w, s.w)[None, :, :, None]; lam, k = F.lam, 1 / np.sqrt(F.kap); a1, b1 = F.n1**2, F.n0**2; nl = F.nl
        bo = ub is not None; m = n + 2 * bo; mt = m + bo; Yzp = np.hstack([Yz, np.zeros((len(Yz), mt - n))])
        R, Vg = np.zeros((mt, mt), complex), np.zeros((mt, mt), complex); acc = dict(trR=0., trV=0., hr=0., hv=0., tr=0., tv=0., K=0); accu = dict(acc); t0 = time.time(); Km, nc = 0, 0
        cols = dict(L=slice(0, a1), px=slice(0, a1), pt=slice(0, a1), H=slice(a1, a1 + b1), a=slice(nl, None), b=slice(nl, None))
        for c, e0, e1, x in sweep:
            E = e1 - e0; (r, rb, v, vb, g, tau, hx, ht) = s.parts(e0, e1, None, None, mu); sw = np.sqrt(w2 * (hx * ht)[:, None, None, None]); nlp = r[0].shape[-1]; assert x.shape[-1] == m
            fl_ = lambda qs, cs, sh: np.concatenate([(sw * np.broadcast_to(q, sh)).reshape(E, -1, sh[-1])[:, :, cs] for q in qs], 1)
            A, Ab = fl_(r, slice(None), r[0].shape), fl_(rb, slice(None), r[0].shape)
            if bo:
                xu = ub[c]; x = np.concatenate([x, xu], 2); e_ = lambda P, X: np.einsum('eijn,en->eij', P[..., :nl], X)[..., None]; z0 = np.zeros(sw.shape)
                sv = (z0, k * e_(g['px'][0], xu[:, :, 0]), k * e_(g['pt'][0], xu[:, :, 0])); sa = (z0, k * e_(np.broadcast_to(g['px'][1], g['px'][0].shape), abs(xu[:, :, 0])), k * e_(np.broadcast_to(g['pt'][1], g['pt'][0].shape), abs(xu[:, :, 0])))
                A, Ab = np.concatenate([A, fl_(sv, slice(None), sw.shape)], 2), np.concatenate([Ab, fl_(sa, slice(None), sw.shape)], 2)
            u = np.concatenate([x, Yzp[s._m]], 1)
            if bo: sr = np.zeros((E, 1, mt)); sr[:, 0, n] = 1; u = np.concatenate([u, sr], 1)
            au = abs(u); xp = u[:, :a1]; nA = A.shape[-1]; Km = max(Km, 3 * len(s.z)**2 + nA + E * nA); nc += 1
            S2 = au[:, :, :m] @ np.swapaxes(au[:, :, :m], 1, 2); S2u = au[:, :, m:] @ np.swapaxes(au[:, :, m:], 1, 2)   # |u||u|^T over the columns 0..m-1, and over u
            tq = lambda P, cs=slice(None), S=S2: ((np.swapaxes(P, 1, 2) @ P) * S[:, cs, cs]).sum((1, 2))
            M = np.swapaxes(A.conj(), 1, 2) @ A; R += u.reshape(-1, mt).conj().T @ (M @ u).reshape(-1, mt); aA = abs(A)
            acc['trR'] += tq(aA).sum(); acc['hr'] += tq(Ab).sum()
            if bo: accu['trR'] += tq(aA, S=S2u).sum(); accu['hr'] += tq(Ab, S=S2u).sum()
            cv = slice(0, a1); V, Vb = fl_(v, cv, r[0].shape), fl_(vb, cv, r[0].shape); MV = np.swapaxes(V.conj(), 1, 2) @ V
            Vg += xp.reshape(-1, mt).conj().T @ (MV @ xp).reshape(-1, mt); acc['trV'] += tq(abs(V), cv).sum(); acc['hv'] += tq(Vb, cv).sum()
            if bo: accu['trV'] += tq(abs(V), cv, S2u).sum(); accu['hv'] += tq(Vb, cv, S2u).sum()
            t2 = lambda i: tau[i]**2
            for ac, SS in ((acc, S2), (accu, S2u)) if bo else ((acc, S2),):
                SS = SS[:, :nlp, :nlp]; G = {}
                for nm, (gv, gb) in g.items():
                    cs = cols[nm]; sh = gv.shape[:3] + (nlp,); G[nm] = tq(abs(fl_((gv,), cs, sh)) + 1e-11 * fl_((gb,), cs, sh), cs, SS) * (1 + 1e-9)
                ac['tr'] += (2 * (t2(5) * G['L'] + t2(6) * G['H']) + 4 * k**2 * (t2(7) * G['a'] + t2(8) * G['b'] + lam**2 * (t2(1) * G['L'] + t2(2) * G['pt']))
                             + 4 * k**2 * (t2(8) * G['a'] + t2(7) * G['b'] + lam**2 * (t2(0) * G['L'] + t2(2) * G['px']))).sum()
                ac['tv'] += (t2(5) * G['L']).sum()
            if c % 10 == 0: say('   cert2 chunk %d  elements %d  s %.0f' % (c, e1, time.time() - t0))
        R, Vg = (R + R.conj().T) / 2, (Vg + Vg.conj().T) / 2; acc['K'] = accu['K'] = Km + nc + 20
        for a_ in (acc, accu):
            for t in ('trR', 'trV'): a_[t] *= 1 + 1e-9
            for t in ('hr', 'hv'): a_[t] *= 1.0000001e-22
        return s.fin(R, Vg, acc) if not bo else (R, Vg, acc, accu)
    def bfin(s, R, Vg, acc, accu, n):
        """Section 14 with the normalisation corollary, from the bordered Grams (columns: rows 0..n-1, y_b n, y_l n+1, u n+2; u = the raw mode u0).
        x_j = y_j - c_j y_b - s_j y_l (c_j, s_j: the floats of fem.certify): T = [I; -c; -s], ||T||^2 <= 1 + |c|^2 + |s|^2.  For any column set the bound of fin holds for
        t -> sum (T t)_j col_j with lmax(T^H R T) (+ its rounding gam |T|^H |R| |T| in Frobenius) + ||T||^2 dM and ||T|| times the HS terms.  nu0 = ||u0||_V two-sided; the
        error form D = S_ex - S_fl of the V-Gram over all columns: |D(a, a)| <= p |a|^2, Hermitian, so |D(a, b)| <= p |a||b|; then |<x, u0>_V| <= |T^H Vg[:, u]| + p ||T||.
        Returns the rigorous eps', W', rho_u (for u = u0 / nu0, nu = 1) and the parts."""
        q = np.sqrt(1 + s.rq); K = acc['K']; m = n + 2; iu = m; g = gam(K + 4); G, Rm = Vg, R
        l1, l2, r1 = G[iu, n], G[iu, n + 1].real, Rm[n, n].real; pj, hj = G[iu, :n], Rm[n, :n]; cj = (np.conj(l1) * pj + hj * l2) / (abs(l1)**2 + r1 * l2); sj = (pj - cj * l1) / l2
        T = np.vstack([np.eye(n), -cj[None], -sj[None]]); aT = abs(T); T2 = up(1 + up((abs(cj)**2).sum()) + up((abs(sj)**2).sum())); nT = np.sqrt(T2) * (1 + 1e-15)
        gT = gam(2 * m + 8)
        def comb(M, tr, h, ts):
            P = T.conj().T @ M[:m, :m] @ T; P = (P + P.conj().T) / 2; er = up(gT * np.linalg.norm(aT.T @ abs(M[:m, :m]) @ aT)); dM = 4 * g * up(tr)
            return up(q * (np.sqrt(up(lmax(P) + er + T2 * dM)) + nT * np.sqrt(up(h))) + nT * np.sqrt(up(q * q * ts))), np.sqrt(max(np.linalg.eigvalsh(P)[-1], 0))
        eps, eps_fl = comb(Rm, acc['trR'], acc['hr'], acc['tr']); Wv, Wv_fl = comb(G, acc['trV'], acc['hv'], acc['tv'])
        ru0 = up(q * (np.sqrt(up(Rm[iu, iu].real + 4 * g * up(accu['trR']))) + np.sqrt(up(accu['hr']))) + np.sqrt(up(q * q * accu['tr'])))
        dMu = 4 * g * up(accu['trV']); guu = G[iu, iu].real
        nhi = up(q * (np.sqrt(up(guu + dMu)) + np.sqrt(up(accu['hv']))) + np.sqrt(up(q * q * accu['tv'])))
        nlo = (np.sqrt(1 - s.rq) * (np.sqrt(max(guu - dMu, 0)) - np.sqrt(up(accu['hv']))) - np.sqrt(up(q * q * accu['tv']))) * (1 - 1e-12); assert nlo > 0
        La = lmax(G); dMa = 4 * g * up(acc['trV'] + accu['trV']); c0 = up(q * (np.sqrt(up(acc['hv'] + accu['hv'])) + np.sqrt(up(acc['tv'] + accu['tv']))))
        p = up(s.rq * La + (1 + s.rq) * dMa + 2 * q * np.sqrt(up(La + dMa)) * c0 + c0**2 + dMa + 2 * np.sqrt(La) * c0 + 2 * c0**2)
        y = T.conj().T @ G[:m, iu]; ety = up(np.linalg.norm(y) + up(gT * np.linalg.norm(aT.T @ abs(G[:m, iu]))) + p * nT)
        eta = up(ety / nlo); W = up(np.sqrt(up(Wv**2 + nhi**2 * up((abs(cj)**2).sum())))); ru = up(ru0 / nlo)
        o = dict(eps=up(eps + eta * ru), W=up(W + eta), rho_u=ru, eta=eta, eps0=eps, W0=W, Wv=Wv, nu=(nlo, nhi), rho_u0=ru0, c=np.linalg.norm(cj), s=np.linalg.norm(sj), p=p,
                 eps_fl=eps_fl, Wv_fl=Wv_fl, rho_u_fl=np.sqrt(Rm[iu, iu].real / guu), eta_fl=np.linalg.norm(y) / np.sqrt(guu))
        return o

def lmax(S):
    """rigorous upper bound on the largest eigenvalue of the Hermitian matrix S (floats): Bauer-Fike with the float eigenvectors Q, sigma_min(Q)^2 >= 1 - alpha"""
    n = len(S); l, Q = np.linalg.eigh(S); g = 2 * gam(n + 4); aQ = abs(Q)
    Rr = S @ Q - Q * l; rho = up(np.linalg.norm(Rr)) + up(g * np.linalg.norm(abs(S) @ aQ + aQ * abs(l))) + up(U * np.linalg.norm(Rr))
    al = up(np.linalg.norm(Q.conj().T @ Q - np.eye(n))) + up(g * np.linalg.norm(aQ.T @ aQ)); assert al < .5
    return up(l[-1] + rho / np.sqrt(1 - al) * (1 + 1e-12))

def beta(eps, W, th, c, de):
    """lower bound of Theorem 1: beta = 2 (c - th - eps^2) / (B + sqrt(B^2 + 4 W^2 (c - th - eps^2))), B = d + 2 W eps, d = sqrt(1 + de^2) (decreasing in eps, W, th, d)"""
    import mpmath as mp; iv = mp.iv; iv.prec = 120; e, W, th, c = iv.mpf(eps), iv.mpf(W), iv.mpf(th), iv.mpf(c); d = iv.sqrt(1 + iv.mpf(de)**2); a = c - th - e**2
    if a.a <= 0: return -1.
    B = d + 2 * W * e; r = 2 * a / (B + iv.sqrt(B**2 + 4 * W**2 * a)); return float(r.a)

def bK(eps, W, ru, th, c, de, kap, R):
    """Section 14 (nu = 1): eps_R = eps + R W / kap, gam = c - th - eps_R^2 - d rho_u, K_w the positive root of gam X^2 = (d (2 + R) + 2 W eps_R) X + W^2,
    K = sqrt(K_w^2 + (1 + R + rho_u K_w)^2); interval arithmetic, returns (upper end of K or inf, lower end of gam)"""
    import mpmath as mp; iv = mp.iv; iv.prec = 120; f = iv.mpf; e, W, ru, th, c, R = f(eps), f(W), f(ru), f(th), f(c), f(R); d = iv.sqrt(1 + f(de)**2)
    eR = e + R * W / f(kap); g = c - th - eR**2 - d * ru
    if g.a <= 0: return float('inf'), float(g.a)
    b = d * (2 + R) + 2 * W * eR; Kw = (b + iv.sqrt(b**2 + 4 * g * W**2)) / (2 * g); K = iv.sqrt(Kw**2 + (1 + R + ru * Kw)**2); return float(K.b), float(g.a)

def theta(F, C, ce, red):
    """piece 2b.  Rows u = (Lambda_j v)_j, Q = [Y Z] (kept and dropped float eigenvectors of reduce): |u|^2 <= |Y^T u|^2 + |Z^T u|^2 + |I - Q Q^T| |u|^2 and
    |Z^T u|^2 <= ||T_Z||^2 |v|_V^2, T_Z: t -> the stream bound (Section 14) of sum t_k F_{Z_k} with (H, p) from one static least-squares solve (psi = 0);
    |u|^2 <= sum_j |F_j|^2 |v|^2 with |F_j|^2 <= kap^-1 int (a_j^2 + b_j^2) e^-2x (H = p = 0).  Returns Y, th_rig, th_float"""
    Y, th, sp = fem.reduce(F, C, red); Z = F.Zr; nZ = Z.shape[1]; Zz = np.vstack([Z, 0 * Z[:1]]); a1 = F.n1**2; ns = len(F.sk)
    def fun(e0, e1):
        G0 = F.tab(e0, e1)[0].copy(); G0[:, :, :a1] = 0; m, f = C.F_(e0, e1); return np.swapaxes(G0, 1, 2) @ (f @ Zz[m])
    def ssweep():                                                                      # fem.sweep with the static (real) factor
        R = np.zeros((ns + 1, nZ)); gm = np.r_[np.where(F.new < 0, ns, F.new), ns][F.gm]; z = lambda e0, e1: np.where(F.gm[e0:e1, :, None] < 0, 0, fun(e0, e1))
        for c, (e0, e1) in enumerate(F.els): f = z(e0, e1); f[:, :a1] = 0; np.add.at(R, gm[e0:e1][:, F.S], f[:, F.S] - np.swapaxes(F.fW[c], 1, 2) @ f[:, F.B])
        R[-1] = 0; fem.csolve(F.F, R[:-1])
        for c, (e0, e1) in enumerate(F.els):
            f = z(e0, e1); f[:, :a1] = 0; g = F.gm[e0:e1]; x = R[gm[e0:e1]]; x[g < 0] = 0; x[:, F.B] = F.fB[c] @ f[:, F.B] - F.fW[c] @ x[:, F.S]; x[g < 0] = 0; x[:, :a1] = 0; yield c, e0, e1, x + 0j
    o = ce.run(Z, 0., ssweep()); Q = np.hstack([Y, Z]); n = len(Q); aQ = abs(Q); al = up(np.linalg.norm(Q.T @ Q - np.eye(n))) + up(2 * gam(n + 4) * np.linalg.norm(aQ.T @ aQ))
    tr = 0.; e2 = np.exp(-2 * F.bx[:-1])
    for e, r in enumerate(C.el):
        if not r: continue
        ix, it = divmod(e, F.nt)
        if e in C.pc: _, _, Ya, Yb = C.pc[e]; mx, mt = C.mxt[e]; Bb = np.outer(ce.lgb[:mx + 1], ce.lgb[:mt + 1]).ravel(); s2 = ((Bb @ abs(Ya))**2 + (Bb @ abs(Yb))**2).sum()
        else: s2 = (C.w[r]**2).sum() * 1.000001
        tr += F.hx[ix] * F.ht[it] * e2[ix] * s2
    tr = up(tr / F.kap * 1.001); thr = up((o['eps'])**2 + al * tr)
    say('THETA rigorous %.6f (float %.6f; ||T_Z|| %.6f float %.6f, parts %s; |I - QQ^T| <= %.1e, sum |F_j|^2 <= %.3e)' % (thr, th, o['eps'], o['eps_fl'], np.array2string(np.array(o['eps_parts']), precision=3), al, tr))
    return Y, thr, th

def build(arg):
    """F, C, Fl, om from the fem.py argument string (same defaults)"""
    from cert import Flow
    from flow import Base
    kw = eval('dict(%s)' % arg); g = lambda n, d: kw.pop(n, d); bn = g('base', 'runs/baseC.npz'); Fl = Base(bn) if {'c', 'cs', 'flow_sha256'} & set(np.load(bn).files) else Flow(bn)
    bx, bt = fem.grid(Fl, **{n: kw.pop(n) for n in ('hx', 'ht', 'hT', 'hr', 'rmax', 'tw', 'gx', 'gw', 'rw', 'wall') if n in kw}); k, par, red = g('k', 1), g('par', 'e'), g('red', .05)
    for n in ('job', 'coef', 'test', 'out', 'cell', 'rmu', 'only', 'nd', 'vec', 'R', 'thr', 'gc', 'dmu'): kw.pop(n, None)
    pr = {n: kw.pop(n) for n in ('eta', 'th', 'c', 'mcap', 'loss', 'safety') if n in kw}; om = k * Fl.mu.imag; kap = fem.rates(om, Fl.lam, pr.get('eta', .35), pr.get('th', .5))[1]; F = fem.Fem(Fl, bx, bt, par, kap, **kw)
    return F, fem.Cells(F, om, **pr), om, red

def test(F, C, coef, mu, nch=3, n=4, seed=1, chs=None):
    """node-by-node: cert2's residual and V at fem's nodes against fem.tab (true flow) for random dofs on a few chunks; the differences must be of the size of tau"""
    rng = np.random.default_rng(seed); ce = Cert(F, C, coef, z=F.g); Y = rng.standard_normal((len(C.w), n)); Yz = np.vstack([Y, 0 * Y[:1]]); Q = F.q**2; worst = np.zeros(6); sc = np.zeros(6)
    for c in (np.linspace(0, len(F.els) - 1, nch).astype(int) if chs is None else chs):
        e0, e1 = F.els[c]; x = rng.standard_normal((e1 - e0, F.nl, n)) + 1j * rng.standard_normal((e1 - e0, F.nl, n)); x[F.gm[e0:e1] < 0] = 0
        G0, G1, V = F.tab(e0, e1); m, f = C.F_(e0, e1); r = f @ Yz[m] - (G0 + mu * G1) @ x; v = V @ x[:, :F.n1**2]; ix, it = np.arange(e0, e1) // F.nt, np.arange(e0, e1) % F.nt
        W = np.sqrt(np.outer(F.w, F.w).ravel()[None, :, None] * (F.hx[ix] * F.ht[it])[:, None, None]); (r2, rb, v2, vb, g, tau, hx, ht) = ce.parts(e0, e1, x, Yz, mu)
        for i in range(3):
            for j, (u, u2, ub) in enumerate(((r, r2[i], rb[i]), (v, v2[i], vb[i]))):
                a = u[:, i * Q:(i + 1) * Q] / W; b = u2.reshape(e1 - e0, Q, n); bb = np.broadcast_to(ub, u2.shape).reshape(e1 - e0, Q, n); worst[3 * j + i] = max(worst[3 * j + i], (abs(a - b) / bb).max()); sc[3 * j + i] = max(sc[3 * j + i], (abs(b) / bb).max())
        say('chunk %d elements %d-%d  max |diff| / abs bound, r0 r1 r2 v0 v1 v2: %s  | max |value| / abs bound %s' % (c, e0, e1, np.array2string(worst, precision=1), np.array2string(sc, precision=1)))
    return worst

def cells_rig(F, C, cfile, om, eta=None, rmu=None, nz=160, only=None, N=NQ, top=6, ND=64, adapt=False, gradloss=0., fill=False):
    """piece 2c: rigorous replay of the cells of fem.Cells (C.cells) with the certified cell-field surrogates of rig.py cellcoef (cfile).  Per cell Q an upper bound gamma_Q with
    int_Q Nh v.v <= sum_{j in Q} |Lambda_j v|^2 + (lim + gamma_Q) |grad v|^2_Q + gamma_Q kap |v|^2_Q  (Nh = r^2 N in (xi, theta); |v|^2_Q in the original measure r^2 dxi dtheta).
    Nh <= Ns = iso* I + Z(z~): iso* = K0 r2~ + K1 f1~ + K2 s LP~ + sE (s = sign of the element mean of LP~; |LP| <= s LP~ + 3 tau_LP + 2 sup(-s LP~)+), |z - z~| <= lam |tau_zr, tau_zi|.
    Cell lemma (Section 14): int Nh v.v <= int M Pv.Pv + (d + tau)+ |v - Pv|^2, M = Ns + (Ns - Nb)^2 / tau = g I + Z(h), g = iso* + (al^2 + |be|^2) / tau, h = z~ + 2 al be / tau,
    al = iso* - ob, be = z~ - zb (Nb = ob I + Z(zb), tau of the float cells taken as exact reals), d >= sup lmax Ns by Ehlich-Zeller on nz Chebyshev nodes per variable.
    int M Pv.Pv by the N-point rule: every product is <f, g> with f, g of degree < N per variable, error <= rq / (1 - rq) Theta |Pv|^2 (quad).  Returns gamma = max_Q gamma_Q and a report."""
    d = np.load(cfile); assert np.array_equal(d['bx'], F.bx) and np.array_equal(d['bt'], F.bt); A, ta = d['A'], d['tau']; dg = A.shape[-1] - 1; Sa = np.abs(A).sum((-1, -2)); nx, nt = F.nx, F.nt
    if eta is None: eta=C.eta
    if rmu is None: rmu=-C.loss
    et, ce, de, ka, o_, la, rm = (Fr(float(v)) for v in (eta, C.c, C.de, F.kap, om, F.lam, rmu)); K0, K1, K2 = (float(v) for v in (ce * ka - de * o_ - rm, de**2 * la**2 / (4 * et), de * la / 2))
    lim = float(1 - et - ce - Fr(float(gradloss))) * (1 - 4 * U); lam = F.lam; kap = F.kap * (1 - 4 * U); aK0 = abs(K0)
    Xc = np.cos((2 * np.arange(1, nz + 1) - 1) * np.pi / (2 * nz)); PLc = Le.legvander(Xc, dg); C2 = (1 / np.cos(dg * np.pi / (2 * nz)))**2 * (1 + 1e-12); C2z = (1 / np.cos(2 * dg * np.pi / (2 * nz)))**2 * (1 + 1e-12)
    z, w, rq = quad(N); PLq = Le.legvander(2 * z - 1, dg); ww = np.outer(w, w).ravel(); Q = N * N; qf = up(rq / (1 - rq)); fe = gam(Q + 4) + 1e-12; MU = C.MU
    lgq = Le.legvander(2 * z - 1, len(MU) - 1) * np.sqrt(2 * np.arange(len(MU)) + 1)
    cols = range(nx) if only is None else sorted(only); sg = np.ones((nx, nt)); sE, dsup = np.full((nx, nt), np.nan), np.full((nx, nt), np.nan)
    Si = aK0 * Sa[0] + K1 * Sa[1] + K2 * Sa[2]; Sz = lam * (Sa[3] + Sa[4])
    def ez(V, eps, c2):                                                                    # sup over the element of the polynomial with node values V (E, nz, nz), node error eps (E,)
        a, b = V.max((1, 2)), V.min((1, 2)); m = (a + b) / 2; dv = np.maximum(a - m, m - b) * (1 + 1e-15); return m + np.abs(m) * 1e-15 + c2 * (dv + eps) * (1 + 1e-12)
    ev = lambda P, B: np.einsum('xa,eab,tb->ext', P, B, P, optimize=True)
    for ix in cols:
        Ac = A[:, ix]; s = np.sign(Ac[2, :, 0, 0]); s[s == 0] = 1; sg[ix] = s; Ai = K0 * Ac[0] + K1 * Ac[1] + K2 * s[:, None, None] * Ac[2]
        dLP = np.maximum(ez(ev(PLc, -s[:, None, None] * Ac[2]), 1e-12 * Sa[2, ix], C2), 0)
        sE[ix] = (aK0 * ta[0, ix] + K1 * ta[1, ix] + K2 * (3 * ta[2, ix] + 2 * dLP) + lam * np.sqrt(ta[3, ix]**2 + ta[4, ix]**2) + 4 * U * (Si[ix] + Sz[ix])) * (1 + 1e-12)
        zr, zi, vi = ev(PLc, Ac[3]), ev(PLc, Ac[4]), ev(PLc, Ai)
        if ND==-1:
            # Simultaneous Ehlich-Zeller bound for iso + e.z over all
            # constant real unit vectors e, centred at a common midpoint.
            r=lam*np.hypot(zr,zi)
            hi=(vi+r).max((1,2))
            lo=(vi-r).min((1,2))
            pad=2e-12*(Si[ix]+Sz[ix])
            dsup[ix]=hi+.5*(C2-1)*(hi-lo)+sE[ix]+pad+1e-265
        elif ND:                                                                             # joint sup of iso* + |z~|: |z| <= max_j z.e_j / cos(pi/ND) (e_j: ND equally spaced unit vectors), each term one polynomial
            fz = lam / np.cos(np.pi / ND) * (1 + 1e-12); dj = np.full(len(s), -np.inf)
            for j in range(ND): c_, s_ = np.cos(2 * np.pi * j / ND), np.sin(2 * np.pi * j / ND); dj = np.maximum(dj, ez(vi + fz * (c_ * zr + s_ * zi), 1e-12 * (Si[ix] + 2 * fz / lam * Sz[ix]), C2))
            dsup[ix] = (dj + sE[ix]) * (1 + 1e-14) + 1e-300
        else:
            z2 = ez(lam**2 * (zr**2 + zi**2), 1e-11 * Sz[ix]**2, C2z); dsup[ix] = (ez(vi, 1e-12 * Si[ix], C2) + sE[ix] + np.sqrt(np.maximum(z2, 0)) * (1 + 1e-15)) * (1 + 1e-14) + 1e-300
    def nodes(ix, it):                                                                     # iso*, z~ at the quadrature nodes (Q,), and node error bounds
        Ac = A[:, ix, it]; Ai = K0 * Ac[0] + K1 * Ac[1] + K2 * sg[ix, it] * Ac[2]; iso = (PLq @ Ai @ PLq.T).ravel() + sE[ix, it]
        zq = -lam * ((PLq @ Ac[3] @ PLq.T) + 1j * (PLq @ Ac[4] @ PLq.T)).ravel(); return iso, zq, 1e-12 * (Si[ix, it] + sE[ix, it]), 1e-12 * Sz[ix, it]
    def gh(ix, it, tau, ob, zb):
        iso, zq, di, dz = nodes(ix, it); al, be = iso - ob, zq - zb; g = iso + (al**2 + abs(be)**2) / tau; h = zq + 2 * al * be / tau
        Sal, Sbe = Si[ix, it] + sE[ix, it] + abs(ob), Sz[ix, it] + abs(zb); dgv = 1e-10 * (Si[ix, it] + sE[ix, it] + (Sal**2 + Sbe**2) / tau); dh = 1e-10 * (Sz[ix, it] + 2 * Sal * Sbe / tau)
        Th = abs(iso).max() + di + ((abs(al).max() + di)**2 + (abs(be).max() + dz)**2) / tau + abs(zq).max() + dz + 2 * (abs(al).max() + di) * (abs(be).max() + dz) / tau
        return g, h, dgv, dh, up(Th)
    if adapt:
        assert only is None and np.isfinite(dsup).all()
        pr=dict(C.choice)
        pr['safety']+=gradloss
        C.__init__(F,om,upper=dsup,**pr)
        assert not C.bad, C.bad[:5]
        rw,re=[],[]
        C.el=[[] for _ in range(nx*nt)]
        def fit(M,area):
            # Candidate only, checked against the integral below.
            eig,v=np.linalg.eigh((M+M.T)*.5)
            eig+=1e-6*kap*r2
            d=eig>0
            return np.sqrt(eig[d]/area),v[:,d]
        def append(i0,i1,j0,j1,w,y):
            rr=list(range(len(rw),len(rw)+len(w)))
            rw.extend(w)
            re.extend(y.T)
            for i in range(i0,i1):
                for j in range(j0,j1): C.el[i*nt+j]=rr
            return rr
    seen = np.zeros((nx, nt), int); out = []; t0 = time.time()
    for kcell,(i0, i1, j0, j1, kind, tau, ob, zb) in enumerate(C.cells):
        if only is not None and not set(range(i0, i1)) <= set(only): continue
        seen[i0:i1, j0:j1] += 1; r2 = np.exp(2 * F.bx[i0]) * (1 - 1e-14); dr = dsup[i0:i1, j0:j1].max(); a, b = up(F.bx[i1] - F.bx[i0]), up(F.bt[j1] - F.bt[j0])
        if kind == 0: out.append((up(max(dr, 0) / (kap * r2)), 0., kind, i0, i1, j0, j1, dr, 0.)); continue
        if fill:
            assert adapt
            mx,mt=C.mxt[i0*nt+j0] if kind==2 else (0,0)
            cap=lim/max(a*a/C.MUP[mx],b*b/C.MUP[mt])-dr   # projection constant M'(m), Section 14.1 of the paper
            tau=max(tau,.9999*cap)
            C.cells[kcell]=(i0,i1,j0,j1,kind,tau,ob,zb)
        if kind == 2:
            assert i1 - i0 == 1 and j1 - j0 == 1; e = i0 * nt + j0; mx, mt = C.mxt[e]; _, _, Ya, Yb = C.pc[e]; Yp = np.vstack([Ya, Yb]); assert dg + max(mx, mt) < N
            B = np.einsum('xp,tq->xtpq', lgq[:, :mx + 1], lgq[:, :mt + 1]).reshape(Q, -1); aB = abs(B); g, h, dgv, dh, Th = gh(i0, j0, tau, ob, zb); AE = F.hx[i0] * F.ht[j0]
            S_ = lambda u: B.T @ ((ww * u)[:, None] * B); Sb = lambda u: aB.T @ ((ww * u)[:, None] * aB)
            mat=np.block([[S_(g + h.real), S_(h.imag)], [S_(h.imag), S_(g - h.real)]])
            if adapt:
                wj,vj=fit(mat,AE)
                Yp=vj*wj
                ya,yb=np.split(Yp,2)
                C.pc[e]=(1,1,ya,yb)
                append(i0,i1,j0,j1,np.zeros(len(wj)),np.zeros((2,len(wj))))
                l0=Le.legvander(2*F.g-1,max(mx,mt))*np.sqrt(2*np.arange(max(mx,mt)+1)+1)
                l1=np.einsum('xp,tq->xtpq',l0[:,:mx+1],l0[:,:mt+1]).reshape(F.q**2,-1)
                C.poly[e]=np.stack((l1@ya,l1@yb),axis=1)
            E = mat - AE * (Yp @ Yp.T); D1, D2 = Sb(dgv + dh + fe * (abs(g) + abs(h.real))), Sb(dh + fe * abs(h.imag))
            aY = abs(Yp); DE = np.block([[D1, D2], [D2, D1]]) + (gam(Yp.shape[1] + 4) + 8 * U) * AE * (aY @ aY.T); eQ = max(up(lmax((E + E.T) / 2) + up(np.linalg.norm(DE)) + qf * Th), 0.)
            gg = max(up(max(dr + tau, 0) * max(a * a / C.MUP[mx], b * b / C.MUP[mt])) - lim, 0.)
        else:
            G, dG, qe, AQ = np.zeros(3), np.zeros(3), 0., 0.
            for ix in range(i0, i1):
                for it in range(j0, j1):
                    g, h, dgv, dh, Th = gh(ix, it, tau, ob, zb); AE = F.hx[ix] * F.ht[it]; AQ += AE; qe += qf * Th * AE * 1.001
                    for k, (u, du) in enumerate(((g + h.real, dgv + dh + fe * (abs(g) + abs(h.real))), (h.imag, dh + fe * abs(h.imag)), (g - h.real, dgv + dh + fe * (abs(g) + abs(h.real))))):
                        G[k] += AE * (ww * u).sum(); dG[k] += AE * (ww * du).sum() * (1 + 1e-12) + 8 * U * AE * (ww * abs(u)).sum()
            if adapt:
                wj,vj=fit(np.array([[G[0],G[1]],[G[1],G[2]]])/AQ,AQ)
                rr=append(i0,i1,j0,j1,wj,vj)
                ej=vj.T
            else:
                rr=C.el[i0*nt+j0]
                wj,ej=C.w[rr],C.e[rr]
            assert all(C.el[ix*nt+it]==rr for ix in range(i0,i1) for it in range(j0,j1))
            R=np.zeros(3)
            if rr:
                R=AQ**2*np.array([(wj**2*ej[:,0]**2).sum(),(wj**2*ej[:,0]*ej[:,1]).sum(),(wj**2*ej[:,1]**2).sum()])
                dG+=1e-13*AQ**2*np.sum(wj**2)*np.sum(ej**2)
            import mpmath as mp; iv = mp.iv; iv.prec = 80; H = [iv.mpf([float(G[k] - R[k]) - (dG[k] + 1e-12 * abs(R[k]) + 1e-15 * abs(G[k])), float(G[k] - R[k]) + (dG[k] + 1e-12 * abs(R[k]) + 1e-15 * abs(G[k]))]) for k in range(3)]
            lm = (H[0] + H[2]) / 2 + iv.sqrt(((H[0] - H[2]) / 2)**2 + H[1]**2); eQ = max(up(float(lm.b) + qe), 0.) / (AQ * (1 - 1e-12))
            gg = max(up(max(dr + tau, 0) * max(a, b)**2 / MU[0]) - lim, 0.)
        out.append((max(up(eQ / (kap * r2)), gg), eQ, kind, i0, i1, j0, j1, dr, gg))
    if adapt:
        C.w,C.e,C.rows=np.asarray(rw),np.asarray(re),range(len(rw))
        say('refit rows',len(C.rows),'gradloss',gradloss,'safety',pr['safety'])
    if only is None: assert (seen == 1).all(), 'cells do not partition the mesh'
    else: assert seen.max() <= 1; say('   partial: %d of %d elements of the given columns covered by whole cells' % (seen[sorted(only)].sum(), len(only) * nt))
    o = sorted(out, key=lambda u: -u[0]); gm = o[0][0] if o else 0.
    say('CELLS rigorous gamma %.6f over %d cells (kinds 0/1/2: %s), K0 %.4g K1 %.4g K2 %.4g lim %.4f kap %.4e  s %.0f' % (gm, len(out), [sum(u[2] == k for u in out) for k in range(3)], K0, K1, K2, lim, kap, time.time() - t0))
    for u in o[:top]: say('   gamma_Q %.3e  e_Q %.3e  kind %d  x %d-%d (r %.3g)  t %d-%d  d %.3e  grad %.3e' % (u[0], u[1], u[2], u[3], u[4], np.exp(F.bx[u[3]]), u[5], u[6], u[7], u[8]))
    return gm, o

if __name__ == '__main__':
    t = time.time(); F, C, om, red = build(sys.argv[1]); kw = eval('dict(%s)' % sys.argv[1]); coef = kw['coef']; mu = 1j * om; say('built mesh %dx%d rows %d  s %.0f' % (F.nx, F.nt, len(C.w), time.time() - t))
    if kw.get('test'): test(F, C, coef, mu, nch=kw['test']); sys.exit()
    if kw.get('job') == 'cells': gm, o = cells_rig(F, C, kw['cell'], om, rmu=kw.get('rmu'), only=kw.get('only'), ND=kw.get('nd', 64)); np.savez(kw.get('out', 'runs/cert2_cells.npz'), gamma=gm, cells=np.array([u[:2] + u[3:] for u in o])); sys.exit()
    if kw.get('job') == 'theta': ce = Cert(F, C, coef); Y, thr, th = theta(F, C, ce, red); np.savez(kw.get('out', 'runs/cert2_th.npz'), Y=Y, th_rig=thr, th=th); sys.exit()
    if kw.get('job') == 'bord':                                                         # Section 14 at mu-bar = the mode's mu (+ dmu: the control), disc radius R
        z = np.load(kw['vec']); x = z['x']; assert len(x) == F.nx * F.nt and x.shape[1] == F.nl, 'mode not on this mesh'
        for nm, b_ in (('bx', F.bx), ('bt', F.bt)):
            if nm in z.files: assert np.allclose(z[nm], b_, rtol=0, atol=1e-12), 'mode mesh differs'
        assert abs(x[F.gm < 0]).max(initial=0) == 0, 'mode not in V_e'; ub = [x[a_:b_] for a_, b_ in F.els]; mb = complex(z['mu']) + kw.get('dmu', 0.); Rd = kw.get('R', 0.)
        ce = Cert(F, C, coef); Y, th, sp = fem.reduce(F, C, red); Yz = np.vstack([Y, 0 * Y[:1]]); n = Y.shape[1]; a1 = F.n1**2; F.factor(mb)
        def fun(e0, e1):
            G0, G1, V = F.tab(e0, e1); Gs = np.swapaxes((G0 + mb * G1).conj(), 1, 2); m, f = C.F_(e0, e1); o = np.zeros((e1 - e0, F.nl, n + 2), complex); o[:, :, :n] = (Gs @ f) @ Yz[m]
            u = ub[e0 // F.chunk]; o[:, :, n:n + 1] = Gs @ (G1 @ u); o[:, :a1, n + 1:] = np.swapaxes(V, 1, 2) @ (V @ u[:, :a1]); return o
        R_, Vg, acc, accu = ce.run_loc(Y, mb, fem.sweep(F, fun, n + 2), ub=ub); b = ce.bfin(R_, Vg, acc, accu, n)
        thr, gc = kw.get('thr', th), kw.get('gc', 0.); Kr, ga = bK(b['eps'], b['W'], b['rho_u'], thr, C.c - gc, C.de, F.kap, Rd); rmu = (1 + C.de) * (abs(mb - 1j * om) + Rd)
        np.savez(kw.get('out', 'runs/cert2_bord.npz'), Y=Y, th=th, thr=thr, gc=gc, K=Kr, gam=ga, mu=mb, R=Rd, rmu=rmu, **{k_: np.asarray(v) for k_, v in b.items()})
        say('BORDERED mu-bar %.6f%+.6fi R %.2e | eps %.5f (eps0 %.5f float %.5f) W %.5f (W0 %.5f Wv %.5f float %.5f) rho_u %.3e (float %.3e) eta %.2e (float %.2e) nu0 [%.6g, %.6g] |c| %.3f |s| %.3f p %.1e'
            % (mb.real, mb.imag, Rd, b['eps'], b['eps0'], b['eps_fl'], b['W'], b['W0'], b['Wv'], b['Wv_fl'], b['rho_u'], b['rho_u_fl'], b['eta'], b['eta_fl'], *b['nu'], b['c'], b['s'], b['p']))
        say('RIGOROUS given th %.5f (%s) and cells gamma %.5f (%s; they must hold for rmu >= %.5f): gam >= %.5f  K <= %.4f  s %.0f'
            % (thr, 'given' if 'thr' in kw else 'FLOAT from reduce', gc, 'given' if 'gc' in kw else 'NOT GIVEN', rmu, ga, Kr, time.time() - t)); sys.exit()
    ce = Cert(F, C, coef); say('quadrature N %d  rq %.2e' % (NQ, ce.rq)); Y, th, sp = fem.reduce(F, C, red); Yz = np.vstack([Y, 0 * Y[:1]]); n = Y.shape[1]; t1 = time.time(); F.factor(mu)
    def fun(e0, e1):
        G0, G1, V = F.tab(e0, e1); Gs = np.swapaxes((G0 + mu * G1).conj(), 1, 2); m, f = C.F_(e0, e1); return (Gs @ f) @ Yz[m]
    o = ce.run(Y, mu, fem.sweep(F, fun, n)); be = beta(o['eps'], o['W'], th, C.c, C.de); np.savez(kw.get('out', 'runs/cert2_out.npz'), Y=Y, th=th, **{k: np.asarray(v) for k, v in o.items()})
    say('RIGOROUS (given th) eps %.5f (float %.5f; parts %s)  W %.5f (float %.5f; parts %s)  th %.4f c %.2f de %.4f  -> beta >= %.5f  s %.0f' % (o['eps'], o['eps_fl'], np.array2string(np.array(o['eps_parts']), precision=3), o['W'], o['W_fl'], np.array2string(np.array(o['W_parts']), precision=3), th, C.c, C.de, be, time.time() - t))
