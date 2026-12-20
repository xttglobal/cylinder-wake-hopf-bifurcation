# The certified form of tools/cert.py (Section 10 2a, 6): every quantity that enters the matrix is a ball (tools/ball.py), the coefficients are Chebyshev
#   interpolants whose errors are priced, the inertia is bounded through tools/ldlx.py.  Free parameters (ka, ze, sg, kt, the multipliers, the Cholesky factors) are doubles, used exactly.
# usage: rig.py par R Ro b [key=value ...]      keys: cert.DEF
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, os, time, math, functools, resource, numpy as np, gmpy2
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H_)
import ball as bl, cert, flowb, scipy.sparse as sp
from ball import B, LD, ld, mq, gram, mul, cat, stack
Q = gmpy2.mpfr
def powi(x,n):
    y = 1.
    for _ in range(n):
        y = y*x
    return y
@functools.lru_cache(None)
def ex64(x): return float(gmpy2.exp(Q(float(x))))
def bz(*sh): return B(np.zeros(sh, LD))
def sq(n): return ld(gmpy2.sqrt(Q(n)))
class RefB:
    """the tables of cert.Ref as balls, plus the Chebyshev interpolation matrices (values at the Gauss points from the values at the nodes)"""
    def __init__(s, p, nq):
        s.p, s.P, s.nq = p, p + 1, nq; P = s.P; s.x, s.w, X = bl.gauss(nq); s.X = X; s.F = bl.legendre(nq, X); s.Ft = (s.F * s.w[:, None]).T; s.dF = bl.legendre(P + 2, X, 1)
        s.e1 = ld([gmpy2.sqrt(Q(2 * k + 1)) for k in range(P + 2)]); s.e0 = s.e1 * np.array([(-1) ** k for k in range(P + 2)])
        D = [[Q(0)] * (P + 2) for _ in range(P + 1)]
        for a in range(P + 1):
            D[a][P] = -gmpy2.sqrt(Q(2 * a + 1)) * (-1) ** a; D[a][P + 1] = gmpy2.sqrt(Q(2 * a + 1))
            for c in range(a):
                if (a - c) % 2: D[a][c] = -2 * gmpy2.sqrt(Q((2 * a + 1) * (2 * c + 1)))
        s.D = ld(D); al = lambda n: 1 / gmpy2.sqrt(Q((2 * n + 1) * (2 * n + 3))); s.c, s.cc, s.r1, s.r2 = [ld(v) for v in ((al(p + 1) + al(p + 2)) / 2, (al(p) + al(p + 1)) / 2, al(p) / 2, al(p + 1) / 2)]
        s.wsq = s.w.sqrt()
    @functools.lru_cache(None)
    def cheb(s, n):
        """nodes c_a = (1 + cos((2a+1) pi / 2n)) / 2 (160 bits, as balls), Lagrange matrix (nq, n) at the Gauss points, the Lebesgue constant bound and om(h) / h^n"""
        pi = gmpy2.const_pi(); c = [(1 + gmpy2.cos((2 * a + 1) * pi / (2 * n))) / 2 for a in range(n)]; L = []
        assert n in (7,9) and s.nq==14
        assert min(abs(x-y) for x in c for y in c if x!=y) > 1e-4
        for x in s.X:
            assert min(abs(x-y) for y in c) > 1e-6
            row = []
            for a in range(n):
                v = Q(1)
                for b in range(n):
                    if b != a: v *= (x - c[b]) / (c[a] - c[b])
                row.append(v)
            L.append(row)
        return ld(c), ld(L), float(2 / pi * gmpy2.log(Q(n)) + 1) * (1 + 1e-12), 1. / ((1 << (2*n - 1)) * math.factorial(n)) * (1 + 1e-12)
def scalarB(rf, hx, hy):
    """cert.scalar for one xi-cell (hx: ball ()) and J th-cells (hy: ball (J,)): gx (P+1, P, n), gy (J, P, P+1, n), Iu (J, P+2, P+2, n)"""
    P = rf.P; n = P * P + 4 * P; J = hy.shape[0]; m = np.arange(P * P).reshape(P, P); E = [np.arange(P * P + t * P, P * P + t * P + P) for t in range(4)]
    Dx = rf.D * hx.inv(); sx = hx.sqrt().inv(); Dy = rf.D[None] * hy.inv()[:, None, None]; sy = hy.sqrt().inv(); gx = bz(P + 1, P, n); gy = bz(J, P, P + 1, n)
    for j in range(P):
        gx.put((slice(None), j, m[:, j]), Dx[:, :P]); gx.put((slice(None), j, E[0][j]), rf.D[:, P] * sx); gx.put((slice(None), j, E[1][j]), rf.D[:, P + 1] * sx)
        for c in range(P): gy.put((slice(None), j, slice(None), m[j, c]), Dy[:, :, c])
        gy.put((slice(None), j, slice(None), E[2][j]), rf.D[None, :, P] * sy[:, None]); gy.put((slice(None), j, slice(None), E[3][j]), rf.D[None, :, P + 1] * sy[:, None])
    u = bz(J, P + 2, P + 2, n)
    for i in range(P): u.m[:, i, range(P), m[i]] = 1
    u.put((slice(None), P, slice(None, P)), (gx[P - 1] * (hx * rf.r1))[None]); u.put((slice(None), P + 1, slice(None, P)), (gx[P] * (hx * rf.r2))[None])
    u.put((slice(None), slice(None, P), P), gy[:, :, P - 1] * (hy * rf.r1)[:, None, None]); u.put((slice(None), slice(None, P), P + 1), gy[:, :, P] * (hy * rf.r2)[:, None, None]); return gx, gy, u
def tauc(hx, P):
    """Exponential moments and residual norm. Work at 512 bits and
    enlarge each endpoint by 2^-400 absolutely before joining."""
    assert P == 6
    def at(A):
        ce = []
        for k in range(P+1):
            t = A**k * math.factorial(k) / math.factorial(2*k+1)
            total = t
            for m in range(k,100):
                t *= A*(m+1)/((m+1-k)*(m+k+2))
                total += t
            ce.append(gmpy2.sqrt(A*(2*k+1))*total)
        return ce, gmpy2.expm1(2*A)/2 - sum(c*c for c in ce[:P])
    def join(l,h):
        assert 0<l<=h
        m = ld((l+h)/2)
        return B(m.m, (m.r+float(h-l)/2+1e-300)*(1+1e-12))
    with gmpy2.context(precision=512):
        pad=Q(2)**-400
        mid = mq(hx.m)
        lo,hi = mid-2*float(hx.r)-pad,mid+2*float(hx.r)+pad
        assert 1e-7<lo<=hi<.5
        (cl,tl),(ch,th) = at(lo),at(hi)
        assert tl > 2*pad
        return stack([join(a-pad,b+pad) for a,b in zip(cl,ch)]),join(gmpy2.sqrt(tl-pad)-pad,gmpy2.sqrt(th+pad)+pad)
FIELDS = dict(rA=[(1, 0, 1)], rB=[(-1, 1, 0)], rAx=[(1, 1, 1), (-1, 0, 1)], rAt=[(1, 0, 2)], rBx=[(1, 1, 0), (-1, 2, 0)], rBt=[(-1, 1, 1)])      # w0 r-components and derivatives: (sign, m, l) of d_xi^m d_th^l psi0
def sinb(b): return bl.fun(gmpy2.sin, b, 1.)
def cosb(b): return bl.fun(gmpy2.cos, b, 1.)
class Rig(cert.Cert):
    def __init__(s, par, R, Ro, o, F=None):
        if o['anchor']:
            from spline_sup import table
            assert F is None and o['extended']==1 and o['tube']==o['sym']==1
            assert o['tv']==o['tw']==.0625 and o['al']==.5
            F=flowb.anchor(o['anchor'])
            s.u_,s.S=table(F)
        else:
            F=F or flowb.Flow()
            s.u_,s.S=F.sups()
        s.F=F; o = dict(o, lam=F.lam, nq=14); s.thp = s.u_ * np.pi / F.nth; s.rb = RefB(o['p'], o['nq']); s.lam = F.lam
        assert len(F.u) == 1, 'tau orders k >= 1: add sum tmax^k sup|s_k| to eps (eps_add)'
        super().__init__(par, R, Ro, o, (F, None))
        s.bxb = B(s.bx); s.bxb.put(s.ncut, ld(gmpy2.log(Q(R)))); s.bxb.put(-1, ld(gmpy2.log(Q(Ro)))); s.byb = B(s.by); s.byb.put(-1, bl.PI)
        for t, bb, bf in ((s.tx, 'bxb', s.bx), (s.ty, 'byb', s.by)):
            ix = np.searchsorted(bf, t); assert (bf[ix] == t).all(); setattr(s, bb[:2] + 'K', getattr(s, bb)[ix])
        s.hxb = s.bxb[1:] - s.bxb[:-1]; s.hyb = s.byb[1:] - s.byb[:-1]
        assert np.count_nonzero(s.tx==s.bx[s.ncut])==4
        assert s.bx[0]==s.by[0]==0 and s.hxb.lo().min()>1e-7 and s.hyb.lo().min()>1e-7
        assert np.all(s.hxb.hi()<.5) and s.bxb[s.ncut].hi()<8.8125
        assert np.all(abs(s.thp-(B(s.u_)*bl.PI/F.nth).m)<1e-13)
        for t,br in ((s.tx,s.bx),(s.ty,s.by)):
            j = np.searchsorted(t,(br[1:]+br[:-1])*.5)
            assert np.array_equal(t[j-1],br[:-1]) and np.array_equal(t[j],br[1:])
    # ---- interpolation errors (upper bounds as doubles)
    def sup(s, o, x0, x1, y0, y1):
        e = np.nonzero((s.F.bx[1:] >= x0 - 1e-12) & (s.F.bx[:-1] <= x1 + 1e-12))[0]; p = np.nonzero((s.thp[1:] >= y0 - 1e-12) & (s.thp[:-1] <= y1 + 1e-12))[0]; assert len(e) and len(p); return s.S[o][np.ix_(e, p)].max()
    def eps(s, x0, x1, y0, y1, n=7):
        """{field: bound of |field - its tensor interpolant of degree n - 1|} on [x0, x1] x [y0, y1] (doubles, outward), r cos th and r sin th at n + 2"""
        Lam, om = s.rb.cheb(n)[2:]; hx, hy = x1 - x0, y1 - y0; ex = lambda m: (1 + 2 * x1 + 2 * m) * ex64(-x0) * (1 + 1e-12); out = {}
        for k, parts in FIELDS.items():
            a = sum(s.sup((m + n, l), x0, x1, y0, y1) + ex(m + n) for _, m, l in parts); b = sum(s.sup((m, l + n), x0, x1, y0, y1) + ex(m) for _, m, l in parts); out[k] = (om * powi(hx,n) * a + Lam * om * powi(hy,n) * b) * (1 + 1e-12)
        L9, om9 = s.rb.cheb(n + 2)[2:]; out['rc'] = (om9 * powi(hx,n+2) + L9 * om9 * powi(hy,n+2)) * ex64(x1) * (1 + 1e-12); return out
    def epsL(s, y0, y1, n=7):                                         # lam/2 rA on the circle xi = L, in th only
        L = s.bxb[s.ncut]; x0, x1 = L.lo(), L.hi(); om = s.rb.cheb(n)[3]; return s.lam / 2 * om * powi(y1-y0,n) * (s.sup((0, 1 + n), x0, x1, y0, y1) + (1 + 2 * x1) * ex64(-x0)) * (1 + 1e-12)
    def mesh(s, R, Ro, o):
        bx, n, by = cert.meshes(R, Ro, o, s.F, None, s.rb.c.m.astype(float), s.rb.cc.m.astype(float)); et = o.get('et', 1e-2)
        while True:                                                   # wake: bisect th-cells until lam sum eps <= et in the near region
            bad = np.zeros(len(by) - 1, bool)
            for j in range(len(by) - 1):
                for i in range(n):
                    e = s.eps(bx[i], bx[i + 1] + 1e-12, by[j], by[j + 1] + 1e-12)
                    if s.lam * sum(v for k, v in e.items() if k != 'rc') > et: bad[j] = True; break
            if not bad.any(): return bx, n, by
            by = np.sort(np.r_[by, (by[:-1] + by[1:])[bad] / 2])
    # ---- the certified build
    def psi(s, xn, yn, nd):
        """{(m, l): d_xi^m d_th^l psi0 for m + l < nd} at the nodes xn (a,) x yn (J, b) (balls): balls (J, a, b)"""
        F = s.F; p = F.p; a = xn.shape[0]; tn = yn * (ld(F.nth) * bl.PI.inv())
        jj = np.clip(np.searchsorted(F.tx, xn.m.astype(float)) - 1, p, F.nx - 1); assert (F.tx[jj] <= xn.lo()).all() and (xn.hi() <= F.tx[jj + 1]).all(), 'xi node on a flow knot'
        idx = jj[:, None] - p + np.arange(p + 1); R = F.rows(tn, nd, ii=np.unique(idx), slack=0); Bx = bl.basis(F.tx, p, jj, xn.re(a, 1), nd); e = bl.expb(-xn); T = dict(S=sinb(yn), C=cosb(yn)); out = {}
        EX = {(0, 0): (-1, -2, 'S'), (1, 0): (-1, 2, 'S'), (0, 1): (-1, -2, 'C'), (2, 0): (3, -2, 'S'), (1, 1): (-1, 2, 'C'), (0, 2): (1, 2, 'S')}
        for m in range(nd):
            for l in range(nd - m):
                sp_ = stack([mul(Bx[m][q], R[l][idx[q]].re(p + 1, -1)).re(*yn.shape) for q in range(a)], 1); c0, c1, t = EX[m, l]
                out[m, l] = sp_ + ((xn * LD(c1) + LD(c0)) * e)[None, :, None] * T[t][:, None, :]
        return out
    @staticmethod
    def tailerr(Ad, x0, x1, hx, ramp, a, W, qe, circ=False, flux=False):
        """upper bounds of |f - its interpolant at the nq = 14 Gauss points| on [x0, x1] for f = ct, dx of the tail: M(rho) (hx/rho)^14 (14!)^2/28!, M(rho) >= |f| on the
        rho-neighbourhood in C (|e^-z| <= e^(rho - x0), |z| <= x1 + rho, |t| <= T); qe = (14!)^2/28! rounded up"""
        best = [math.inf] * 3
        for rho in (1., 2., 4., 8., 14.):
            with gmpy2.context(precision=160):
                E = Q(Ad) * gmpy2.exp(rho - Q(x0)); X = Q(x1) + rho
                if ramp and circ:
                    T = (Q(x1) - a + rho) / W
                    C0 = T**3 * (10 + 15*T + 6*T**2)
                    C1 = 30*T**2*(1+T)**2/W
                    C2 = 60*T*(1+T)*(1+2*T)/(W*W)
                    if flux:
                        C3 = 60*(1+6*T+6*T**2)/(W*W*W)
                        Mc, Md, Mg = E*C1, E*(C1+C2), E*(C3+2*C2)
                    else:
                        Mc, Md, Mg = E*C0, E*(C0+C1), E*(C2+2*C1)
                elif ramp:
                    T = (Q(x1) - a + rho) / W; C0 = 35 * T**4 + 84 * T**5 + 70 * T**6 + 20 * T**7; C1 = 140 * T**3 * (1 + T)**3 / W; C2 = 420 * T**2 * (1 + T)**2 * (1 + 2 * T) / (W*W)
                    Mc, Md = E * (C0 + C1 * X), E * (C0 + C1 * (2 + X) + C2 * X)
                    C3 = 840 * T * (1 + T) * ((1 + 2 * T)**2 + T * (1 + T)) / (W*W*W)
                    Mg = E * ((3 + 2 * X) * C2 + X * C3 + 4 * C1)
                else: Mc = Md = 0 if flux else E; Mg = 0
                f = (Q(hx) / rho)**14 * qe; best = [min(b0, float(M * f) * (1 + 1e-10)) for b0, M in zip(best, (Mc, Md, Mg))]
        return best
    def build(s, b):
        rf, o = s.rb, s.o; P, k, nq = rf.P, o['k'], rf.nq; n1 = P * P + 4 * P; nv = 2 * n1; nw0 = (k + 1)**2; nt = s.nt; nwl = nw0 + nt; nl = nv + nwl; iT = nv + nw0
        lam = o['lamx'] or s.lam; lB = B(LD(lam)); sl = slice(None); flip = -1. if o['flip'] == 1 else 1.; gflip = -1. if o['flip'] == 2 else 1.      # controls: flip 1 the flow term in N, 2 the flow term in the W coupling
        assert o['tp'] >= 1 and 0 < o['kt'] < 1 and o['p'] == 5 and k == 5 and 1 <= o['mu'] <= 4 and nq == 14
        # phi = al * (v + w), J divided by al * (lambda / lam).
        al = o['al']; assert 0 < al <= 1 and 1 - al == float(Q(1) - Q(al)) and Q(1 - al) == 1 - Q(al)
        mix = LD(1 - al); gb = ld(2 - Q(al) - 1 / (Q(al) * Q(b)**2))
        dm = Q(.025) / Q(23.465) * (1 + Q(1e-9)); c2 = float(dm / (1 - dm)) * (1 + 1e-12)
        gbp = gb - (gb + mix) * LD(c2); kw = al + c2
        kB = B(LD(o['kt'])); s.gmin = 9.
        tube = None; outer = B(LD(al)) + LD(c2)
        if o['tube']:
            from tube import Tube
            assert o['extended'] in (0, 1)
            tube = Tube(o['extended']); tv, tw = o['tv'], o['tw']
            assert min(tv, tw, o['tube']) > 0
            if o['sym']:
                # h=v+w. 2 ||sym grad h||^2 = ||grad h||^2 on the whole domain.
                assert tv == tw and Q(1-al-tv) == 1-Q(al)-Q(tv) and 1-al-tv>=0
                mix = LD(1-al-tv)
                outer = outer + LD(tv)
            gbp = gbp - LD(tv); kw = (kw + tw) * (1 + 1e-14)
            print('tube', tube.pin, 'factor', o['tube'], 'energy prices', tv, tw, 'sym', o['sym'], flush=True)
        if nt:                                                        # the vortex tail (Section 10): ramp from log R to the first mesh line past log R + ring
            assert s.par=='a' and o['circ'] in (0,1,2)
            assert s.tl==([('g',(0.,0.))] if o['circ']==2 else [])+[('v',(0.,0.))]
            ir2 = int(np.searchsorted(s.bx, s.bx[s.ncut] + o['ring'])); assert s.ncut < ir2 < s.nx; s.ir2 = ir2
            aT, WT = s.bxb[s.ncut], s.bxb[ir2] - s.bxb[s.ncut]; Wi = WT.inv(); Ad = 1.; AB = B(LD(Ad))
            assert WT.lo() >= 1.5 and (s.bxb[ir2-1] - aT).hi() < 1.5
            aLo, WLo = float(aT.lo()), float(WT.lo()); f14 = math.factorial(14); qe = f14 * f14 / math.factorial(28) * (1 + 1e-12); qg = f14 / math.factorial(28) * (1 + 1e-12)
        inter = np.r_[0:P * P, n1:n1 + P * P]; keepl = np.setdiff1d(np.arange(nl), inter); kall = np.r_[keepl, nl:nl + 4]; nk = len(kall); qq = np.searchsorted(kall, [n1 + P * P + 2 * P, n1 + P * P + 3 * P])
        F2 = rf.F[:, :P + 2]; Ft = rf.Ft; c7, L7, Lam7, _ = rf.cheb(7); c9, L9, _, _ = rf.cheb(9); G7 = lambda v: mul(mul(L7, v), L7.T).re(v.shape[0], nq * nq); G9 = lambda v: mul(mul(L9, v), L9.T).re(v.shape[0], nq * nq)
        lo = np.zeros((nq, nq), bool); lo[:P, :P] = 1; bA = np.zeros_like(lo); bA[P:, :P] = 1; bB = bA.T.copy(); bC = ~(lo | bA | bB)
        up = lambda *t: sum(t) + 1e-12 * sum(np.abs(x) for x in t) + 1e-300
        supv = lambda v: (lambda h, l: up(h, ((Lam7*Lam7) - 1) * (h - l) / 2 * (1 + 1e-12)))(v.hi().max((1, 2)), v.lo().min((1, 2)))
        supa = lambda v: (lambda h, l: up(np.maximum(np.abs(h), np.abs(l)), ((Lam7*Lam7) - 1) * (h - l) / 2 * (1 + 1e-12)))(v.hi().max((1, 2)), v.lo().min((1, 2)))
        L = s.bxb[s.ncut]; n = s.ne + s.nw + nt; out = []; s.cols = []; yy = np.concatenate([s.by[j] + (s.by[j + 1] - s.by[j]) * s.rf.x for j in range(s.ny)])
        stream = o['stream']
        if stream:
            from front import Numeric
            assert not hasattr(s, 'only')
            allQ, minusW = Numeric(s), Numeric(s, W=True)
        for i in getattr(s, 'only', range(s.nx)):                  # only: a list of columns, for tests
            t0_ = time.time(); x0, x1, hx = s.bxb[i], s.bxb[i + 1], s.hxb[i]; hxf = s.bx[i + 1] - s.bx[i]; inn = i < s.ncut; xq = x0 + hx * rf.x; cutl, cutr = i == s.ncut - 1, i == s.ncut; rg = nt and i >= s.ncut; ramp = rg and i < ir2
            if rg:                                                    # tail columns ct, dx (functions of xi): exact values at the Gauss points, interpolation errors ect, edx
                eX = bl.expb(-xq) * AB
                if ramp and o['circ']:
                    t_=(xq-aT)*Wi; u_=LD(1)-t_
                    c0=t_*t_*t_*(LD(10)-t_*(LD(15)-t_*LD(6)))
                    c1=LD(30)*t_*t_*u_*u_*Wi
                    c2r=LD(60)*t_*u_*(LD(1)-LD(2)*t_)*Wi*Wi
                elif ramp: t_ = (xq - aT) * Wi; c0 = t_ * t_ * t_ * t_ * (LD(35) - t_ * LD(84) + t_ * t_ * LD(70) - t_ * t_ * t_ * LD(20)); c1 = t_ * t_ * t_ * (LD(1) - t_) * (LD(1) - t_) * (LD(1) - t_) * Wi * LD(140); c2r = t_ * t_ * (LD(1) - t_) * (LD(1) - t_) * (LD(1) - t_ * LD(2)) * Wi * Wi * LD(420)
                else: c0, c1, c2r = bz(nq) + LD(1), bz(nq), bz(nq)
                if o['circ']:
                    ctv,dxv=eX*c0,eX*(c0-c1)
                    f1v=f2v=c1
                    lap=eX*(c2r-LD(2)*c1)
                else:
                    ctv, dxv = eX * (c0 + c1 * xq), -(eX * ((c1 * (LD(2) - xq) + c2r * xq) - c0))
                    f1v, f2v = c1 * (xq + LD(1)), c1 * (LD(2) - xq) + c2r * xq
                if ramp and not o['circ']:
                    u_ = LD(1) - t_; v_ = LD(1) - t_ * LD(2)
                    c3r = t_ * u_ * (v_ * v_ - t_ * u_) * Wi * Wi * Wi * LD(840)
                    lap = eX * (c2r * (LD(3) - xq * LD(2)) + xq * c3r - c1 * LD(4))
                args=(Ad,float(x0.lo()),float(x1.hi()),float(hx.hi()),ramp,aLo,WLo,qe,o['circ'])
                errors=[s.tailerr(*args)]
                if nt==2:
                    c3r=LD(60)*(LD(1)-LD(6)*t_*u_)*Wi*Wi*Wi if ramp else bz(nq)
                    errors.insert(0,s.tailerr(*args,flux=True))
                    ctv,dxv=stack([eX*c1,ctv],1),stack([eX*(c1-c2r),dxv],1)
                    f1v=f2v=stack([c2r,c1],1)
                    lap=stack([eX*(c3r-LD(2)*c2r),lap],1)
            ix = np.searchsorted(s.tx, (s.bx[i] + s.bx[i + 1]) / 2) - 1; ixw = np.arange(ix - k, ix + 1); Bx = [v[0] for v in bl.basis(s.bxK, k, np.array([ix]), xq.re(1, nq), 3)]
            ce, te = tauc(hx, P); ehx = bl.expb(hx); mt = float((rf.cc * hx).inv().lo()); ktm = kB * B(LD(mt)); xn7, xn9 = x0 + hx * c7, x0 + hx * c9; blk = []
            if cutl or cutr:
                BL = bl.basis(s.bxK, k, np.array([ix]), L.re(1, 1), 2); B0, B1 = BL[0][0, 0], BL[1][0, 0]
                fl = o['fl'] * lam * np.abs(s.flow(np.array([float(L.m)]), yy)['rA'][0]).max()
            for js in np.array_split(np.arange(s.ny), max(1, int(np.ceil(s.ny / o['chunk'])))):
                J = len(js); y0, hy = s.byb[js], s.hyb[js]; hyf = s.by[js + 1] - s.by[js]; yq = y0[:, None] + hy[:, None] * rf.x[None]; gx, gy, Iu = scalarB(rf, hx, hy); M = bz(J, nl, nl)
                ylo, yhi = s.byb[js].lo(), s.byb[js + 1].hi(); x0f, x1f = float(x0.lo()), float(x1.hi())
                if inn: ep = [s.eps(x0f, x1f, a_, b_) for a_, b_ in zip(ylo, yhi)]
                else: L9_, om9 = rf.cheb(9)[2:]; ep = [dict(rc=(om9 * powi(x1f-x0f,9) + L9_ * om9 * powi(b_-a_,9)) * ex64(x1f) * (1 + 1e-12)) for a_, b_ in zip(ylo, yhi)]
                E = {f: np.array([e.get(f, 0.) for e in ep]) for f in list(FIELDS) + ['rc']}; eU = E['rc'] + E['rA'] * inn; eV = E['rc'] + E['rB'] * inn
                e11, e12, e22 = 2 * lam * E['rAx'], lam * (E['rAt'] + E['rB'] + E['rBx']), 2 * lam * (E['rBt'] + E['rA'])
                d11 = up(e11, e12, lam * eU, lam * eV, lam * E['rAx'], lam * E['rBx']); d22 = up(e22, e12, lam * eU, lam * eV, lam * E['rAt'], lam * E['rB'], lam * E['rBt'], lam * E['rA'])
                if tube and (inn or cutr):
                    # d = flow minus reference. Integrate v.grad d by parts.
                    # Against trace-free grad w the squared multiplier norm of
                    # d tensor v + v tensor d is exactly 2 |v|^2 |d|^2.
                    dev = tube.bound(x0f, x1f, ylo, yhi) * o['tube'] * (1 + 1e-12)
                    if inn:
                        vol = (9/32)*dev if o['anchor'] else dev
                        loss = vol*vol * (1 / tv if o['sym'] else 1 / tv + 2 / tw)
                        d11, d22 = up(d11, loss), up(d22, loss)
                    if o['anchor']:dev = (25/32)*dev  # circle price, Section 10
                if ramp: d11, d22 = up(d11, o['thg']), up(d22, o['thg'])      # Young price of the th-quadrature error of the tail's g
                # gradient energy, divergence constraint, values of v at the Gauss points
                gr = gx.re(1, (P + 1) * P, n1); E0 = gram(cat([B(np.broadcast_to(gr.m, (J,) + gr.shape[1:]), np.broadcast_to(gr.r, (J,) + gr.shape[1:])), gy.re(J, P * (P + 1), n1)], 1))
                M.put((sl, slice(0, n1), slice(0, n1)), E0 * gbp, True); M.put((sl, slice(n1, nv), slice(n1, nv)), E0 * (gbp - kB), True)
                Cm = bz(J, P, P, nl); Cm.put((sl, sl, sl, slice(0, n1)), gx[:P][None]); Cm.put((sl, sl, sl, slice(n1, nv)), gy[:, :, :P])
                for a in range(P):
                    assert not Cm.m[:, a, range(P), a * P + np.arange(P)].any()
                    Cm.m[:, a, range(P), a * P + np.arange(P)] = 1
                Cc = Cm.re(J, P * P, nl)[:, 1:]
                V = mul(F2, mul(F2, Iu.re(J, P + 2, (P + 2) * n1)).re(J * nq, P + 2, n1)).re(J, nq * nq, n1) * (hx * hy).sqrt().inv()[:, None, None]
                # the spline space W and its fields
                idy = np.searchsorted(s.ty, (s.by[js] + s.by[js + 1]) / 2) - 1; By = bl.basis(s.byK, k, idy, yq, 3)
                t2 = lambda a, c: (Bx[a][None, :, None, :, None] * By[c][:, None, :, None, :]).re(J, nq * nq, nw0); X, Xx, Xt, Xxx, Xxt, Xtt = t2(0, 0), t2(1, 0), t2(0, 1), t2(2, 0), t2(1, 1), t2(0, 2)
                c_, d_, cx, dx, ct, dt = Xt, -(X + Xx), Xxt, -(Xx + Xxx), Xtt + X + Xx, -Xxt
                wq2 = ((rf.w * hx)[None, :, None] * (rf.w[None] * hy[:, None])[:, None, :]).re(J, nq * nq); wq = wq2.sqrt()[:, :, None]
                sc = lambda kap: (np.sqrt(kap) * (1 + 2.**-50))[:, None, None]; kU, kV = up(kw, lam * eU), up(kw, lam * eV)
                zT = bz(J, nq * nq, nt); pad = lambda r: cat([r, zT], 2) if nt else r; hxy = (hx * hy).hi()
                if rg:                                                # (1 + c2) |w|^2 <= (1 + c2)(1 + thw) Q(spline + interpolated tail) + (1 + c2)(1 + 1/thw) |tail error|^2; rU, rV errors on the spline part only
                    tq = lambda v: (v.re(1, nq, 1, nt) + bz(J, nq, nq, 1)).re(J, nq * nq, nt); kW = np.full(J, up(kw * (1 + o['thw'])))
                    wr = [r * sc(kW) for r in (pad(cx), cat([dx, tq(dxv)], 2), cat([ct, tq(ctv)], 2), pad(dt))] + [pad(r) * sc(k_) for r, k_ in ((cx, lam * eU), (dx, lam * eU), (ct, lam * eV), (dt, lam * eV))]
                else: wr = [pad(r) for r in [cx * sc(kU), dx * sc(kU), ct * sc(kV), dt * sc(kV)] + ([c_ * sc(up(lam * E['rAx'], lam * E['rAt'], lam * E['rB'])), d_ * sc(up(lam * E['rBx'], lam * E['rBt'], lam * E['rA']))] if inn else [])]
                M.put((sl, slice(nv, nl), slice(nv, nl)), -gram(cat([r * wq for r in wr], 1)), True)
                if rg:
                    for jT,(ect,edx,_) in enumerate(errors):
                        M.put((sl,iT+jT,iT+jT),B(-np.asarray(up(kw*(1+1/o['thw'])*hxy*nt*(ect*ect+edx*edx)),LD)),True)
                # coefficients: interpolants at the Gauss points (Ng, g) and their node values (Nn, for sigma)
                yn9 = y0[:, None] + hy[:, None] * c9[None]; rcg = G9(bl.expb(xn9)[None, :, None] * cosb(yn9)[:, None, :]); rsg = G9(bl.expb(xn9)[None, :, None] * sinb(yn9)[:, None, :]); rU, rV = rcg, -rsg
                one = bz(J, 7, 7) + LD(1); N11n, N12n, N22n = one * (gbp * LD(-3)) - d11[:, None, None], one * LD(0), one * gbp - d22[:, None, None]
                if inn:
                    yn7 = y0[:, None] + hy[:, None] * c7[None]; ps = s.psi(xn7, yn7, 3); fn = {f: functools.reduce(lambda u, w: u + w, [ps[m, l] * LD(g) for g, m, l in parts]) for f, parts in FIELDS.items()}; fg = {f: G7(v) for f, v in fn.items()}
                    rU, rV = rU + fg['rA'], rV + fg['rB']; ff = lB * LD(flip)
                    N11n = N11n + fn['rAx'] * (ff * LD(2)); N12n = (fn['rAt'] - fn['rB'] + fn['rBx']) * ff; N22n = N22n + (fn['rBt'] + fn['rA']) * (ff * LD(2))
                    N11 = (fg['rAx'] * (ff * LD(2))) + (gbp * LD(-3)) - d11[:, None]; N12 = (fg['rAt'] - fg['rB'] + fg['rBx']) * ff; N22 = (fg['rBt'] + fg['rA']) * (ff * LD(2)) + gbp - d22[:, None]
                else: N11, N12, N22 = N11n[:, :1, 0] + bz(J, nq * nq), bz(J, nq * nq), N22n[:, :1, 0] + bz(J, nq * nq)
                col = lambda a: a[:, :, None]; g1 = -((col(rU) * cx + col(rV) * ct) * lB); g2 = -((col(rU) * dx + col(rV) * dt) * lB)
                if inn: g1 = g1 + (col(fg['rAx']) * c_ + col(fg['rBx']) * d_) * (lB * LD(gflip)); g2 = g2 + (col(fg['rAt'] - fg['rB']) * c_ + col(fg['rBt'] + fg['rA']) * d_) * (lB * LD(gflip))
                if mix:
                    # grad v : grad w = a_x cx + b_x dx + a_t ct + b_t dt + a dt - b ct.
                    # Each spline factor has degree <= p in both coordinates.
                    g1, g2 = g1 + dt * mix, g2 - ct * mix
                    def moments(f):
                        t = mul(Ft[:P], f.re(J, nq, nq * nw0)).re(J * P, nq, nw0)
                        return mul(Ft[:P], t).re(J, P * P, nw0) * (hx * hy).sqrt()[:, None, None]
                    for offset, fx, fy in ((0, cx, ct), (n1, dx, dt)):
                        H = (mul(gx[:P].re(P * P, n1).T, moments(fx)) +
                             mul(gy[:, :, :P].re(J, P * P, n1).T, moments(fy))) * mix
                        vv, ww = slice(offset, offset + n1), slice(nv, iT)
                        M.put((sl, vv, ww), H, True); M.put((sl, ww, vv), H.T, True)
                if ramp:                                              # the tail's g in closed form: lam A sin th c1 (1 + xi), lam A cos th (c1 (2 - xi) + c2 xi); 0 past the ramp
                    tg = lambda f, T_: (f.re(1,nq,1,nt) * T_[:,None,:,None]).re(J,nq*nq,nt) * (lB * AB); g1, g2 = cat([g1, tg(f1v, sinb(yq))], 2), cat([g2, tg(f2v, cosb(yq)) + tq(lap * mix)], 2)
                    sW = 140 / 64 / WLo; x1u = float(x1.hi()); dg = lam * Ad * qg * powi(hy.hi()[None,:],14) * np.array([sW * (1 + x1u), sW * (2 + x1u) + 420 / 16 / (WLo*WLo) * x1u])[:, None] * (1 + 1e-10)
                    for jT,(_,_,elap) in enumerate(errors):
                        if o['circ']:
                            high=6/(WLo*WLo) if jT+1<nt else 1.875/WLo
                            dg=lam*Ad*qg*powi(hy.hi()[None,:],14)*np.full((2,1),high)*(1+1e-10)
                        loss=nt*hxy*(dg[0]*dg[0]+np.square(dg[1]+(1-al)*elap))/o['thg']
                        M.put((sl,iT+jT,iT+jT),B(-np.asarray(up(loss),LD)),True)
                else: g1, g2 = pad(g1), pad(g2)
                Vw = V * col(wq2); NV = [col(N11) * V, col(N12) * V, col(N22) * V]
                Y = cat([mul(Vw.T, cat([NV[0], NV[1], g1 * LD(2)], 2)), mul(Vw.T, cat([NV[1], NV[2], g2 * LD(2)], 2)), bz(J, nwl, nl)], 1); M = M + (Y + Y.T) * LD(.5)
                T = [mul(Ft, mul(Ft, z.re(J, nq, nq * nl)).re(J * nq, nq, nl)).re(J, nq, nq, nl) * (hx * hy).sqrt()[:, None, None, None] for z in (cat([NV[0], NV[1], g1], 2), cat([NV[1], NV[2], g2], 2))]
                sig = np.maximum(0., up(supv(-(N11n + N22n) * LD(.5)), np.sqrt(up(np.square(supa((N11n - N22n) * LD(.5))), np.square(supa(N12n)))) * (1 + 1e-15)))
                pr = [bz(J), bz(J), bz(J)]; hC = B(np.where(hxf < hyf, hx.m, hy.m), np.where(hxf < hyf, hx.r, hy.r)); By0 = By
                def edge(end, D, ell, fl_, eL=None, wv=None, minusD=None):
                    nonlocal M, hC
                    e = rf.e1 if end else rf.e0; t0 = bz(J, 2, P + 2, nl); Iv = Iu[:, :P, P:].re(J, P, 2 * n1); tr0 = mul(e[:P].re(1, P), Iv).re(J, 2, n1) * hx.sqrt().inv(); d = mul(rf.dF[:, :P] * rf.wsq[:, None], Iv).re(J, nq * 2, n1) * hx.inv()
                    for c in (0, 1): t0.m[:, c, range(P), c * n1 + P * P + (P if end else 0) + np.arange(P)] = 1; t0.put((sl, c, slice(P, P + 2), slice(c * n1, (c + 1) * n1)), tr0)
                    val = mul(F2, t0.re(J * 2, P + 2, nl)).re(J, 2, nq, nl) * hy.sqrt().inv()[:, None, None, None]; w = (rf.w[None] * hy[:, None])[:, None, :, None]; FF = D[:, :, :, None] * val + ell
                    Xe = mul((val * w).re(J, 2 * nq, nl).T, (FF + ell).re(J, 2 * nq, nl)); M = M + (Xe + Xe.T) * LD(.5)
                    ka = o['kap'] * np.maximum(D.a().max((1, 2)), fl_); q = up(ka, np.maximum(0., (-D).hi().max((1, 2)) if minusD is None else minusD)); hi = mul(Ft, FF.re(J * 2, nq, nl)).re(J, 2, nq, nl)[:, :, P:] * hy.sqrt()[:, None, None, None]
                    sg = o['sg']; ze = np.minimum(o['zf'] * float(gbp.lo()) / (q * (1 + sg)) * (1 - 1e-12), (rf.cc * B(np.minimum(hy.lo(), (hx * LD(1.5)).lo()))).lo())
                    assert np.all(ka>0) and np.all(ze>0) and sg>0
                    qB, zB = B(LD(1) * q), B(LD(1) * ze); gd = gram(d) * (qB * zB * (B(LD(1)) + B(LD(1)) / B(LD(sg))))[:, None, None]
                    M.put((sl, slice(0, n1), slice(0, n1)), -gd, True); M.put((sl, slice(n1, nv), slice(n1, nv)), -gd, True); M = M - gram(hi.re(J, 2 * (nq - P), nl)) * B(LD(1) * ka).inv()[:, None, None]
                    if eL is not None: M.put((sl, slice(nv, iT), slice(nv, iT)), -(gram(wv * cat([(rf.w[None] * hy[:, None]).sqrt()] * 2, 1)[:, :, None]) * eL[:, None, None]), True)
                    tr = qB * (zB.inv() + hx.inv()) * hy * hy; pr[0] = pr[0] + tr * (rf.c * rf.c); pr[1] = pr[1] + tr * (rf.cc * rf.cc); pr[2] = pr[2] + qB * zB * (B(LD(1))+LD(sg)); hC = hy
                if cutl or cutr:
                    rAn = s.psi(L.re(1), y0[:, None] + hy[:, None] * c7[None], 2)[0, 1]; Lh = mul(L7, rAn.tr(0, 2, 1)).re(J, nq) * (lB * LD(.5)); eL = np.array([s.epsL(a_, b_) for a_, b_ in zip(ylo, yhi)]) * (1 + 1e-12)
                    wv = cat([(B0[None, None, :, None] * By0[1][:, :, None, :]).re(J, nq, nw0), -((B0 + B1)[None, None, :, None] * By0[0][:, :, None, :]).re(J, nq, nw0)], 1)
                    ell = bz(J, 2, nq, nl); ell.put((sl, sl, sl, slice(nv, iT)), wv.re(J, 2, nq, nw0) * Lh[:, None, :, None]); edgeV, edgeW = 2 * eL, eL
                    if tube and o['sym']:
                        # Half of 2D(|v|^2+|v+w|^2) on this side.
                        edgeV, edgeW = up(edgeV, 2 * dev), up(edgeW, dev)
                        ell.put((sl, sl, sl, slice(nv, iT)), wv.re(J, 2, nq, nw0) * (Lh - dev[:, None])[:, None, :, None])
                    elif tube:
                        # Half the circle on each side. Bound 3D|v|^2 + 4D|v||w|
                        # by 5D|v|^2 + 2D|w|^2 before halving.
                        edgeV, edgeW = up(edgeV, 2.5 * dev), up(edgeW, dev)
                    Dl = Lh - edgeV[:, None]
                    # D is a polynomial of degree six. Bound its negative part between nodes too.
                    md = -(rAn[:, 0] * (lB * LD(.5))) + edgeV[:, None]
                    mh, ml = md.hi().max(1), md.lo().min(1)
                    edge(cutl, stack([Dl, Dl], 1), ell, fl, edgeW, wv, up(mh, (Lam7 - 1) * (mh - ml) * .5))
                if i == s.nx - 1:
                    le = bz(J, 2, nq, nl)
                    # The vortex drift plus pressure vanishes identically beyond the ramp.
                    edge(True, stack([bz(J, nq) + gbp * LD(-2), bz(J, nq)], 1), le, 0.)
                gam = [gbp - kB - (rf.c * hx) * (rf.c * hx) * sig, gbp - kB - (rf.c * hy) * (rf.c * hy) * sig - pr[0], gbp - kB - (rf.cc * hC) * (rf.cc * hC) * sig - pr[1]]
                gl = np.array([g.lo() for g in gam]); g3 = (gbp - kB - pr[2]).lo(); s.gmin = min(s.gmin, gl.min(), g3.min())
                if gl.min() <= 0 or g3.min() <= 0 or not np.all(np.isfinite(gl)) or not np.all(np.isfinite(g3)): jb = js[np.argmin(np.minimum(gl.min(0), g3))]; s.bad = (i, jb, gl, g3, sig); raise SystemExit('cell %d %d: gamma lo %s, trace %s, sigma %s' % (i, jb, gl.min(1), g3.min(), sig.max()))
                for m_, c, h, g in ((bA, rf.c, hx, gl[0]), (bB, rf.c, hy, gl[1]), (bC, rf.cc, hC, gl[2])):
                    cf = (c * c * h * h * B(LD(o['tp'])) / B(LD(1) * g)).hi(); M = M - gram(cat([T[0][:, m_], T[1][:, m_]], 1)) * (cf if np.ndim(cf) == 0 else cf[:, None, None])
                # node values of the stream function and tau: T_ (nl, nl + 4), its tau term Kt
                sy = hy.sqrt().inv(); T_ = bz(J, nl, nl + 4); T_.m[:, range(nl), range(nl)] = 1; ci = ce[0].inv()
                for e in (0, 1):
                    q = P * P + e * P; T_.m[:, q] = 0; T_.put((sl, q, nl + 2 * e), -sy); T_.put((sl, q, nl + 2 * e + 1), sy)
                    q = n1 + P * P + (2 + e) * P; T_.m[:, q, q] = 0; T_.put((sl, q, q), (-(te * ci)) + bz(J)); T_.put((sl, q, slice(q + 1, q + P)), (-(ce[1:P] * ci))[None] + bz(J, P - 1)); T_.put((sl, q, nl + e), ci + bz(J)); T_.put((sl, q, nl + 2 + e), (-(ehx * ci)) + bz(J))
                Tk = T_[:, keepl][:, :, kall]; aa = hy * LD(mt); al_ = aa.lo(); assert np.all(al_>0); cth = bl.fun(gmpy2.coth, aa, 1.01 / (al_*al_)); csh = bl.fun(gmpy2.csch, aa, 1.01*(1+1/al_)/al_)
                Kt = bz(J, nk, nk); Kt.put((sl, qq[0], qq[0]), cth * ktm); Kt.put((sl, qq[1], qq[1]), cth * ktm); Kt.put((sl, qq[0], qq[1]), -(csh * ktm)); Kt.put((sl, qq[1], qq[0]), -(csh * ktm))
                # KKT condensation of the interior moments: Q >= k^T (S'' - Z^T B' - Z^T E - E^T E / alpha) k on the constraint
                k2 = (o['K2'] / (1 / hxf**2 + 1 / hyf**2))[:, None, None]; Ci = Cc[:, :, inter]; Ck = mul(Cc[:, :, keepl], Tk); Mi = M[:, inter]
                A = Mi[:, :, inter] + gram(Ci) * k2; Bm = mul(Mi[:, :, keepl], Tk) + mul(Ci.T, Ck) * k2; S = mul(Tk.T, mul(M[:, keepl][:, :, keepl], Tk)) + Kt + gram(Ck) * k2
                Am = A.m.astype(float); Am = (Am + Am.transpose(0, 2, 1)) / 2; ni, nc = len(inter), Ci.shape[1]; KK = np.zeros((J, ni + nc, ni + nc)); KK[:, :ni, :ni] = Am; KK[:, :ni, ni:] = -Ci.m.astype(float).transpose(0, 2, 1); KK[:, ni:, :ni] = Ci.m.astype(float)
                sol = np.linalg.solve(KK, np.concatenate([Bm.m.astype(float), Ck.m.astype(float)], 1)); Z, Lm = B(sol[:, :ni]), B(sol[:, ni:])
                Bp = Bm + mul(Ci.T, Lm); S2 = S + mul(Lm.T, Ck) + mul(Ck.T, Lm); Ee = Bp - mul(A, Z)
                a0 = np.linalg.eigvalsh(Am)[:, 0] / 2; Lc = np.linalg.cholesky(Am - a0[:, None, None] * np.eye(ni)); Dl_ = A - B(a0[:, None, None] * np.eye(ni)) - gram(B(Lc).T)
                ad = Dl_.a(); rho = np.maximum(ad.sum(2).max(1), ad.sum(1).max(1)) * (1 + 1e-12); alpha = a0 - rho - 2.**-50 * (a0 + rho); assert (alpha > 0).all(), ('alpha', i, alpha.min())
                Se = S2 - mul(Z.T, Bp) - mul(Z.T, Ee) - gram(Ee) * B(LD(1) * alpha).inv()[:, None, None]; Se = (Se + Se.T) * LD(.5)
                for jj, j in enumerate(js):
                    w_ = s.iw[np.ix_(ixw, idy[jj] - k + np.arange(k + 1))].ravel(); glo = np.full(nl + 4, -1)
                    for c in (0, 1): glo[c * n1 + P * P:(c + 1) * n1] = np.r_[s.ex[i, j, c], s.ex[i + 1, j, c], s.ey[i, j, c], s.ey[i, j + 1, c]]
                    glo[nv:nv + nw0] = np.where(w_ >= 0, w_ + s.ne, -1)
                    if rg: glo[iT:nl] = s.ne + s.nw + np.arange(nt)
                    glo[nl:] = s.vx[i, j], s.vx[i, j + 1], s.vx[i + 1, j], s.vx[i + 1, j + 1]
                    g_ = glo[kall]; mk = g_ >= 0; g_ = g_[mk]; Sm, Sr = Se.m[jj][np.ix_(mk, mk)], Se.r[jj][np.ix_(mk, mk)]; a, c = np.triu_indices(len(g_)); u, v = g_[a], g_[c]; fac = np.where((u == v) & (a != c), 2., 1.)
                    if stream:
                        if nt and i == s.nx-1 and j == s.ny-1:
                            # Exterior energy once, at the last incident leaf.
                            tslot = np.flatnonzero(g_ == n-1); assert len(tslot)==1
                            h = int(tslot[0]); aR = AB / s.Ro
                            entry = B(Sm[h,h],Sr[h,h]) - outer*bl.PI*aR*aR
                            Sm[h,h],Sr[h,h] = entry.m,entry.r
                        allQ.add(g_,Sm,Sr); minusW.add(g_,Sm,Sr)
                        continue
                    md = Sm[a, c].astype(float); rad = (Sr[a, c] + np.abs(Sm[a, c] - md.astype(LD)).astype(float) * (1 + 2.**-50) + 1e-300) * fac; blk.append((np.minimum(u, v), np.maximum(u, v), md * fac, rad))
            if stream:
                s.cols.append(time.time()-t0_)
                if (i+1)%32==0:
                    print('column',i+1,'of',s.nx,'elapsed',round(sum(s.cols)),'s', 'factor',round(allQ.wall+minusW.wall),'s','peak MiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024,flush=True)
                continue
            u, v, md, rad = [np.concatenate(z) for z in zip(*blk)]; mk = lambda d: sp.coo_matrix((d, (u, v)), (n, n)).tocsc(); out.append([mk(md), mk(np.abs(md)), mk(rad), mk(np.ones(len(u)))])
            while len(out) > 1 and out[-1][0].nnz > .5 * out[-2][0].nnz: z = out.pop(); out[-1] = [a + c for a, c in zip(out[-1], z)]
            s.cols.append(time.time() - t0_)
        if stream:return allQ.finish(),minusW.finish()
        if nt and not hasattr(s, 'only'):                            # vortex energy in r > Ro is pi A^2/Ro^2 on the half-plane
            aR = AB / s.Ro; tot = outer * bl.PI * aR * aR; u0 = np.array([n-1]); U = float(tot.hi())
            out.append([sp.coo_matrix((np.array([-U]), (u0, u0)), (n, n)).tocsc(), sp.coo_matrix((np.array([U]), (u0, u0)), (n, n)).tocsc(), sp.coo_matrix((np.array([1e-300]), (u0, u0)), (n, n)).tocsc(), sp.coo_matrix((np.ones(1), (u0, u0)), (n, n)).tocsc()])
        while len(out) > 1: z = out.pop(); out[-1] = [a + c for a, c in zip(out[-1], z)]
        Md, Ma, Rd, Ct = out[0]; Ct.sum_duplicates(); nmax = Ct.data.max()
        # Only a global tail has thousands of summands. Count each entry
        # separately, so the edge block retains its own rounding bound.
        assert nmax < 1e6 and n < 1e6
        Rd = (Rd + Ma.multiply(Ct) * (2.**-53 * (1 + 1e-6))) * (1 + 1e-10)
        s.nmax = nmax; return Md, Rd
    def excess(s, b):
        """checks 1 and 2: neg(M_d - diag dl) <= bound, and -M_d,WW - diag dl_W >= 0 (so M_WW < 0); returns bound - dim W (b is proved when <= 0 and check 2 holds)"""
        if s.o['stream']:
            full,ww=s.build(b)
            print('fronts',full,'negative W block',ww,flush=True)
            s.chk2 = ww['neg']==0
            s.info = 'gamma min %.5g, dim W %d'%(s.gmin,s.nw+s.nt)
            return full['neg']-s.nw-s.nt
        import ldlx; t = time.time(); Md, R = s.build(b); t1 = time.time(); R = sp.csc_matrix(R); dl = (np.asarray(R.sum(0)).ravel() + np.asarray(R.sum(1)).ravel() - R.diagonal()) * (1 + 1e-9); assert (dl > 0).all() and np.isfinite(Md.data).all() and np.isfinite(dl).all()
        from meshorder import meshorder
        print('assembled', Md.shape, Md.nnz, 'gamma min',s.gmin,'largest radius sum',dl.max(),'elapsed',round(t1-t),'s',flush=True)
        del R
        perm = lambda W: meshorder(s, W) if s.o['meshorder'] else None
        nb, i1 = ldlx.negbound(Md, dl, perm=perm(False), verbose=True)
        nW, i2 = ldlx.negbound(-Md[s.ne:, s.ne:], dl[s.ne:], perm=perm(True), verbose=True)
        s.chk2 = nW == 0
        s.info = 'check 2 (W block) neg %s, gamma min %.4f, dl max %.1e, nmax %d, nnz(L) %.1fM, build %.0f s, LDL %.0f s, max dl/|diag| %.1e' % (nW, s.gmin, dl.max(), s.nmax, i1['nnz'] / 1e6, t1 - t, time.time() - t1, (dl / np.abs(Md.diagonal())).max())
        return None if nb is None else nb - s.nw - s.nt
DEF = dict(cert.DEF, stream=0, sym=0, extended=0, anchor=0, circ=0, meshorder=1, al=1., tube=0., tv=.0625, tw=.0625, et=1e-2, flip=0., lamx=0., chunk=16., thw=1e-10, thg=1e-12)
def opts(a): o = dict(DEF); o.update((k, v if isinstance(DEF[k], str) else type(DEF[k])(float(v))) for k, v in (z.split('=') for z in a)); return o
if __name__ == '__main__':
    o = opts(sys.argv[5:]); t = time.time(); s = Rig(sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), o)
    print('%s R %g Ro %g cells %d (%d inside) x %d, edge unknowns %d, dim W %d, flow %s, setup %.0f s' % (sys.argv[1], s.R, s.Ro, s.nx, s.ncut, s.ny, s.ne, s.nw, s.F.hash[:16], time.time() - t), dict(o, lam=s.lam, nq=s.rb.nq), flush=True)
    for b in map(float, sys.argv[4].split(',')): e = s.excess(b); print('  b %.3f: excess %s, check 2 %s   %s, lambda %s, peak %.1f GB' % (b, e, s.chk2, s.info, o['lamx'] or s.lam, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20), flush=True)
