# Section 12: certified bounds for pieces (II) (disc R <= |y| < rho0, divergence form) and (III) (circle
# |y| = rho0) of the far-target tail, in omega_k units, valid for all |x| >= r_T (every term non-increasing in r).
# Inputs: second-order kernel majorants (tail_majorant_gen.py), class constants e of E_.1 (tail_phi_800.txt, certified),
# alpha, F0. Arithmetic: mpmath.iv (outward rounded); masses by interval upper sums on log-spaced radial cells.
# Usage: python3 t4_constants.py rho0 rT [--control]
#   --control: divides J2 by 100 and drops the S(y)-half Y everywhere (a deliberately wrong bound that
#              must come out below the true one; printed for comparison, not a certificate).
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, os
import mpmath as mp
from mpmath import iv
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sympy as sp
import tail_majorant_gen as TG
G = TG.G
iv.dps = 30
LAM, KAP, R, F0 = iv.mpf(25), iv.mpf('12.5'), iv.mpf(800), iv.mpf(35)
ALPHA = [iv.mpf(a) for a in ('1', '0.5085', '5.2205', '6.4201', '5.8808')]
E = [iv.mpf(a) for a in ('0.063895419', '0.0063741555')]   # certified upper bounds (tail_phi_800.txt)
AB = [(0.5, 0.5), (1.0, 0.0), (1.5, 0.5), (1.0, 1.0), (1.5, 0.5)]
ROWS = [[('E11', ()), ('E12', ())]], [[('E12', ()), ('E22', ())]], \
       [[('E11', (1,)), ('E12', (1,))], [('E12', (1,)), ('E22', (1,))]], [[('E11', (2,)), ('E12', (2,))]], \
       [[('E12', (2,)), ('E22', (2,))]]
SRC = {(1, 1): (1.0, 1.0), (1, 2): (1.5, 0.5), (2, 1): (1.5, 0.5), (2, 2): (2.0, 0.0)}  # W^(jl) = <y>^-a S^-b
K0 = iv.sqrt(iv.pi / 2)

def hi(x): return mp.mpf(x._mpi_[1]) if isinstance(x, type(iv.mpf(1))) else mp.mpf(x)

_kc = {}
def kern(base, ders):
    key = (base, ders)
    if key in _kc: return _kc[key]
    ex = G.BASE[base]
    for v in ders: ex = sp.diff(ex, G.x if v == 1 else G.y)
    P = G.to_poly(ex)
    wake, _ = TG.majorant2(P)
    pot = sp.expand(P.coeff(G.Wg, 0))
    assert sp.expand(P - G.Wg * P.coeff(G.Wg, 1) - pot) == 0
    pm = {}
    for mon, cf in sp.Poly(pot, G.c, G.s, 1 / G.t).terms():
        q = sp.Rational(cf); pm[mon[2]] = pm.get(mon[2], 0) + abs(q)
    wl = [(iv.mpf(str(sp.N(cf, 40))) * iv.mpf([1 - 1e-30, 1 + 1e-30]), sp.Rational(n), sp.Rational(j)) for (n, j), cf in wake.items()]
    pl = [(iv.mpf(q.p) / q.q, int(m)) for m, q in pm.items() if q != 0]
    _kc[key] = (len(ders), wl, pl)
    return _kc[key]

def psi(j, tau):
    return ((tau / 2) ** iv.mpf(j) if j > 0 else iv.mpf(1)) * iv.exp(-tau / 2)

_cc = {}
def C(j, b):
    """sup_{tau>=0} (1+tau)^b psi_j(tau), upper bound by interval cells on [0, 400]; decreasing beyond 2(j+b) < 400."""
    key = (j, b)
    if key in _cc: return _cc[key]
    best = mp.mpf(0); N = 4000; T = 400
    for i in range(N):
        t = iv.mpf([mp.mpf(T) * i / N, mp.mpf(T) * (i + 1) / N])
        v = (1 + t) ** iv.mpf(b) * psi(j, t)
        best = max(best, hi(v))
    _cc[key] = iv.mpf(best)
    return _cc[key]

def theta(e, rho):
    """upper bound of int_0^{2pi} S(rho, th)^e dth, S = 1 + lam rho (1 + cos th)."""
    K = 2 * LAM * rho
    if e == -1: return 2 * iv.pi / iv.sqrt(1 + K)
    if e == -0.5: return 2 * iv.pi / iv.sqrt(K) * iv.log(iv.sqrt(K) + iv.sqrt(1 + K))
    if e == 0: return 2 * iv.pi
    if e == 0.5: return 2 * iv.pi * iv.sqrt(1 + K)
    if e == 1: return 2 * iv.pi * (1 + LAM * rho)
    raise ValueError(e)

_dm = {}
def disc_mass(a, e, rho0, N=3000):
    """upper bound of int_{R<=|y|<rho0} <y>^-a S^e dy (interval upper sum on log cells)."""
    if (a, e, rho0) in _dm: return _dm[(a, e, rho0)]
    lr0, lr1 = mp.log(mp.mpf(800)), mp.log(mp.mpf(rho0))
    tot = iv.mpf(0)
    for i in range(N):
        r0 = mp.exp(lr0 + (lr1 - lr0) * i / N); r1 = mp.exp(lr0 + (lr1 - lr0) * (i + 1) / N)
        rr = iv.mpf([r0, r1])
        tot += rr * (1 + rr) ** iv.mpf(-a) * theta(e, rr) * (iv.mpf(r1) - iv.mpf(r0))
    _dm[(a, e, rho0)] = tot
    return tot

def circ_mass(a, e, rho0):
    rr = iv.mpf(rho0)
    return rr * (1 + rr) ** iv.mpf(-a) * theta(e, rr)

def t_jl(j, l):
    a1, a2 = ALPHA[0], ALPHA[1]
    if (j, l) == (1, 1): return 2 * F0 * E[0] * a1
    if (j, l) == (2, 2): return 2 * F0 * E[1] * a2
    return F0 * (E[0] * a2 + E[1] * a1)

# split parameters of the case analysis: any 0 < TH < 1, MU > 0 gives a valid bound; the minimum over a grid is taken
GRID = [(mp.mpf(t), mp.mpf(m)) for t in ('0.5', '0.25', '0.1', '0.05') for m in ('1', '0.5', '0.3')]

def case_gen(j, B, a_src, b_src, kind, L, rT, M0, control=False):
    return iv.mpf(min(hi(case_one(j, B, a_src, b_src, kind, L, rT, M0, TH, MU, control)) for TH, MU in GRID))

def case_one(j, B, a_src, b_src, kind, L, rT, M0, TH, MU, control=False, nh=200):
    """Lemma T4 (b), general form: upper bound of J = int psi_j(tau_z) S(x)^B <y>^-a S(y)^-b over the sources
    (kind 'disc': |y| < L; 'circle': |y| = L), sup over targets |x| = r = rT; needs L <= r/8."""
    r = iv.mpf(rT); Li = iv.mpf(L); rpp = r + Li; B_ = iv.mpf(B); bs = iv.mpf(b_src)
    th, mu = iv.mpf(TH), iv.mpf(MU)
    assert 8 * L <= rT
    tau = 3 * LAM * r / 4
    assert hi(tau) > 2 * j + 2
    c1 = psi(j, tau) * (1 + 2 * LAM * r) ** B_ * M0                      # x1 >= 0
    c2 = (1 + mu ** 2) ** B_ * C(j, 0) * M0                               # x1 < 0, h <= h0 = mu (r/lam)^1/2
    h0 = mp.mpf(MU) * mp.sqrt(mp.mpf(rT) / 25)
    hmax = mp.mpf(L) / mp.mpf(TH)
    J2 = iv.mpf(0)
    if h0 < hmax:
        l0, l1 = mp.log(h0), mp.log(hmax)
        d = a_src - b_src
        for i in range(nh):
            h = iv.mpf([mp.exp(l0 + (l1 - l0) * i / nh), mp.exp(l0 + (l1 - l0) * (i + 1) / nh)])
            pre = (1 + mu ** -2) ** B_ * 2 ** bs * th ** (-2 * bs) * LAM ** (B_ - bs) * h ** (2 * (B_ - bs)) * r ** (-B_)
            if kind == 'disc':
                if abs(d) < 1e-12: Y = 2 * Li
                elif abs(d - 1) < 1e-12: Y = 4 * iv.log(1 + Li / (th * h))
                elif abs(d - 2) < 1e-12: Y = 8 / (th * h)
                else: raise ValueError(d)
                v = pre * C(j, 1) * iv.pi * iv.sqrt(2 * rpp / LAM) * Y
            else:
                v = pre * Li ** (bs - a_src) * C(j, 0) * 2 * iv.pi * Li
            J2 = iv.mpf(max(hi(J2), hi(v)))
    if control: J2 = J2 / 100
    kap = (1 + 2 * Li / r) / (1 - th) ** 2
    c3 = kap ** B_ * C(j, B) * M0 + J2                                    # h > h0 (kap >= 1)
    return iv.mpf(max(hi(c1), hi(c2), hi(c3)))

def case_bound(j, A, B, a_src, b_src, piece_kind, rho0, rT, M0, control=False):
    return case_gen(j, B, a_src, b_src, 'disc' if piece_kind == 'II' else 'circle', rho0, rT, M0, control)

def piece(kd, A, B, piece_kind, jl, rho0, rT, control=False):
    """bound of <x>^A S(x)^B * (contribution of one kernel against lam tau_jl), at r = rT."""
    k, wl, pl = kd
    r = iv.mpf(rT); rho = iv.mpf(rho0); rp = r - rho; rpp = r + rho
    gam = (1 + r) / rp
    A_, B_ = iv.mpf(A), iv.mpf(B)
    a_src, b_src = SRC[jl]
    mass = disc_mass if piece_kind == 'II' else (lambda a, e, r0: circ_mass(a, e, r0))
    M0 = mass(a_src, -b_src, rho0)
    MB = mass(a_src, B - b_src, rho0)
    pref = KAP ** k / (4 * iv.pi)
    lt = LAM * t_jl(*jl)
    tot = iv.mpf(0)
    for p, m in pl:
        assert m >= A + B - 1e-12
        tot += pref * p * KAP ** (-m) * gam ** A_ * rp ** (A_ - m) * ((1 / r + 2 * LAM) * r) ** B_ * M0
    caseJ = {}
    for cf, n, j in wl:
        n_, j_ = float(n), float(j)
        assert n_ >= A - 1e-12
        base = pref * cf * K0 * KAP ** iv.mpf(-n_)
        fac = base * gam ** A_ * rp ** (A_ - iv.mpf(n_))
        split = C(j_, B) * M0 + (C(j_, 0) * MB if (B > 0 and not control) else 0)
        if B > 0:
            if j_ not in caseJ: caseJ[j_] = case_bound(j_, A, B, a_src, b_src, piece_kind, rho0, rT, M0, control)
            best = min(hi(split), hi(caseJ[j_]))
        else:
            best = hi(split)
        tot += fac * iv.mpf(best)
    return lt * tot

def run(rho0, rT, control=False):
    out = []
    for kk, subs in enumerate(ROWS):
        A, B = AB[kk]
        vals = {'II': [], 'III': []}
        for sub in subs:
            for pk in ('II', 'III'):
                s = iv.mpf(0)
                for j in (1, 2):
                    base, ders = sub[j - 1]
                    for l in (1, 2):
                        kd = kern(base, ders + (l,)) if pk == 'II' else kern(base, ders)
                        s += piece(kd, A, B, pk, (j, l), rho0, rT, control)
                vals[pk].append(s)
        res = []
        for pk in ('II', 'III'):
            v = vals[pk]
            tot = v[0] if len(v) == 1 else iv.sqrt(v[0] ** 2 + v[1] ** 2)
            res.append(hi(tot / ALPHA[kk]))
        out.append(res)
    return out

# ---- (I-mid): sources rho1 <= |y| < r/8 in direct form (Section 12) ----
PHI_IV = iv.mpf('605.3413')

def case_bound_mid(j, A, B, rho1, rT, M0):
    return case_gen(j, B, 2.0, 1.0, 'disc', rT / 8, rT, M0)

def piece_mid(kd, A, B, rho1, rT):
    k, wl, pl = kd
    r = iv.mpf(rT); rp = r * 7 / 8
    gam = (1 + r) / rp
    A_, B_ = iv.mpf(A), iv.mpf(B)
    rho = iv.mpf(rho1)
    M0 = 4 * iv.pi / iv.sqrt(2 * LAM) / iv.sqrt(rho)          # int_{|y|>=rho1} W_c (angular exact, (1+rho)^-2 rho <= rho^-1, (1+2 lam rho)^-1/2 <= (2 lam rho)^-1/2)
    MB = 2 * iv.pi * iv.log((1 + r / 8) / (1 + rho))           # int_{rho1<=|y|<r/8} W_c S = int <y>^-2
    pref = KAP ** k / (4 * iv.pi)
    tot = iv.mpf(0)
    for p, m in pl:
        assert m >= A + B - 1e-12
        tot += pref * p * KAP ** (-m) * gam ** A_ * rp ** (A_ - m) * ((1 / r + 2 * LAM) * r) ** B_ * M0
    cj = {}
    for cf, n, j in wl:
        n_, j_ = float(n), float(j)
        assert n_ >= A - 1e-12
        fac = pref * cf * K0 * KAP ** iv.mpf(-n_) * gam ** A_ * rp ** (A_ - iv.mpf(n_))
        split = C(j_, B) * M0 + (C(j_, 0) * MB if B > 0 else 0)
        if B > 0:
            # case bound only: it is non-increasing in r (Lemma T5); the split's M_B grows like log r
            if j_ not in cj: cj[j_] = case_bound_mid(j_, A, B, rho1, rT, M0)
            best = hi(cj[j_])
        else:
            best = hi(split)
        tot += fac * iv.mpf(best)
    return PHI_IV * tot

def run_mid(rho1, rT):
    out = []
    for kk, subs in enumerate(ROWS):
        A, B = AB[kk]
        v = []
        for sub in subs:
            s = iv.mpf(0)
            for j in (1, 2):
                base, ders = sub[j - 1]
                s += piece_mid(kern(base, ders), A, B, rho1, rT)
            v.append(s)
        tot = v[0] if len(v) == 1 else iv.sqrt(v[0] ** 2 + v[1] ** 2)
        out.append(hi(tot / ALPHA[kk]))
    return out

def far_I(rho0, path=os.path.join(HERE, 'runs/tail_constants_R.txt')):  # also used with runs/tail_constants_R8.txt (rho = r_T/8)
    """(I)_k/omega_k <= Phi kappa_k c_k(rho0)/alpha_k, c_k from tail_constants.py rho0 --U=2rho0 (tail_constants.py; valid for
    all targets |x| >= 2 rho0); Phi from tail_phi_800.txt (certified)."""
    import re
    PHI = mp.mpf('605.3413')
    blk = None; c = {}
    for line in open(path):
        if line.startswith('==='):
            blk = float(line.split()[2]) if line.split()[1] == 'tail_constants.py' else None
        elif blk is not None and abs(blk - rho0) < 1e-6 * rho0:
            m = re.search(r' (c1|c2|c3a|c3b|c5|c_omega) .*sup <= ([0-9.e+-]+)', line)
            if m: c[m.group(1)] = mp.mpf(m.group(2))
            m = re.search(r' c4 .*= ([0-9.e+-]+)', line)
            if m: c['c4'] = mp.mpf(m.group(1))
    if len(c) < 7: return None
    ck = [c['c1'], c['c2'], max(c['c3a'], c['c3b']) * mp.sqrt(2), c['c4'], c['c5']]
    return [PHI * ck[k] / mp.mpf(str(hi(ALPHA[k]))) * (1 + mp.mpf('1e-9')) for k in range(5)]

# Lemma T3's certified ramp bound for |x| >= 1e13, prefactors included (runs/tail_ramp_1e13.txt)
RAMP_1E13 = [0.10253, 0.02073, 0.01902, 0.09097, 0.01689]

INDIR = os.path.join(HERE, 'runs')
for _a in sys.argv:
    if _a.startswith('--in='): INDIR = os.path.join(HERE, _a[5:])

def ramp_IV(rT):
    """Lemma T3's certified bound for |x| >= rT from <INDIR>/tail_ramp_<rT>.txt (prefactors included)."""
    import re
    f = os.path.join(INDIR, 'tail_ramp_%s.txt' % ('%.0e' % rT).replace('e+', 'e'))
    for line in open(f):
        if line.startswith('CERTIFIED'):
            return [mp.mpf(x) for x in re.findall(r'np.float64\(([0-9.e+-]+)\)', line)]
    raise RuntimeError(f)

def main_mid(rho1, rT):
    """Lemmas T1, T3, T4, T5: N_k/omega_k on Z for |x| >= rT, with disc radius rho0 = rho1."""
    If = far_I(rT / 8, os.path.join(INDIR, 'tail_constants_R8.txt'))
    assert If is not None, 'run tail_constants.py rT/8 --U=rT into runs/tail_constants_R8.txt'
    Im = run_mid(rho1, rT)
    II = run(rho1, rT)
    IV = ramp_IV(rT)
    print(f'CERTIFIED (Lemmas T1, T3, T4, T5): rho0 = rho1 = {rho1:.3g}, |x| >= r_T = {rT:.3g}; theta/mu grid {[(float(a), float(b)) for a, b in GRID]}')
    tots = []
    for k in range(5):
        t = If[k] + Im[k] + II[k][0] + II[k][1] + IV[k]; tots.append(t)
        print(f'  row {k+1}: (I-far) {mp.nstr(If[k], 4)}  (I-mid) {mp.nstr(Im[k], 4)}  (II) {mp.nstr(II[k][0], 4)}  (III) {mp.nstr(II[k][1], 4)}  (IV) {mp.nstr(IV[k], 4)}   total <= {mp.nstr(t, 5)}')
    print(f'  max over rows: {mp.nstr(max(tots), 5)}')

if __name__ == '__main__' and '--mid' in sys.argv:
    a = [x for x in sys.argv[1:] if not x.startswith('--')]
    main_mid(float(a[0]), float(a[1]))
    sys.exit(0)

if __name__ == '__main__':
    rho0, rT = float(sys.argv[1]), float(sys.argv[2])
    ctl = '--control' in sys.argv
    assert rT >= 8 * rho0 and rho0 >= 800
    res = run(rho0, rT, ctl)
    tag = 'CONTROL (deliberately wrong: J2/100, Y dropped)' if ctl else 'CERTIFIED'
    print(f'{tag}: rho0 = {rho0:.3g}, |x| >= r_T = {rT:.3g}')
    I = far_I(rho0)
    tot = []
    for k, (a, b) in enumerate(res):
        line = f'  row {k+1}: (II)/omega <= {mp.nstr(a, 6)}   (III)/omega <= {mp.nstr(b, 6)}'
        if I is not None and rT >= 1e13:
            t = I[k] + RAMP_1E13[k] + a + b; tot.append(t)
            line += f'   (I) <= {mp.nstr(I[k], 5)}  (IV) <= {RAMP_1E13[k]}   total <= {mp.nstr(t, 5)}'
        print(line)
    if tot: print(f'  max over rows: {mp.nstr(max(tot), 5)}')
