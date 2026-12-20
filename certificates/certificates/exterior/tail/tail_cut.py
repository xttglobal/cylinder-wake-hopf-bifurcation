# Cut tail (q_e of Section 12): N_k[1_{|y|>=R_e} G w~](x) <= q G w~_k(x) for |x| >= r_T, every lambda in I.
# Derived from tail_abs.py (Lemma 1); the changes: sources |y| >= R_e only, so G/G_inf = 1 on every source, the near mass is 0, the main mass
# runs from R_e, the pointwise source bound is taken on |y| >= R_e; the far constants c_k come from runs/tail_constants_1e15.txt (rho0 = 1.25e14, U = 1e15).
# python3 tail_cut.py [rT] [--control | --crude]   (rT >= 1.0667e15)   control: main mass from RN with no damping (must exceed the goal .15); crude: the old sum-of-|coefficients| potential majorant
# ---- original header of tail_abs.py:
# Absolute-value tail of hypothesis (F), |x| >= r_T (Lemma "tail" of Section 12): N_k[G w~](x) <= q_T G w~_k(x) for every lambda in I.
# Sources |y| >= r/8: Section 12 constants c_k (lambda = 25) by scaling.  Sources R1 < |y| < r/8: kernel majorants and the case bound
# of Section 12, with the mass of G/G_inf times the weights c_k (main) and of the edge weights h_k (near, |y| < RN).
# mpmath.iv throughout.   python3 tail_abs.py [rT] [--control]     control: sources without the damping factor G/G_inf (must exceed .77)
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); FC = HERE
sys.path.insert(0, FC)
import mpmath as mp
from mpmath import iv
import t4_constants as T
hi, M = T.hi, iv.mpf
CTL = '--control' in sys.argv
CRUDE = '--crude' in sys.argv                                         # the sum of |coefficients| (tail_abs.py's majorant)
a = [x for x in sys.argv[1:] if not x.startswith('--')]
rT = float(a[0]) if a else 1.07e15
LAM = M(['23.44', '23.49']); T.LAM = LAM; T.KAP = LAM / 2          # case_one's h0 uses 25 > lambda: a wider range of h, hence valid
assert hi(LAM) < 25
MU = LAM / 25
R1, R2, RE, RN = M(1600), M(6400), M(5000000), M(1600) + M(121000)
F0, CK = M('33.1'), [M(x) for x in ('1', '1.2', '1.1', '1', '1.1')]
AL, AB = T.ALPHA, T.AB
E25 = [M(x) for x in ('0.063896', '0.0063742', '0.061782', '0.35036', '0.061773')]          # tail_phi_800.txt, |y| >= 800, lambda = 25
KW = [M(x) for x in ('0.002836', '0.000545', '0.004296', '0.027554', '0.004296')]
DEG = [0, 0, 1, 1, 1]
eL = [E25[k] * MU ** (M(DEG[k]) - M(AB[k][0])) for k in range(5)]   # |E^lam rows| <= eL_k W_k for |y| >= 1600 (|mu y| >= 800)

def what(r0):
    """w^_k / W_k on |y| >= r0 (every term non-increasing in |y|)."""
    r, out = M(r0), []
    for k, (A, B) in enumerate(AB):
        W = (1 + r) ** M(-A) * (1 + 2 * LAM * r) ** M(-B)           # smallest W_k on the circle
        dip = (7 / r ** 2 if k < 2 else 14 / r ** 3) / W
        out.append(F0 * eL[k] + M('1.1') * F0 ** 2 * KW[k] / iv.sqrt(r) + dip + M('0.02') * AL[k])
    return [M(hi(x)) for x in out]

SQ = iv.sqrt(2 * LAM)                                                # (S/<y>)^1/2 <= (2 lam)^1/2
def phi_parts(w):
    """coefficients p_jk: lam Phi_j[(h a W)] <= sum_k p_jk h_k W_c"""
    return [[LAM * w[2] * AL[0], LAM * w[3] * AL[1], LAM * w[0] * AL[2], LAM * w[1] * AL[3], M(0)],
            [LAM * w[2] * AL[0], LAM * w[4] * AL[1] * SQ, LAM * w[0] * AL[2], M(0), LAM * w[1] * AL[4] * SQ]]
P16, PT = phi_parts(what(RN if CTL else 5000000)), phi_parts(what(rT / 8))   # P16: sources |y| >= R_e (cut)
PHI = [M(hi(sum(p[k] * CK[k] for k in range(5)))) for p in P16]
PHIT = [M(hi(sum(p[k] * CK[k] for k in range(5)))) for p in PT]

# main mass, sources |y| > RN, h_k = c_k: int (G/G_inf) lam Phi_j by shells; G/G_inf <= min(rho, RE)/RE (rho > R2);
# angular: int 1/S <= 2 pi/(2 lam rho)^1/2, int S^-1/2 <= 2 pi asinh((2 lam rho)^1/2)/(2 lam rho)^1/2 (1 - cos t >= 2 t^2/pi^2);
# the products W_2 W_5 = <y>^-5/2 S^-1/2 <= (2 lam)^1/2 W_c (entries 1 and 4 of p_2) are integrated as they stand
def parts_int(p, j, u, v, h):
    """int over the shell u < rho < v of sum_k p_k h_k (product): int rho^-3/2, the remaining decreasing factor at u"""
    I = 2 * (1 / iv.sqrt(u) - (1 / iv.sqrt(v) if v is not None else 0)) * 2 * iv.pi / SQ
    L = iv.sqrt(2 * LAM * u); low = iv.log(L + iv.sqrt(1 + L ** 2)) / iv.sqrt(u) / SQ
    return sum(p[k] * h[k] * (low if j == 1 and k in (1, 4) else 1) for k in range(5)) * I
def main_mass(j):
    tot, u = M(0), (RN if CTL else RE)                              # cut: shells from R_e, where G/G_inf = 1
    while hi(u) < 1e13:
        v = M(hi(u * M('1.15'))); p = phi_parts(what(mp.mpf(u.a)))[j]
        gg = M(1)
        tot += gg * parts_int(p, j, u, v, CK); u = v
    return M(hi(tot + parts_int(phi_parts(what(mp.mpf(u.a)))[j], j, u, None, CK)))
MM = [main_mass(j) for j in (0, 1)]

# near mass: int_{0 < d < RN - R1} (G/G_inf) sum_k p_jk h_k W_c with h_k <= the bounds of Section 12 (m = min(1, L/900));
# angular: int 1/S <= 2pi/(2 lam rho)^1/2, int m/S <= (4 pi/30)/(2 lam rho)^1/2
def hpv(d):                                                          # value of the broken line at a point d (decreasing)
    if d <= .05: return 80 * (M(d) / M('.05')) ** M('-.6')
    if d <= 1: return M('4.5') * M(d) ** (iv.log(M('4.5') / 80) / iv.log(M(20)))
    if d < 80: return M('4.5') * M(d) ** (iv.log(1 / M('4.5')) / iv.log(M(80)))
    return M(1)
def near_mass(p, j):
    tot, ds = M(0), [1e-3 * 1.02 ** i for i in range(0, 950)]
    assert ds[-1] > 121000
    A1, Am = 2 * iv.pi / SQ, 4 * iv.pi / 30 / SQ
    for i in range(-1, len(ds) - 1):
        d0, d1 = (0.0 if i < 0 else ds[i]), ds[i + 1]
        if d0 > 121000: break
        # int of d^-.6 over the cell; every weight times d^.6 is bounded by its value at d0 times d1^.6 resp. exactly on the first cell
        if i < 0: Hp = 80 * M('.05') ** M('.6') * M(d1) ** M('.4') / M('.4'); w = M(d1); sing = M(d1) ** M('.4') / M('.4')
        else: w = M(d1) - M(d0); Hp = hpv(d0) * w; sing = (M(d0) ** M('-.6') if d0 < 1 else M(1)) * w
        dd = M(max(d0, 1.0)); ex = iv.exp(-M(d0) / 20000)
        h1 = M('1.2') * (6 if d0 <= 0 else max(M(1), min(M(6), 4 * M(d0) ** M('-.3')), key=hi))
        one = [w, h1 * w, M('1.1') * Hp, Hp, M('1.1') * Hp]          # part without m
        wm = [5 * ex * w, M(0), M('1.1') * Hp * 40 / iv.sqrt(dd), Hp * 40 / iv.sqrt(dd) + 2500 * dd ** M('-.3') * ex * sing, M('1.1') * Hp * 40 / iv.sqrt(dd)]
        r0, r1 = R1 + M(d0), R1 + M(d1)
        geo = (R2 if r1.b < R2.a else max(R2, r1, key=hi)) / RE * r0 ** M('-1.5')          # G/G_inf (largest) * rho <rho>^-2 rho^-1/2
        if CTL: geo = r0 ** M('-1.5')
        L = iv.sqrt(2 * LAM * r0); low = iv.log(L + iv.sqrt(1 + L ** 2)) / iv.sqrt(r0) / SQ     # as in parts_int, part without m
        tot += geo * sum(p[k] * (one[k] * A1 * (low if j == 1 and k in (1, 4) else 1) + wm[k] * Am) for k in range(5))
    return M(hi(tot))
MN = [near_mass(p, j) for j, p in enumerate(P16)] if CTL else [M(0), M(0)]   # cut: no sources with |y| < R_e

def case_main(j, B, src):                                                 # Section 12, case bound, J2 with G/G_inf <= 1
    return M(min(hi(T.case_one(j, B, 2.0, 1.0, 'disc', rT / 8, rT, MM[src] / PHI[src], th, mu)) for th, mu in T.GRID))
def case_near(j, B):                                                 # sources |y| < RN, theta = mu = 1/2: the case |y2| > h/2, h > h0 is empty
    L = mp.mpf(hi(RN)); assert mp.mpf('.5') * mp.sqrt(mp.mpf(rT) / 25) > 2 * L
    return T.case_one(j, B, 2.0, 1.0, 'disc', L, rT, M(1), mp.mpf('.5'), mp.mpf('.5'))

# Potential terms, sharpened: in place of the sum p of |coefficients| of the potential polynomial P_m(c, s) of power m,
# Q_m := sup over directions theta_x of x of sup |P_m(cos t, sin t)| over t in theta_x + [-DEL, DEL] (the direction of z = x - y, |y| <= r/8,
# differs from that of x by at most asin(1/8) < DEL), times ((1/r_T + lam(1 - cos theta_x))/(1/r_T + 2 lam))^B: the true S(x)^B = (1 + lam r (1 - cos theta_x))^B
# in place of its maximum (1 + 2 lam r)^B, and (1 + lam r (1 - c))^B r^(A - m) <= (1/r_T + lam(1 - c))^B r^(A + B - m), non-increasing in r (m >= A + B).
# |P_m| is even in c for every kernel here (asserted), so the orientation of the wake in the kernel's (c, s) does not matter.
import numpy as np, sympy as sp
DEL, NX, NF = M('0.1254'), 3600, 36000
assert mp.mpf(iv.sin(DEL).a) > mp.mpf(1) / 8                                  # DEL > asin(1/8) (DEL < pi/2)
_q = {}
def potsup(key, m, B):
    if (key, m, B) in _q: return _q[(key, m, B)]
    G = T.G; ex = G.BASE[key[0]]
    for v in key[1]: ex = sp.diff(ex, G.x if v == 1 else G.y)
    pot = sp.expand(G.to_poly(ex).coeff(G.Wg, 0)).coeff(1 / G.t, m)
    assert sp.expand(pot ** 2 - pot.subs(G.c, -G.c) ** 2) == 0
    terms = sp.Poly(pot, G.c, G.s).terms()
    h = 2 * iv.pi / NF
    fine = np.array([float(hi(abs(sum(M(sp.Rational(cf).p) / sp.Rational(cf).q * iv.cos(tc) ** a * iv.sin(tc) ** b for (a, b), cf in terms))))
                     for tc in (-iv.pi + h * M([i, i + 1]) for i in range(NF))]) * (1 + 1e-12)
    ext = np.concatenate([fine, fine, fine])                           # periodic
    hx, best = 2 * iv.pi / NX, mp.mpf(0)
    for i in range(NX):
        tx = -iv.pi + hx * M([i, i + 1])
        lo = int(mp.floor((mp.mpf(tx.a) - mp.mpf(DEL.b) + mp.pi) / mp.mpf(h.a))) - 1
        hi_ = int(mp.ceil((mp.mpf(tx.b) + mp.mpf(DEL.b) + mp.pi) / mp.mpf(h.a))) + 1
        pm = mp.mpf(ext[lo + NF: hi_ + NF + 1].max())
        wB = ((1 / M(rT) + LAM * (1 - iv.cos(tx))) / (1 / M(rT) + 2 * LAM)) ** M(B)
        best = max(best, pm * hi(wB))
    _q[(key, m, B)] = M(best); return _q[(key, m, B)]

def mid(kd, A, B, j, key=None):
    k, wl, pl = kd; r = M(rT); rp = r * 7 / 8; gam = (1 + r) / rp; A_, B_ = M(A), M(B)
    pref = T.KAP ** k / (4 * iv.pi); main = near = M(0)
    mm, mn = MM[j], MN[j]
    for p, m in pl:
        assert m >= A + B - 1e-12
        if key is not None and not CRUDE: p = potsup(key, m, B)
        f = pref * p * T.KAP ** (-m) * gam ** A_ * rp ** (A_ - m) * ((1 / r + 2 * LAM) * r) ** B_
        main += f * mm; near += f * mn
    for cf, n, jj in wl:
        n_, j_ = float(n), float(jj); assert n_ >= A - 1e-12
        f = pref * cf * T.K0 * T.KAP ** M(-n_) * gam ** A_ * rp ** (A_ - M(n_))
        if B > 0: main += f * PHI[j] * cm(j_, B, j); near += f * mn * cn(j_, B)
        else: main += f * T.C(j_, 0) * mm; near += f * T.C(j_, 0) * mn
    return main, near
_m, _n = {}, {}
def cm(j, B, src):
    if (j, B, src) not in _m: _m[(j, B, src)] = case_main(j, B, src)
    return _m[(j, B, src)]
def cn(j, B):
    if (j, B) not in _n: _n[(j, B)] = case_near(j, B)
    return _n[(j, B)]

def far():
    """Section 12 c_k at rho0 = 6.25e11, U = {|X| >= 5e12} (lambda = 25) for |X| = mu|x| >= mu rT, sources |Y| >= mu rT/8."""
    import re
    assert mp.mpf(MU.a) * mp.mpf(rT) >= 1e15 and mp.mpf(MU.a) * mp.mpf(rT) / 8 >= 1.25e14
    blk, c = False, {}
    for line in open(os.path.join(HERE, 'runs/tail_constants_1e15.txt')):
        if line.startswith('==='): blk = line.split()[2:4] == ['1.25e14', '--U=1e15']
        elif blk:
            m = re.search(r' (c1|c2|c3a|c3b|c5|c_omega) .*sup <= ([0-9.e+-]+)', line)
            if m: c[m.group(1)] = M(m.group(2)) * M('1.00001')
            m = re.search(r' c4 .*= ([0-9.e+-]+)', line)
            if m: c['c4'] = M(m.group(1)) * M('1.00001')
    ck = [c['c1'], c['c2'], max(c['c3a'], c['c3b'], key=hi) * iv.sqrt(M(2)), c['c4'], c['c5']]
    ph = max(PHIT, key=hi)
    return [hi(ph * ck[k] * MU ** (M(DEG[k]) - M(AB[k][0])) * M('1.0000000001') / AL[k]) for k in range(5)]

if __name__ == '__main__':
    print('CONTROL (sources from RN, no damping)' if CTL else 'CERTIFIED (cut: sources |y| >= R_e)', f'lambda in [23.44, 23.49], |x| >= r_T = {rT:.3g}')
    print('  lam Phi_j/W_c, |y|>1600:', [mp.nstr(hi(x), 6) for x in PHI], ' |y|>r_T/8:', [mp.nstr(hi(x), 6) for x in PHIT])
    print('  main masses (with Phi)', [mp.nstr(hi(x), 5) for x in MM], ' near masses (with Phi)', [mp.nstr(hi(x), 5) for x in MN])
    If, worst = far(), 0
    for k, subs in enumerate(T.ROWS):
        A, B = AB[k]; v = [[mid(T.kern(*sub[j]), A, B, j, sub[j]) for j in (0, 1)] for sub in subs]
        s = [[x[0][i] + x[1][i] for i in (0, 1)] for x in v]
        q = [hi((s[0][i] if len(s) == 1 else iv.sqrt(s[0][i] ** 2 + s[1][i] ** 2)) / AL[k]) for i in (0, 1)]
        t = If[k] + q[0] + q[1]; worst = max(worst, t)
        print(f'  row {k+1}: far {mp.nstr(If[k],4)}  main {mp.nstr(q[0],4)}  near {mp.nstr(q[1],4)}  total <= {mp.nstr(t,5)}')
    print('  q_e(tail) <=', mp.nstr(worst, 5), *(f'{g}: ' + ('OK' if worst <= mp.mpf(g) else 'ABOVE') for g in ('.1', '.15')))
