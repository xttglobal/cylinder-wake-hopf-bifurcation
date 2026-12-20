# Off-mesh condition of Section 14 1 (N <= 0 for r >= R0, off the cells), from the envelope w^ of Section 3 (fifth line):
#   |entry k of w0| <= w^_k = F0 |same entry of E's first row| + 1.1 F0^2 k_k r^-1/2 W_k + D_k(r),  r >= R1 = 1600, lam in I.
# Certified (mpmath interval): for r >= R0, all theta, lam in I:  ||sym grad w0|| <= A,  |curl w0| <= B,  |U|^2 - 1 <= C  (U = e1 + w0).
# E (far.oseen, t = k r, k = lam/2, c = -cos th, g = sin th, s = sin(th/2), ex = e^{-2 t s^2}, K_nu = e^t K_nu(t) ex, Dd = K1 - 1/t, f = 1/4pi, h = k f):
#   E11 = f(-K0 + c Dd), E21 = f g Dd, d1E11 = h(K0 g^2 + (1-2c^2)Dd/t), d2E11 = h(K1 g - c g(K0 + 2Dd/t)), d1E21 = h(-K1 g - c g(K0 + 2Dd/t)), d2E21 = h(-K0 g^2 + (1-2g^2)Dd/t).
# Bounds: e^t K0(t) <= P = sqrt(pi/2t), e^t K1(t) <= P1 = P (1 + 3/(8t)) (DLMF 10.40.10 and 10.40(ii): for nu real, t > 0, n >= nu - 1/2 the remainder has the sign of the
#   first neglected term: -1/(8t) for K0 at n = 1, -15/(128 t^2) for K1 at n = 2);  |g| <= 2s;  ex (2s)^j <= M_j = (j/(e t))^{j/2} (max of (4u)^{j/2} e^{-2tu} at u = j/4t);  |Dd| <= P1 ex + 1/t.
#   |E11| <= f(P + P1 + 1/t), |E21| <= f(P1 M1 + 1/t), |d1E11|, |d2E21| <= h(P M2 + (P1 + 1/t)/t), |d2E11|, |d1E21| <= h((P1 + P) M1 + 2(P1 M1 + 1/t)/t).
#   W_k <= (1+r)^{-A_k} (the (1 + lam s) factors <= 1).  Every bound decreases in r (t >= lam_min r/2), so its value at R0 holds for all r >= R0.
# ||D|| = sqrt(d1w1^2 + ((d2w1 + d1w2)/2)^2) (div w0 = 0) <= w^_11 + (w^_12 + w^_21)/2;  |curl| <= w^_12 + w^_21;  |U|^2 - 1 = 2 w1 + |w|^2 <= 2 w^_1 + w^_1^2 + w^_2^2.
# Control (must fail): the same bounds without the wake terms (M_j -> 0, P -> 0) fall below the float sup of the envelope on a grid at R0.
# python3 tools/offmesh.py [R0 ...]
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys; sys.path.insert(0, 'tools'); import numpy as np, mpmath as mp
iv = mp.iv; iv.prec = 80; LO, HI = iv.mpf('23.44'), iv.mpf('23.49'); F0 = iv.mpf('33.1')
KW = [iv.mpf(x) for x in ('.002836', '.000545', '.004296', '.027554', '.004296')]; AK = [iv.mpf(x) for x in ('.5', '1', '1.5', '1', '1.5')]; DD = (7, 7, 14, 14, 14); DE = (2, 2, 3, 3, 3)

def bounds(R0, wake=True):
    r = iv.mpf(R0); t = LO * r / 2; P = iv.sqrt(iv.pi / (2 * t)); P1 = P * (1 + iv.mpf(3) / (8 * t)); f = 1 / (4 * iv.pi); h = HI / 2 * f
    M = lambda j: (iv.mpf(j) / (iv.e * t)) ** (iv.mpf(j) / 2)
    if not wake: P, P1, M = 0 * P, 0 * P1, (lambda j: iv.mpf(0))
    E = [f * (P + P1 + 1 / t) if wake else f / t, f * (P1 * M(1) + 1 / t), h * (P * M(2) + (P1 + 1 / t) / t), h * ((P1 + P) * M(1) + 2 * (P1 * M(1) + 1 / t) / t)]
    E = [E[0], E[1], E[2], E[3], E[3], E[2]]              # w1, w2, d1w1, d2w1, d1w2, d2w2
    ix = [0, 1, 2, 3, 2, 4]                                # envelope index k of each entry (interface: d1w1 and d1w2 share k = 2)
    wh = [F0 * E[i] + iv.mpf('1.1') * F0 ** 2 * KW[ix[i]] * r ** iv.mpf(-.5) * (1 + r) ** -AK[ix[i]] + DD[ix[i]] / r ** DE[ix[i]] for i in range(6)]
    A = wh[2] + (wh[3] + wh[4]) / 2; B = wh[3] + wh[4]; C = 2 * wh[0] + wh[0] ** 2 + wh[1] ** 2
    return A.b, B.b, C.b, wh

def floats(R0):
    import far
    th = np.r_[np.linspace(0, .02, 2000)[1:], np.linspace(.02, np.pi, 2000)]; out = 0
    for lam in (23.44, 23.465, 23.49):
        _, _, hh, _ = far.env(np.array([R0]), th, lam); out = max(out, (hh[2] + (hh[3] + hh[4]) / 2).max())
    return out

def fdcheck():
    """far.oseen's derivative formulas against differences of E11, E21 (the bound uses them as the definition)"""
    import far; lam = 23.465; r0, t0 = 3e3, .03; e = 1e-4
    def E(x1, x2): r = np.hypot(x1, x2); th = np.arctan2(x2, x1); a = far.oseen(np.array([r]), np.array([th]), lam); return a[0][0], a[1][0]
    x1, x2 = r0 * np.cos(t0), r0 * np.sin(t0); d = far.oseen(np.array([r0]), np.array([t0]), lam)[3]
    num = [(E(x1 + e, x2)[0] - E(x1 - e, x2)[0]) / 2 / e, (E(x1, x2 + e)[0] - E(x1, x2 - e)[0]) / 2 / e, (E(x1 + e, x2)[1] - E(x1 - e, x2)[1]) / 2 / e, (E(x1, x2 + e)[1] - E(x1, x2 - e)[1]) / 2 / e]
    return max(abs(abs(float(a[0])) - abs(b)) / abs(b) for a, b in zip(d, num))

def check(k, R0=1.7e4, om=('8.53', '8.58'), lam=('23.44', '23.49'), rho='0', remu='0', lc='23.465', oc='8.5561', eta='.35', c='.3', th='.5'):
    """upper bound of Q = max eigenvalue of N over r >= R0, all theta, lam_r in lam, |sigma| <= rho, omega in k*om, Re mu >= -remu, with delta = 2 th eta omega / lam^2, kappa fixed at (lc, k oc):
    N = -(m - c kap) - (lam_r + de sig) D,  m = Re mu + de om - (de lam_r + rho)^2 |U|^2/(4 eta) - (de lam_r + rho)|Om0|/2  (Section 14 1, complex lam);  N <= 0 iff Q <= 0.
    The U_i terms of n1 (complex lam) are not included: -Q is what is left for them."""
    m = iv.mpf; k = m(k); eta, c, rho = m(eta), m(c), m(rho); wc = k * m(oc); lc = m(lc); de = 2 * m(th) * eta * wc / lc ** 2; kap = de * wc - de ** 2 * lc ** 2 / (4 * eta)
    A, B, C, _ = bounds(R0); A, B, C = m(A), m(B), m(C); Lr = m(lam[1]); Lam = Lr + de * rho; Gam = de * Lr + rho
    Q = Lam * A + Gam * B / 2 + Gam ** 2 * (1 + C) / (4 * eta) + m(remu) - de * k * m(om[0]) + c * kap
    return Q.b, kap.a, de.a

if __name__ == '__main__':
    print('far.oseen derivatives vs differences (physical x1, x2; d1 is along Galdi x1 = -x1, the bound uses |.|): max rel. dev of |.| %.1e' % fdcheck())
    args = [float(a) for a in sys.argv[1:]] or [1.7e4]
    for R0 in args:
        A, B, C, wh = bounds(R0); Ac = bounds(R0, wake=False)[0]; fl = floats(R0)
        print('R0 %.4g: ||D|| <= %s  |curl| <= %s  |U|^2-1 <= %s   (float sup of the D-envelope at R0 %.3e; control without wake terms %s: %s)'
              % (R0, mp.nstr(A, 4), mp.nstr(B, 4), mp.nstr(C, 4), fl, mp.nstr(Ac, 3), 'FAILS as required' if Ac < fl else 'DOES NOT FAIL'))
    R0 = args[0]
    for lab, kw in (('(a),(b) k = 1, stadium rho .02, Re mu >= -.01, omega in [8.50, 8.61]', dict(rho='.02', remu='.01', om=('8.50', '8.61'))),
                    ('(c),(d) Re mu = 0, lam in I, omega in k [8.53, 8.58]', {})):
        print(lab)
        for k in ((1,) if lab.startswith('(a)') else range(1, 21)):
            Q, kap, de = check(k, R0, **kw); print('  k %2d: kappa %.4f  Q <= %s  (%s; margin -Q/((1-c)kappa) %.3f)' % (k, float(kap), mp.nstr(Q, 4), 'N <= 0' if Q < 0 else 'NOT SHOWN', -float(Q) / (.7 * float(kap))))
    print('(d) K = 12, eta .45, c .45, th 1 (delta, kappa of omega_K = 12 * 8.53; omega >= omega_K only adds -delta (omega - omega_K))')
    Q, kap, de = check(12, R0, om=('8.53', '8.53'), oc='8.53', eta='.45', c='.45', th='1'); print('  kappa %.4f  Q <= %s  (%s; margin -Q/((1-c)kappa) %.3f)' % (float(kap), mp.nstr(Q, 4), 'N <= 0' if Q < 0 else 'NOT SHOWN', -float(Q) / (.55 * float(kap))))
    Q, _, _ = check(1, 1600., rho='.02', remu='.01', om=('8.50', '8.61')); print('control: k = 1 at R0 = 1600: Q <= %s, %s' % (mp.nstr(Q, 4), 'fails as required' if Q > 0 else 'DOES NOT FAIL'))
