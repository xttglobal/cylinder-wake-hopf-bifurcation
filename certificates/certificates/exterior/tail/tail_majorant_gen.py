# Second-order far majorants of the Oseen kernels (Section 12, "Target tail by the disc representation", Section 12).
# Same algebra as majorant_gen.py (Section 12), but with the Bessel factors
# expanded to second order before bounding, so that leading-order cancellations in the wake are kept:
#   g0 = 1 - u/8 + D0,   d := g1 - g0 = u/2 - Dd,   u := 1/t,
#   0 <= D0 <= 9u^2/128,  0 <= Dd <= 3u^2/16      (from the binomial expansion: (1+x)^{-1/2} in [1 - x/2, 1 - x/2 + 3x^2/8]
#   and in [1 - x/2, 1], Gamma(3/2) = sqrt(pi)/2, Gamma(5/2) = 3 sqrt(pi)/4; valid for every t > 0).
# Each monomial coef * Wg * D0^a Dd^b p^q s^e u^m (e in {0,1}) is bounded by
#   |coef| (9/128)^a (3/16)^b 2^{e/2} kappa_0 t^{-n} (tp)^j e^{-tp},   n = 1/2 + m + 2a + 2b + q + e/2,  j = q + e/2,
# (|s| <= (2p)^{1/2}, s^2 = p(2 - p)), and the potential part as in Section 12 (|c|, |s| <= 1).
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, sympy as sp

import majorant_gen as G
t, c, s, Wg, g0, d, p = G.t, G.c, G.s, G.Wg, G.g0, G.d, G.p
u, D0, Dd = sp.symbols('u D0 Dd')
def majorant2(ex):
    wake = sp.expand(ex.coeff(Wg, 1)); pot = sp.expand(ex.coeff(Wg, 0))
    assert sp.expand(ex - Wg*wake - pot) == 0
    wake = wake.subs({g0: 1 - u/8 + D0, d: u/2 - Dd}).subs(t, 1/u)
    wake = G.reduce_sigma(sp.expand(wake.subs(c, p - 1)))
    terms = {}
    for mon, coef in sp.Poly(wake, D0, Dd, p, s, u).terms():
        a, b, q, ee, m = mon
        n = sp.Rational(1, 2) + m + 2*a + 2*b + q + sp.Rational(ee, 2); j = q + sp.Rational(ee, 2)
        terms[(n, j)] = terms.get((n, j), 0) + abs(coef)*sp.Rational(9, 128)**a*sp.Rational(3, 16)**b*sp.sqrt(2)**ee
    pots = {}
    pot = sp.expand(pot.subs(s**2, 1 - c**2))
    for mon, coef in sp.Poly(pot, c, s, 1/t).terms():
        pots[mon[2]] = pots.get(mon[2], 0) + abs(coef)
    return terms, pots
def table2(names):
    out = {}
    for name, base, ders in names:
        ex = G.BASE[base]
        for v in ders: ex = sp.diff(ex, G.x if v == 1 else G.y)
        terms, pots = majorant2(G.to_poly(ex))
        out[name] = (len(ders), [(cf, n, j) for (n, j), cf in sorted(terms.items())], sorted((cf, m) for m, cf in pots.items()))
    return out
D0L = [('E11', 'E11', ()), ('E12', 'E12', ()), ('E22', 'E22', ())]
D2X = G.D2 + [('d22E11', 'E11', (2, 2))]
if __name__ == '__main__':
    tab = {**table2(D0L), **table2(G.D1), **table2(D2X)}
    for nm, (kk, wl, pl) in tab.items():
        print(nm, 'order', kk, ' min n =', min(n for _, n, _ in wl), ' wake:', [(str(cf), str(n), str(j)) for cf, n, j in wl],
              ' pot:', [(str(cf), m) for cf, m in pl])
    # guard: the second-order majorants against 25-digit numerical derivatives of the definitions at random points
    import mpmath as mpm, random
    mpm.mp.dps = 25
    lam = mpm.mpf(25); kap = lam/2; k0 = mpm.sqrt(mpm.pi/2)
    kk_ = lambda X, Y: mpm.e**(-kap*X)*mpm.besselk(0, kap*mpm.sqrt(X*X + Y*Y))
    Ph = lambda X, Y: (mpm.log(mpm.sqrt(X*X + Y*Y)) + kk_(X, Y))/(2*mpm.pi*lam)
    G_ = lambda X, Y: -kk_(X, Y)/(2*mpm.pi)
    d_ = lambda f, i: (lambda X, Y: mpm.diff(f, (X, Y), (1, 0) if i == 1 else (0, 1)))
    Bm = {'E11': lambda X, Y: G_(X, Y) - d_(Ph, 1)(X, Y), 'E12': lambda X, Y: -d_(Ph, 2)(X, Y), 'E22': d_(Ph, 1), 'G': G_}
    NPTS = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    random.seed(5); worst = 0
    for nm, base, ders in D0L + G.D1 + D2X:
        kk, wl, pl = tab[nm]
        for it in range(NPTS):
            rr = mpm.mpf(10)**random.uniform(-1, 3); th = mpm.pi - mpm.mpf(10)**random.uniform(-6, 0.49)*random.choice([1, -1])
            X, Y = rr*mpm.cos(th), rr*mpm.sin(th)
            val = mpm.diff(Bm[base], (X, Y), (ders.count(1), ders.count(2))) if ders else Bm[base](X, Y)
            tau = lam*(rr + X)
            bound = kap**kk/(4*mpm.pi)*(sum(float(cf)*k0*kap**(-float(n))*rr**(-float(n))*(tau/2)**float(j)*mpm.e**(-tau/2) for cf, n, j in wl)
                                        + sum(float(cf)*kap**(-m)*rr**(-m) for cf, m in pl))
            worst = max(worst, abs(val)/bound)
    print("max |kernel| / second-order majorant over random points (must be <= 1):", mpm.nstr(worst, 8))
