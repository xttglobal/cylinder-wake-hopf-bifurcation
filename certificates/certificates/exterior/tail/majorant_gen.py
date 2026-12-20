# Generator of far-zone majorants (Section 12), exact symbolic algebra (sympy):
# for a kernel K among E_ij, dE_ij, d^2E_ij, d^2 Gamma, write (4 pi / kappa^k) K (k = order of derivative)
# in the scaled variables of Section 12 (kappa = 1: t = |w|, c, sigma, e = e^{-tc}, K0(t), K1(t)), substitute
#   e K0 = Wg * g0,  e K1 = Wg * (g0 + d),  c = p - 1,  sigma^2 = p (2 - p),
# (Wg := kappa_0 t^{-1/2} e^{-tp}; 0 <= g0 <= 1, 0 <= d <= 1/(2t) by Section 12 for ALL t > 0), expand, and
# bound each monomial  coef * Wg * g0^a d^b p^q sigma^e t^{-m}  (e in {0,1}) by
#   |coef| 2^{e/2} 2^{-b} kappa_0 t^{-n} (tp)^j e^{-tp},  n = 1/2 + m + b + q + e/2,  j = q + e/2,
# and the e-free (potential) part  sum coef c^a sigma^e t^{-m}  by  sum |coef| t^{-m}.
# Valid for every z != 0 (no restriction t >= t1).  Output: dict name -> (wake list [(coef, n, j)], pot list [(coef, m)])
# with coef the factor in front of |z|^{-n} psi_j(tau) AFTER unscaling (times kappa^{k} /(4 pi) * kappa^{-n}).
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sympy as sp
x, y = sp.symbols('x y', real=True)
t, c, s, e, K0, K1, Wg, g0, d, p = sp.symbols('t c s e K0 K1 Wg g0 d p')
r = sp.sqrt(x**2 + y**2)
class K0c(sp.Function):
    def fdiff(self, argindex=1): return -K1c(self.args[0])
class K1c(sp.Function):
    def fdiff(self, argindex=1): return -K0c(self.args[0]) - K1c(self.args[0])/self.args[0]
k = sp.exp(-x)*K0c(r)
Phi = (sp.log(r) + k)/(4*sp.pi)          # kappa = 1 (lambda = 2): Phi = (log r + k)/(2 pi lambda)
Gam = -k/(2*sp.pi)
BASE = {'E11': Gam - sp.diff(Phi, x), 'E12': -sp.diff(Phi, y), 'E22': sp.diff(Phi, x), 'G': Gam}
def to_poly(ex):
    ex = ex.subs({K0c(r): K0, K1c(r): K1}).subs(sp.exp(-x), e).subs({x: t*c, y: t*s})
    ex = ex.subs(sp.sqrt(t**2*c**2 + t**2*s**2), t)
    ex = sp.expand(ex*4*sp.pi)
    ex = ex.subs({e*K0: Wg*g0, e*K1: Wg*(g0 + d)})
    ex = sp.expand(ex)
    assert not ex.has(e) and not ex.has(K0) and not ex.has(K1), ex
    return ex
def reduce_sigma(poly_expr):
    # replace s^2 -> 1 - c^2 repeatedly is wrong for the wake part (we want p); do: s^(2k+e) -> (p(2-p))^k s^e after c->p-1
    P = sp.Poly(sp.expand(poly_expr), s)
    out = 0
    for (deg,), coef in P.terms():
        out += coef*(p*(2 - p))**(deg//2)*s**(deg % 2)
    return sp.expand(out)
def majorant(ex):
    wake = sp.expand(ex.coeff(Wg, 1)); pot = sp.expand(ex.coeff(Wg, 0))
    assert sp.expand(ex - Wg*wake - pot) == 0
    wake = reduce_sigma(sp.expand(wake.subs(c, p - 1)))
    terms = {}
    for mon, coef in sp.Poly(wake, g0, d, p, s, 1/t).terms():
        a, b, q, ee, m = mon
        n = sp.Rational(1, 2) + m + b + q + sp.Rational(ee, 2); j = q + sp.Rational(ee, 2)
        terms[(n, j)] = terms.get((n, j), 0) + abs(coef)*sp.sqrt(2)**ee/2**b
    # potential: |c|, |s| <= 1
    pots = {}
    pot = sp.expand(pot.subs(s**2, 1 - c**2))
    for mon, coef in sp.Poly(pot, c, s, 1/t).terms():
        m = mon[2]
        pots[m] = pots.get(m, 0) + abs(coef)
    return terms, pots
def table(names_orders):
    out = {}
    for name, base, ders in names_orders:
        ex = BASE[base]
        for v in ders: ex = sp.diff(ex, x if v == 1 else y)
        terms, pots = majorant(to_poly(ex))
        out[name] = (len(ders), terms, pots)
    return out
D2 = [('d11E11', 'E11', (1, 1)), ('d12E11', 'E11', (1, 2)),
      ('d11E12', 'E12', (1, 1)), ('d12E12', 'E12', (1, 2)), ('d22E12', 'E12', (2, 2)),
      ('d11E22', 'E22', (1, 1)), ('d12E22', 'E22', (1, 2)), ('d22E22', 'E22', (2, 2)),
      ('d11G', 'G', (1, 1))]
D1 = [('d1E11', 'E11', (1,)), ('d2E11', 'E11', (2,)), ('d1E12', 'E12', (1,)), ('d2E12', 'E12', (2,)),
      ('d1E22', 'E22', (1,)), ('d2E22', 'E22', (2,)), ('d1G', 'G', (1,)), ('d2G', 'G', (2,))]
def numeric_table(names):
    """name -> (k, [(coef_sympy_float_free, n, j)], [(coef, m)]) as exact sympy numbers; the unscaled kernel
    is (kappa^k/(4 pi)) * [ sum coef * kappa_0 * kappa^{-n} |z|^{-n} psi_j  +  sum coef * kappa^{-m} |z|^{-m} ]."""
    T = table(names)
    return {nm: (kk, [(cf, n, j) for (n, j), cf in sorted(w.items())], sorted((cf, m) for m, cf in P.items()))
            for nm, (kk, w, P) in T.items()}
if __name__ == '__main__':
    for nm, (kk, wl, pl) in {**numeric_table(D1), **numeric_table(D2)}.items():
        print(nm, 'order', kk, ' wake (coef*kappa_0, n, j):', [(str(cf), str(n), str(j)) for cf, n, j in wl],
              ' pot (coef, m):', [(str(cf), m) for cf, m in pl], ' min n =', min(n for _, n, _ in wl))
    # telescope: the majorants against 25-digit finite differences at random points (all |z|), lambda = 25
    import mpmath as mpm, random
    mpm.mp.dps = 25
    lam = mpm.mpf(25); kap = lam/2; k0 = mpm.sqrt(mpm.pi/2)
    kk_ = lambda X, Y: mpm.e**(-kap*X)*mpm.besselk(0, kap*mpm.sqrt(X*X + Y*Y))
    Ph = lambda X, Y: (mpm.log(mpm.sqrt(X*X + Y*Y)) + kk_(X, Y))/(2*mpm.pi*lam)
    G_ = lambda X, Y: -kk_(X, Y)/(2*mpm.pi)
    d_ = lambda f, i: (lambda X, Y: mpm.diff(f, (X, Y), (1, 0) if i == 1 else (0, 1)))
    Bm = {'E11': lambda X, Y: G_(X, Y) - d_(Ph, 1)(X, Y), 'E12': lambda X, Y: -d_(Ph, 2)(X, Y),
          'E22': d_(Ph, 1), 'G': G_}
    tab = {**numeric_table(D1), **numeric_table(D2)}
    import sys as _s; NPTS = int(_s.argv[1]) if len(_s.argv) > 1 else 40
    random.seed(3); worst = 0
    for nm, base, ders in D1 + D2:
        kk, wl, pl = tab[nm]
        for it in range(NPTS):
            rr = mpm.mpf(10)**random.uniform(-1.5, 2); th = mpm.pi - mpm.mpf(10)**random.uniform(-5, 0.49)*random.choice([1, -1])
            X, Y = rr*mpm.cos(th), rr*mpm.sin(th)
            val = mpm.diff(Bm[base], (X, Y), (ders.count(1), ders.count(2)))
            tau = lam*(rr + X)
            bound = kap**kk/(4*mpm.pi)*(sum(float(cf)*k0*kap**(-float(n))*rr**(-float(n))*(tau/2)**float(j)*mpm.e**(-tau/2) for cf, n, j in wl)
                                        + sum(float(cf)*kap**(-m)*rr**(-m) for cf, m in pl))
            worst = max(worst, abs(val)/bound)
    print("max |kernel| / generated majorant over random points (must be <= 1):", mpm.nstr(worst, 8))
