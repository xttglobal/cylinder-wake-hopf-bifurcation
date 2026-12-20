# Section 12 (the ramp piece of the far-target tail): the certified constant L_k^ramp(r_T).
#   (IV)_k(x)/omega_k(x) <= (1+eps1)^A (1+delta)^{2B} L_k^ramp,  L_k^ramp = sup_dir sum_j Qhat_kj M_j / alpha_k  (row 3 Euclidean)
# Part 1: ramp masses M_j = int_{R<=|y|<=2R} mu_j, mu_j = lam R^-1 p'((|y|-R)/R) (tau_j1^2 + tau_j2^2)^{1/2},
#         tau_jl = F0(|E_j1| alpha_l W_l + |E_l1| alpha_j W_j): upper bound by cell sups (the Schur engine's kernel
#         enclosures, its rounding model) times cell areas.
# Part 2: Qhat_kj(z) = |K_kj(z)| <z>^A S(z)^B for |z| >= Z0 = r_T - 2R, as a function of the direction:
#         |K| <= |wake| + |pot|, wake by the second-order majorants (tail_majorant_gen.py), pot = the exact e-free part
#         (polynomial in c, sigma, 1/t), in mpmath interval arithmetic over cells in tau (wake region) and in c (all).
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, os, time
import numpy as np
import mpmath as mp
from mpmath import iv
HERE = os.path.dirname(os.path.abspath(__file__))
LAM, KAP, R, F0 = 25.0, 12.5, 800.0, 35.0
AL = np.array([1, 0.5085, 5.2205, 6.4201, 5.8808])
AB = [(0.5, 0.5), (1.0, 0.0), (1.5, 0.5), (1.0, 1.0), (1.5, 0.5)]
def kernel_data():
    import sympy as sp
    import tail_majorant_gen as TG
    G = TG.G
    names = {'E11': ('E11', ()), 'E12': ('E12', ()), 'E22': ('E22', ()), 'd1E11': ('E11', (1,)), 'd2E11': ('E11', (2,)),
             'd1E12': ('E12', (1,)), 'd2E12': ('E12', (2,)), 'd1E22': ('E22', (1,)), 'd2E22': ('E22', (2,))}
    out = {}
    for nm, (base, ders) in names.items():
        ex = G.BASE[base]
        for v in ders: ex = sp.diff(ex, G.x if v == 1 else G.y)
        P = G.to_poly(ex)
        wake, _ = TG.majorant2(P)
        pot = sp.expand(P.coeff(G.Wg, 0))
        assert sp.expand(P - G.Wg * P.coeff(G.Wg, 1) - pot) == 0
        polys = {}
        for mon, cf in sp.Poly(pot, G.c, G.s, 1 / G.t).terms():
            q = sp.Rational(cf); polys.setdefault(mon[2], []).append((mon[0], mon[1], (int(q.p), int(q.q))))
        out[nm] = (len(ders), [(str(sp.N(cf, 40)), float(n), float(j)) for (n, j), cf in wake.items()], polys)
    return out

ROWS = [[('E11', 'E12')], [('E12', 'E22')], [('d1E11', 'd1E12'), ('d1E12', 'd1E22')], [('d2E11', 'd2E12')], [('d2E12', 'd2E22')]]

def ivf(a): return iv.mpf(a)
def hi(x):
    """a float >= the upper endpoint of an iv interval"""
    return float(np.nextafter(float(mp.mpf(x._mpi_[1])), np.inf))

def wake_Q(kd, nm, A, B, tau, Z0):
    """upper bound of the wake part of Q on a tau-interval, |z| >= Z0 (needs n >= A)."""
    k, wl, _ = kd[nm]
    k0 = iv.sqrt(iv.pi / 2); tot = ivf(0)
    for cf, n, j in wl:
        assert n >= A - 1e-12, (nm, n, A)
        zf = ivf(Z0) ** (A - n) * (1 + ivf(1) / Z0) ** A
        psi = (tau / 2) ** j * iv.exp(-tau / 2) if j > 0 else iv.exp(-tau / 2)
        cfi = iv.mpf(cf) * iv.mpf([1 - 1e-30, 1 + 1e-30])
        tot += ivf(KAP) ** k / (4 * iv.pi) * cfi * k0 * ivf(KAP) ** (-n) * zf * psi * (1 + tau) ** B
    return hi(tot)

def pot_Q(kd, nm, A, B, c, Z0):
    """upper bound of the potential part of Q over a c-interval (sigma = +-sqrt(1-c^2)), |z| >= Z0."""
    k, _, polys = kd[nm]
    sg = iv.sqrt(1 - c * c) if True else None
    best = 0
    for sgn in (1, -1):
        tot = ivf(0)
        for m, terms in polys.items():
            assert m >= A + B - 1e-12, (nm, m, A, B)
            pm = ivf(0)
            for a, b, cf in terms:
                pm += (iv.mpf(cf[0]) / cf[1]) * c ** a * (sgn * sg) ** b
            fac = ivf(KAP) ** (-m) * ivf(Z0) ** (A + B - m) * (1 + ivf(1) / Z0) ** A * (ivf(1) / Z0 + LAM * (1 + c)) ** B
            tot += abs(pm) * fac
        best = max(best, hi(ivf(KAP) ** k / (4 * iv.pi) * tot))
    return best

