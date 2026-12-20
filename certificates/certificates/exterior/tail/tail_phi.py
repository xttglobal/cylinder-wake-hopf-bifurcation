# Certified class constants of the Oseenlet column on |y| >= Z0 (e_k := sup |entry_k(E_{.1})| / W_k) and the source bound
# Phi := max_j sup phi_j / W_c, W_c = <y>^-2 S^-1 (Section 12, piece (I)).  Same majorants as tail_ramp.py (second-order
# wake majorants for all t > 0, exact potential polynomials), every term monotone in |z| >= Z0, so the sup over |z| >= Z0
# is a sup over one direction variable (tau on the wake, c everywhere).  mpmath.iv.
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, numpy as np
from mpmath import iv
import tail_ramp as T
AB = T.AB; AL = T.AL; LAM = T.LAM; F0 = T.F0

def sup_Q(kd, names, A, B, Z0, T1=80.0, ntau=400, nc=2000):
    """sup over |z| >= Z0 of the Euclidean norm of the listed entries, weighted <z>^A S^B."""
    best = 0.0
    cW = iv.mpf([-1, -1 + (T1 + 2) / (LAM * Z0)])
    st = np.sqrt(np.linspace(0, T1, ntau + 1))
    for i in range(ntau):
        tau = iv.mpf([st[i] ** 2, st[i + 1] ** 2])
        v = np.sqrt(sum((T.wake_Q(kd, nm, A, B, tau, Z0) + T.pot_Q(kd, nm, A, B, cW, Z0)) ** 2 for nm in names))
        best = max(best, v)
    tauO = iv.mpf([T1, T1])
    wO = {nm: T.wake_Q(kd, nm, A, B, tauO, Z0) for nm in names}
    for nm in names:
        assert all(T1 >= 2 * (B + j) + 2 for _, _, j in kd[nm][1])
    ce = np.linspace(-1, 1, nc + 1)
    for i in range(nc):
        c = iv.mpf([ce[i], ce[i + 1]])
        v = np.sqrt(sum((wO[nm] + T.pot_Q(kd, nm, A, B, c, Z0)) ** 2 for nm in names))
        best = max(best, v)
    return float(np.nextafter(best * (1 + 1e-12), np.inf))

if __name__ == '__main__':
    Z0 = float(sys.argv[1]) if len(sys.argv) > 1 else 800.0
    iv.dps = 30
    kd = T.kernel_data()
    control = '--control' in sys.argv
    if control:   # deliberately wrong majorants: every wake coefficient scaled by 0.8; the floating check below must fail
        kd = {nm: (k, [(str(float(cf) * 0.8), n, j) for cf, n, j in wl], pol) for nm, (k, wl, pol) in kd.items()}
    e1 = sup_Q(kd, ['E11'], 0.5, 0.5, Z0)
    e2 = sup_Q(kd, ['E12'], 1.0, 0.0, Z0)
    e3 = sup_Q(kd, ['d1E11', 'd1E12'], 1.5, 0.5, Z0)
    e4 = sup_Q(kd, ['d2E11'], 1.0, 1.0, Z0)
    e5 = sup_Q(kd, ['d2E12'], 1.5, 0.5, Z0)
    e = [e1, e2, e3, e4, e5]
    print(("ALTERED" if control else "CERTIFIED")+f" class constants of E_.1 on |y| >= {Z0:g}: e = {[float("%.8g" % x) for x in e]}  (x F0 = {[round(F0*x, 4) for x in e]})")
    s2l = np.sqrt(2 * LAM)
    phi1 = LAM * F0 * (e1 * AL[2] + e2 * AL[3] + e3 * AL[0] + e4 * AL[1])
    phi2 = LAM * F0 * (e1 * AL[2] + s2l * e2 * AL[4] + e3 * AL[0] + e5 * AL[1])
    # check against floating sups of the closed forms on a polar sample of |y| >= Z0 (must lie below the bounds)
    from scipy.special import kve
    kap = T.KAP; fl = np.zeros(5)
    for Rr in np.geomspace(Z0, 1e7, 60):
        f = np.geomspace(1e-7, np.pi, 4000); z1 = -Rr * np.cos(f); z2 = Rr * np.sin(f)
        r = np.hypot(z1, z2); t = kap * r; c = z1 / r; g = z2 / r; p = 1 + c
        eK0 = kve(0, t) * np.exp(-t * p); eK1 = kve(1, t) * np.exp(-t * p); D = eK1 - 1 / t
        E11 = (-eK0 + c * D) / (4 * np.pi); E12 = g * D / (4 * np.pi)
        d1E11 = kap / (4 * np.pi) * (eK0 * g * g + (1 - 2 * c * c) * D / t); d2E11 = kap / (4 * np.pi) * (eK1 * g - c * g * (eK0 + 2 * D / t))
        d1E12 = kap / (4 * np.pi) * (-g * (eK1 + c * eK0) - 2 * c * g * D / t); d2E12 = -d1E11
        Sy = 1 + LAM * (r + z1)
        v = [np.abs(E11) * (1 + r) ** .5 * Sy ** .5, np.abs(E12) * (1 + r), np.hypot(d1E11, d1E12) * (1 + r) ** 1.5 * Sy ** .5,
             np.abs(d2E11) * (1 + r) * Sy, np.abs(d2E12) * (1 + r) ** 1.5 * Sy ** .5]
        fl = np.maximum(fl, [x.max() for x in v])
    ok = all(fl[k] <= e[k] for k in range(5))
    print(f"floating sups on the sample: {[float('%.6g' % x) for x in fl]};  all below the bounds: {ok}" + ("   (CONTROL: must be False)" if control else ""))
    if control:
        if ok: raise ArithmeticError("altered sample was accepted")
        sys.exit(0)
    assert ok
    print(f"CERTIFIED: phi_1 <= {phi1*1.000001:.4f} W_c, phi_2 <= {phi2*1.000001:.4f} W_c on |y| >= {Z0:g}  (Phi = {max(phi1, phi2)*1.000001:.4f})")
