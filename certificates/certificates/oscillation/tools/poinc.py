"""(Not the constant of the cell remainder: that is the projection constant M'(m) <= M(m), proof/projpoinc.py; Section 14.1 of the paper.)
Verified lower bounds of M(m) = min int_0^1 u'^2 / int_0^1 u^2 over u in H^1(0,1), u orthogonal to the polynomials of degree <= m (Section 14).

Argument.  On P_m-perp the form int u'^2 has compact resolvent, so M(m) = mu > 0 is an eigenvalue: -u'' = mu u + p, p in P_m, u'(0) = u'(1) = 0 (natural conditions).
With t = x - 1/2, mu = k^2, the eigenfunctions split by parity, u = A f(kt) + q, f = cos (q even) or sin (q odd), deg q <= m, since -q'' - k^2 q is again in P_m.
A = 0 puts u in P_m and P_m-perp, so u = 0; take A = 1.  u orthogonal to the polynomials of its parity gives q = -Pi f(k.) (L^2(-1/2,1/2) projection), and u'(1/2) = 0 is
 g(k) = f'(k/2) k - sum_j phi_j'(1/2) <f(k.), phi_j> = 0,  phi_j(t) = sqrt(2j+1) P_j(2t), j <= m of the parity, phi_j'(1/2) = sqrt(2j+1) j(j+1),
 <f(k.), phi_j> = sqrt(2j+1) (-1)^{floor(j/2)} j_j(k/2) (int_{-1}^1 e^{i w s} P_j(s) ds = 2 i^j j_j(w), j_j spherical Bessel).
So g_e(k) = -k sin(k/2) - sum_{j even} (2j+1) j(j+1) (-1)^{j/2} j_j(k/2),  g_o(k) = k cos(k/2) - sum_{j odd} (2j+1) j(j+1) (-1)^{(j-1)/2} j_j(k/2).
A priori M(m) >= 4(m+1)(m+2) (Legendre: int_{-1}^1 u'^2 >= int (1-x^2) u'^2 = sum i(i+1) |a_i|^2 |P_i|^2, scaled to (0,1)).
So M(m) >= k_lo^2 once g_e, g_o have no zero on [k_a, k_lo], k_a = 2 sqrt((m+1)(m+2)): interval arithmetic on a subdivision.
j_n by the upward recurrence from j_0 = sin x / x, j_1 = sin x / x^2 - cos x / x (exact in interval arithmetic; x >= k_a / 2 > m)."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys
from mpmath import iv, mp
iv.dps = 30; mp.dps = 30

def sbes(x, n):
    J = [iv.sin(x) / x, iv.sin(x) / x**2 - iv.cos(x) / x]
    for j in range(1, n): J.append((2 * j + 1) / x * J[j] - J[j - 1])
    return J

def g(k, m, odd):
    x = k / 2; J = sbes(x, max(m, 1))
    if odd: return k * iv.cos(x) - sum((2 * j + 1) * j * (j + 1) * (-1)**((j - 1) // 2) * J[j] for j in range(1, m + 1, 2))
    return -k * iv.sin(x) - sum((2 * j + 1) * j * (j + 1) * (-1)**(j // 2) * J[j] for j in range(2, m + 1, 2))

def nozero(m, odd, a, b, depth=0):
    v = g(iv.mpf([a, b]), m, odd)
    if 0 not in v: return True
    if depth > 50: return False
    c = (a + b) / 2
    return nozero(m, odd, a, c, depth + 1) and nozero(m, odd, c, b, depth + 1)

def bound(m, guess, rel=1e-6):
    """verified M(m) >= k_lo^2, k_lo = sqrt(guess (1 - rel)); None if a zero of g_e g_o is not excluded below k_lo"""
    ka = 2 * mp.sqrt((m + 1) * (m + 2)); klo = mp.sqrt(mp.mpf(guess) * (1 - rel))
    if klo <= ka: return mp.mpf(4 * (m + 1) * (m + 2))
    return klo**2 if nozero(m, False, ka, klo) and nozero(m, True, ka, klo) else None

if __name__ == '__main__':
    sys.path.insert(0, 'tools'); import fem
    MU = fem.poinc(); ctl = len(sys.argv) > 1 and sys.argv[1] == 'control'; out = [mp.pi**2]      # m = 0: Neumann, first non-zero eigenvalue pi^2
    for m in range(1, len(MU)):
        b = bound(m, MU[m] * (1.001 if ctl else 1)); out.append(b); print(m, float(MU[m]), None if b is None else float(b), flush=True)
    if ctl: print('CONTROL', 'FAILED as it must' if all(o is None for o in out[1:]) else 'PASSED for some m (wrong)')
    else: print('MUV = [' + ', '.join('%.6f' % (float(mp.floor(o * 10**6)) / 10**6) for o in out) + ']')
