# Closed far field in the physical frame (wake +x1, W = e1 + w): w_c = F a + F^2 b + c1 d_1 E e1-part + c2 d_2 E e2-part, and its pressure.
# a = Oseenlet, b = second-order term u_2^a of Section 9 (Galdi's frame there: w1(x1,x2) = -u1(-x1,x2), w2(x1,x2) = u2(-x1,x2)).  x2 >= 0.
# Also the envelope Phi of Section 3 2, 3.
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np
from scipy.special import k0e, k1e, erf, erfc
AL = np.array([1, .5085, 5.2205, 6.4201, 5.8808]); KW = (.002836, .000545, .004296, .027554, .004296); EPS = (.174, .0292, .302, 1.94, .305); F0, R1, R2, RE = 33.1, 1600., 6400., 5e6; DD = (7, 7, 14, 14, 14); DE = (2, 2, 3, 3, 3)      # Section 3, fifth line

def oseen(r, th, lam):
    """Galdi frame at (-x1, x2): E11, E21, E12, E22 and first derivatives; returns dict of arrays (physical r, th)"""
    k = lam / 2; t = k * r; c = -np.cos(th); g = np.sin(th); ex = np.exp(-2 * t * np.sin(th / 2) ** 2); K0, K1 = k0e(t) * ex, k1e(t) * ex; D = K1 - 1 / t; f = 1 / (4 * np.pi)
    E11, E21, E22 = f * (-K0 + c * D), f * g * D, f * (-K0 - c * D); h = k * f
    return E11, E21, E22, (h * (K0 * g * g + (1 - 2 * c * c) * D / t), h * (K1 * g - c * g * (K0 + 2 * D / t)), h * (-K1 * g - c * g * (K0 + 2 * D / t)), h * (-K0 * g * g + (1 - 2 * g * g) * D / t))

def chiu(th):
    """cutoff of u_2^a in the physical angle: 1 in the wake (th < pi/4), 0 for th > pi/2; with th-derivative"""
    t = (np.pi / 2 - th) / (np.pi / 4); tc = np.clip(t, 2e-3, 1 - 2e-3); a, b = np.exp(-1 / tc), np.exp(-1 / (1 - tc)); c = a / (a + b); d = c * (1 - c) * (1 / tc ** 2 + 1 / (1 - tc) ** 2)
    return np.where(t <= 2e-3, 0., np.where(t >= 1 - 2e-3, 1., c)), np.where((t <= 2e-3) | (t >= 1 - 2e-3), 0., d) * (-4 / np.pi)

def second(r, th, lam):
    """F^-2 * u_2^a in polar form: (r w_r, r w_th) with physical orientation, and p2"""
    k = lam / 2; A2 = 1 / (4 * np.pi * lam); H = A2 / 2 * np.sqrt(np.pi / 2); q = H / np.sqrt(lam)
    sh = np.cos(th / 2)                     # sin(half of Galdi's angle pi - th)
    # psi_o (Galdi) = 2 q r^-1/2 sin(thG/2), thG = pi - th ; B = r^-1/2 * beta(r, th)
    rs = 2 * r * np.sin(th / 2) ** 2        # s = r - x1 (physical)
    w = 2 * r * np.cos(th / 2) ** 2; eta = np.sqrt(k * rs)   # eta~ = sqrt(k) x2/sqrt(w), x2^2/w = s
    HH = A2 / 2 * (-np.sqrt(np.pi / 2) * erfc(np.sqrt(2) * eta) - np.sqrt(np.pi) / 2 * np.exp(-eta ** 2) * erf(eta)); dHH = A2 / 2 * (2 * np.exp(-2 * eta ** 2) - np.exp(-2 * eta ** 2) + np.sqrt(np.pi) * eta * np.exp(-eta ** 2) * erf(eta))
    ee = np.exp(-eta ** 2); b = 2 / np.sqrt(lam) * HH - 2 * q * (sh - 1) * ee
    e_th = np.sqrt(k * r / 2) * np.cos(th / 2); e_xi = eta / 2      # d eta/d th, d eta/d xi ; eta = sqrt(2 k r) sin(th/2)
    e_th = np.sqrt(2 * k * r) * np.cos(th / 2) / 2
    b_e = 2 / np.sqrt(lam) * dHH + 4 * q * (sh - 1) * ee * eta; b_t = b_e * e_th + q * np.sin(th / 2) * ee; b_x = b_e * e_xi
    c, dc = chiu(th); s = r ** -.5
    P = s * (2 * q * sh + c * b); P_t = s * (-q * np.sin(th / 2) + dc * b + c * b_t); P_x = s * (-q * sh - c * b / 2 + c * b_x)
    # Galdi: u = (psi_{,2}, -psi_{,1}) at y = (-x1, x2).  w1 = -u1, w2 = u2: psi_phys(x1,x2) = -psi_G(-x1,x2): d2 -> -psi_G,2 ok; -d1 psi_phys = -psi_G,1 = u2 ok
    thG = np.pi - th; p2 = lam * (q * (r * np.exp(1j * thG)) ** -1.5).real    # lam d_1 phi_o = lam u_o1
    return -P, -P_t, -P_x, p2

def closed(r, th, lam):
    """list over (F, F^2, c1, c2) of (r w_r, r w_th, p) arrays"""
    E11, E21, E22, (d1E11, d2E11, d1E21, d2E21) = oseen(r, th, lam); C, S = np.cos(th), np.sin(th)
    def pol(u1, u2): w1, w2 = -u1, u2; return r * (w1 * C + w2 * S), r * (-w1 * S + w2 * C)
    # pressure: Galdi Delta u + lam d1 u - grad p = 0, p1 = fundamental -(1/2pi) y1/r^2 ; physical p(x) from -Delta w + lam d1 w + grad p = 0 with w(x) = -u(-x): p_phys(x) = p_G(-x)
    y1, y2 = -r * C, r * S; pE1 = -y1 / (2 * np.pi * r * r)
    P, Pt, Px, p2 = second(r, th, lam); pb = -lam / (2 * (2 * np.pi * lam * r) ** 2)
    a = pol(E11, E21); b = (Pt, -Px)
    d1p = -(1 / r ** 2 - 2 * y1 * y1 / r ** 4) / (2 * np.pi); 
    return [(*a, pE1), (*b, pb + p2), (*pol(d1E11, d1E21), d1p), (*pol(-1e4 * 2 * np.pi * d1p, -1e4 * 2 * y1 * y2 / r ** 4), -1e4 * 2 * np.pi * lam * d1p)]

def env(r, th, lam=23.465):
    """lam Phi_1, lam Phi_2, the envelopes w^ (w1, w2, d1w1, d2w1, d1w2, d2w2) and G"""
    E11, E21, E22, (a, b, c, d) = oseen(r, th, lam); s = 2 * r * np.sin(th / 2) ** 2; A, B = (.5, 1, 1.5, 1, 1.5), (.5, 0, .5, 1, .5); W = [(1 + r) ** -A[k] * (1 + lam * s) ** -B[k] for k in range(5)]; o = [AL[k] * W[k] for k in range(5)]
    e = [1.1 * F0 ** 2 * KW[k] * r ** -.5 * W[k] + DD[k] * r ** -DE[k] for k in range(5)]
    h = [F0 * abs(E11) + e[0], F0 * abs(E21) + e[1], F0 * abs(a) + e[2], F0 * abs(b) + e[3], F0 * abs(c) + e[2], F0 * abs(d) + e[4]]
    return lam * (h[0] * o[2] + h[1] * o[3] + h[2] * o[0] + h[3] * o[1]), lam * (h[0] * o[2] + h[1] * o[4] + h[4] * o[0] + h[5] * o[1]), h, np.maximum(1, np.minimum(r, RE) / R2)
