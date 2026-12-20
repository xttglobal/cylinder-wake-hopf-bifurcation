# Sources in the thin strip 0 < |y|-R1 < DEL seen from targets 0 < |x|-R1 <= DEL  (Section 12).
#   lam int_{strip} (|E_.1| Phi_1 + |E_.2| Phi_2)[g G w~] <= s_k * (g G w~_k)(x),  k = 0..4, every lambda in I.
# IEEE double, every quantity a product/sum of positive terms with < 100 operations: relative rounding < 1e-12, covered by the factor UP.
#   python3 strip.py [--control]      control: the target loses its edge weight h_k(x); must exceed the goal .34
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import numpy as np, sys
from scipy.special import k0e, k1e
CTL = '--control' in sys.argv; UP = 1 + 1e-6
L0, L1 = 23.44, 23.49; K0, K1 = L0/2, L1/2; R1, DEL, F0 = 1600., .005000000001, 33.1
al = np.array([1, .5085, 5.2205, 6.4201, 5.8808]); A = np.array([.5, 1, 1.5, 1, 1.5]); B = np.array([.5, 0, .5, 1, .5])
CK = np.array([1, 1.2, 1.1, 1, 1.1]); KW = np.array([.002836, .000545, .004296, .027554, .004296])
E25 = np.array([.063896, .0063742, .061782, .35036, .061773]); DEG = np.array([0, 0, 1, 1, 1])
W = lambda r, s, lam, k: (1+r)**-A[k]*(1+lam*s)**-B[k]
HP = 80*.05**.6                                                # hp(d) = HP d^-.6 below .05
def wake(a):                                                   # range of 1 - cos over an angle interval [a0,a1]
    a0, a1 = a; lo = np.where((a0 <= 0) & (a1 >= 0), 0, np.minimum(1-np.cos(a0), 1-np.cos(a1)))
    lo = np.where((a1 >= 2*np.pi) | (a0 <= -2*np.pi), 0, lo)   # full turns
    hi = np.maximum(1-np.cos(a0), 1-np.cos(a1)); hi = np.where(((a0 <= np.pi) & (a1 >= np.pi)) | ((a0 <= -np.pi) & (a1 >= -np.pi)), 2, hi)
    return R1*lo, (R1+DEL)*hi
def src(s0, s1):
    """lam Phi_i <= P_i + Q_i d^-.6 on the strip at wake variable s in [s0,s1]: returns int_0^DEL of it and the pair (P,Q)"""
    w = [(F0*E25[k]*(L1/25)**(DEG[k]-A[k]+0*1.)*UP if DEG[k]-A[k] > 0 else F0*E25[k]*(L0/25)**(DEG[k]-A[k]))*W(R1, s0, L0, k)
         + 1.1*F0**2*KW[k]*R1**-.5*W(R1, s0, L0, k) + (7/R1**2 if k < 2 else 14/R1**3) for k in range(5)]
    m = np.minimum(1, L1*s1/900); o = [al[k]*W(R1, s0, L0, k) for k in range(5)]
    h0, h1, h2 = np.maximum(1, 5*m), 7.2, 1.1*HP*np.maximum(1, 40*m); h3 = np.maximum(HP*np.maximum(1, 40*m), 2500*m); h4 = h2
    P1, Q1 = L1*(w[2]*h0*o[0]+w[3]*h1*o[1]), L1*(w[0]*h2*o[2]+w[1]*h3*o[3])
    P2, Q2 = L1*(w[2]*h0*o[0]+w[4]*h1*o[1]), L1*(w[0]*h2*o[2]+w[1]*h4*o[4])
    return (P1, Q1), (P2, Q2)
def tgt(s0, s1):                                               # lower bounds of h_k w_k(x), d_x <= DEL
    m = np.minimum(1, L0*s0/900); e = 1-1e-6; D = DEL**-.6
    h = [np.maximum(1, 5*m*e), 7.2+0*m, 1.1*HP*np.maximum(1, 40*m)*D, np.maximum(HP*np.maximum(1, 40*m), 2500*m*e)*D, 1.1*HP*np.maximum(1, 40*m)*D]
    return [(1 if CTL else h[k])*al[k]*W(R1+DEL, s1, L1, k) for k in range(5)]
f = 1/(4*np.pi)
def Mf(a, b):
    # t K1(t) decreases from 1. For the first interval use
    # K0(t) <= .4211 - log(t), with t(.4211-log(t)) increasing up to b.
    if a == 0: return np.exp(b)*(1 + b*(.4211-np.log(b)))
    return np.exp(b)*(b*k0e(a)*np.exp(-a) + a*k1e(a)*np.exp(-a))
# T = kappa|z| <= 1: |z||grad of a column of E| <= f(M + sqrt2 (M + 1.7183))
def cgrad(t):                                                  # sup over T <= t;  (1 - e^{-cT} T K1)/T <= max(1 + .54, (e^T - 1)/T) <= 1.7183
    g = np.linspace(0, t, 2001); return f*np.max([(1+np.sqrt(2))*Mf(a, b) for a, b in zip(g[:-1], g[1:])]) + f*np.sqrt(2)*1.7183
TS = [1, .7, .5, .3, .2, .1, .05, .02]; CT = [cgrad(t) for t in TS]; CG = CT[0]   # |z||grad E| <= CT[i] for T <= TS[i]
def kernel(zl, sl, sh):
    """columns |.|_1, |.|_2 for rows 0..4 at |z| >= zl, kappa zl > 0, s(z) in [sl,sh]"""
    T = K0*zl; k0, k1 = k0e(T), k1e(T); ex = np.exp(-K0*sl); u = np.minimum(2, sh/zl); gg = np.minimum(1, np.sqrt(2*u)); dk = k0/(2*T)   # k1-k0 <= k0/(2T)
    p = 1/T; G0 = ex*k0; C1 = ex*k1
    e11, e12, e22 = f*(G0+C1+p), f*(gg*C1+p*gg), f*(G0+C1+p)
    d1G, d2G = ex*(u*k1+dk), ex*gg*k1
    d1c, d2c = ex*(2*k1/T+u*k0+dk), ex*gg*(2*k1/T+k0)
    d1g, d2g = ex*gg*(2*k1/T+u*k0+dk), ex*(k1/T+np.minimum(1, 2*u)*k0)
    q = 1/T**2; K = K1*f                                         # d/dz = kappa d/dT
    a11, a12, a22 = K*(d1G+d1c+q), K*(d1g+q), K*(d1G+d1c+q); b11, b12, b22 = K*(d2G+d2c+q), K*(d2g+q), K*(d2G+d2c+q)
    return [(e11, e12), (e12, e22), (np.hypot(a11, a12), np.hypot(a12, a22)), (b11, b12), (b12, b22)]
I1 = DEL; I2 = DEL**.4/.4                                       # int_0^DEL (1, t^-.6)
ell = .99/K1
chord = .99999999
# For |l| = R1 |Delta| <= ell the distance lies between
# hypot(d-t,chord*l) and hypot(DEL,(1+DEL/R1)*ell).
assert K1*np.hypot(DEL, (1+DEL/R1)*ell) < 1 and 1-(ell/R1)**2/24 > chord
th = np.concatenate([[0], np.geomspace(2e-4, np.pi, 400)])
De = np.geomspace(ell/R1, np.pi, 500); worst = np.zeros(5); arg = [0]*5; parts = [None]*5
for a, b in zip(th[:-1], th[1:]):
    den = tgt(*wake((np.array(a), np.array(b)))); tot = np.zeros(5)
    # inner window
    x0 = ell/R1; (P1, Q1), (P2, Q2) = src(*wake((np.array(a-x0), np.array(b+x0)))); m1, m2 = P1*I1+Q1*I2, P2*I1+Q2*I2
    lg = f*(np.e*(.4211+1-np.log(K0*chord*ell))+2.4301)*2*ell                        # int over |l| < ell of f(e K0 + sqrt2 1.7183), K0(T) <= .4211 + ln 1/T
    J1 = lambda c: 2*(DEL*(np.log(c/DEL)+1) + DEL**2/(2*c)); J2 = lambda c: 2*(I2*(np.log(c/DEL)+2.5) + DEL**1.4/(1.4*c))   # int t^-a 2 asinh(2 ell/t), asinh(v) <= ln 2v + 1/(2v)
    # c(T) <= CT[-1] + sum of steps on T > TS[i+1]; a step costs int_{|l| < ell, |z| > TS[i+1]/K1} 1/|z| dl <= 2 ln(1/TS[i+1]) + 2
    sg = CT[-1]*((P1+P2)*J1(4*ell)+(Q1+Q2)*J2(4*ell)) + sum((CT[i]-CT[i+1])*(2*np.log(1/TS[i+1])+2) for i in range(len(TS)-1))*(m1+m2)
    sg /= chord
    inn = [lg*(m1+m2), lg*(m1+m2), sg, sg, sg]
    out = np.zeros(5)
    for sgn in (1, -1):
        p, q = De[:-1], De[1:]; ya, yb = (a+p, b+q) if sgn > 0 else (a-q, b-p)   # theta_y
        (P1, Q1), (P2, Q2) = src(*wake((ya, yb))); m1, m2 = P1*I1+Q1*I2, P2*I1+Q2*I2
        # z1 = x1-y1 with wake along -x1: z1 = cos th_y - cos th_x = 2 sin(phi) sin((th_x-th_y)/2); phi = mean angle; th_x-th_y = -sgn Delta
        f0, f1 = (a+ya)/2, (b+yb)/2; sn = np.sin(f0), np.sin(f1)
        lo, hi = np.minimum(*sn), np.maximum(*sn)
        hi = np.where((f0 <= np.pi/2) & (f1 >= np.pi/2), 1, hi); lo = np.where((f0 <= -np.pi/2) & (f1 >= -np.pi/2), -1, lo)
        S0, S1 = np.sin(p/2), np.sin(q/2); zl = 2*R1*S0*(1-1e-9)
        mn, mx = (1-hi, 1-lo) if sgn > 0 else (1+lo, 1+hi)
        sl = np.maximum(0, 2*R1*S0*mn-.0101); sh = 2*(R1+DEL)*S1*mx+.0201
        ker = kernel(zl, sl, sh); w = (R1+DEL)*(q-p)
        for k in range(5): out[k] += np.sum((ker[k][0]*m1+ker[k][1]*m2)*w)
    for k in range(5):
        v = (inn[k]+out[k])/den[k]*(1+DEL/R1)**2*UP
        if v > worst[k]: worst[k], arg[k], parts[k] = v, (a, b), (float(inn[k]/den[k]), float(out[k]/den[k]))
print('c_grad %.4f' % CG)
for k in range(5): print('row %d strip <= %.5f at theta_x in [%.5f, %.5f]  (inner %.5f, outer %.5f)' % ((k+1, worst[k])+arg[k]+parts[k]))
ok = max(worst) <= .34; print(('CONTROL ' if CTL else '')+('OK' if ok else 'EXCEEDS')+' goal .34, max %.5f' % max(worst))

if bool(ok) == CTL: sys.exit(1)
