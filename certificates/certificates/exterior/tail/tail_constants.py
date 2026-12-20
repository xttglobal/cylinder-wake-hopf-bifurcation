# Rigorous upper bounds for the constants c_1..c_5 (and c_omega) of Section 12, section 4,
# in interval arithmetic (mpmath.iv, 60 digits).  Every number used is an enclosure; the sup over r >= 1 is
# bounded by (i) interval evaluation of the full sum on a partition of [1, r1] into cells and (ii) on
# [r1, oo) by the monotone envelope described in Section 12 (each term is c * prod (alpha+beta r)^p
# * [log(alpha + beta r^q)], the r-power is <= 0, and the envelope is taken at r1 after the decrease
# criterion is asserted).
# Usage: python3 tail_constants.py [R ...]      (R = support radius of f; default 0, i.e. Section 12 itself)
# Control (must fail): --stokes replaces the kernel majorants by those a Stokes kernel would need: the
# wake exponent n of E11 is set to 0 (|E^St| ~ log r does not decay), and the script must report that the
# supremum is infinite (assertion of a negative r-power fails).
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys
from mpmath import iv, mp
iv.dps = 60
mp.dps = 30
I = iv.mpf
lam = I(25); kap = lam/2; eps = 1/kap
k0 = iv.sqrt(iv.pi/2); sp = iv.sqrt(iv.pi)
theta = 2*iv.pi/iv.sqrt(2*lam)
c0 = iv.log(1 + 2*iv.sqrt(2*lam))
cprime = (2 - iv.sqrt(3))/6
half = I(1)/2

def Cjb(j, b):
    j = I(j); b = I(b)
    q = 2*b + 2*j - 1
    ts = (q + iv.sqrt(q*q + 8*j))/2
    val = (1 + ts)**b * iv.exp(-ts/2)
    if j.b > 0:
        val = val*(ts/2)**j
    return val

def I0(R):
    if R == 0: return iv.pi/2
    w = iv.sqrt(I(R))
    # I0(R) = atan(1/w) + w/(1+R) <= 1/w + w/(1+R)  (w = sqrt R)
    b = 1/w + w/(1 + I(R))
    return b if b.b < (iv.pi/2).a else iv.pi/2
def I1(R):
    if R < 1: return iv.pi/2*(1 + 2*iv.log(2))
    return 2*iv.sqrt(1/I(R))*(iv.log(2*I(R)) + 2)
def M1(R): return theta*I0(R)
def Mhalf(R): return theta*(c0*I0(R) + I1(R)/2)

# ---- kernel majorants (Section 12) ----
# wake terms: list of (coef, n, j) meaning coef*|z|^{-n} psi_j(tau); potential: (coef, m) or None
fE = 1/(4*iv.pi); fD = kap/(4*iv.pi)
def W(f, a, n, j): return (f*a*kap**(-I(n)), n, j)
K = {
 'E11': ([W(fE, (2+eps)*k0, 0.5, 0)], (fE/kap, 1)),
 'E12': ([W(fE, (1+eps)*sp, 1, 0.5)], (fE/kap, 1)),
 'E22': ([W(fE, k0/2, 1.5, 0), W(fE, (1+eps)*k0, 1.5, 1)], (fE/kap, 1)),
 'd1E11': ([W(fD, (1+eps)*k0, 1.5, 0), W(fD, 2*k0, 1.5, 1)], (fD/kap**2, 2)),
 'd2E12': ([W(fD, (1+eps)*k0, 1.5, 0), W(fD, 2*k0, 1.5, 1)], (fD/kap**2, 2)),
 'd2E11': ([W(fD, (2+eps)*sp, 1, 0.5), W(fD, 2*(1+eps)*sp, 2, 0.5)], (fD/kap**2, 2)),
 'd1E12': ([W(fD, (2.5+2*eps)*sp, 2, 0.5), W(fD, sp, 2, 1.5)], (fD/kap**2, 2)),
 'd2E22': ([W(fD, (2.5+2*eps)*sp, 2, 0.5), W(fD, sp, 2, 1.5)], (fD/kap**2, 2)),
 'd1E22': ([W(fD, (2+eps)*k0, 1.5, 0), W(fD, k0, 2.5, 2)], (fD/kap**2, 2)),
 'd1G': ([W(fD, k0, 1.5, 0), W(fD, 2*(1+eps)*k0, 1.5, 1)], None),
 'd2G': ([W(fD, 2*(1+eps)*sp, 1, 0.5)], None),
}
t1 = kap/2
PA = iv.sqrt(iv.pi*t1/2) + 2 + t1
PB = 3 + 2*t1 + iv.sqrt(iv.pi*t1/2)/2
PC = 2*iv.sqrt(iv.pi*t1/2) + 4 + 3*t1
NE = (iv.sqrt(iv.pi/lam)*(4*iv.pi/3)*I(2)**(-1.5) + iv.pi/2 + iv.pi*kap/12)/(4*iv.pi)
NEAR = {'E11': ('E', NE), 'E12': ('E', NE), 'E22': ('E', NE),
        'd1E11': ('Q', PA), 'd2E12': ('Q', PA), 'd2E11': ('Q', PB), 'd1E12': ('Q', PB), 'd2E22': ('Q', PB),
        'd1E22': ('Q', PC), 'd1G': ('Q', 2*iv.sqrt(iv.pi*t1/2) + 2 + 2*t1), 'd2G': ('Q', 2 + 2*t1)}

# ---- terms: (coef, factors) ; factor kinds:
#  ('lin', a, b, p)  -> (a + b r)^p        ('RR', p) -> (1 + max(r/2, R))^p     ('MR', p) -> max(2r, R)^p
#  ('log', a, b, q)  -> log(a + b r^q)     ('ind', thr) -> 1_{r > thr}
def Lam(n):   # Lambda_n(r) = int_{1/2}^{r/2} rho^{1/2-n}, as list of (coef, factors)
    if n == 0:   return [(2*half**I(1.5)/3, [('lin', 0, 1, 1.5)]), (-2*half**I(1.5)/3, [])]
    if n == 0.5: return [(half, [('lin', -1, 1, 1)])]
    if n == 1:   return [(2/iv.sqrt(2), [('lin', 0, 1, 0.5)]), (-2/iv.sqrt(2), [])]
    if n == 1.5: return [(I(1), [('log', 0, 1, 1)])]
    if n == 2:   return [(2*iv.sqrt(2), []), (-2*iv.sqrt(2), [('lin', 0, 1, -0.5)])]
    if n == 2.5: return [(I(2), []), (I(-2), [('lin', 0, 1, -1)])]
    raise ValueError(n)
def mul(terms, c, facs): return [(c*tc, facs + tf) for tc, tf in terms]

def terms_for(kernels, A, B, R, stokes=False):
    out = []
    wA = ('lin', 1, 1, A)
    II = ('ind', 2*I(R)/3); RR = ('RR', -2)
    for name in kernels:
        wl, pot = K[name]
        for (a, n, j) in wl:
            if stokes and name == 'E11': n = 0.0
            if B in (0, 0.5):
                C = Cjb(j, 1.5)
                M = Mhalf(R) if B == 0.5 else M1(R)
                out.append((a*C*2**I(n)*M, [wA, ('lin', 0, 1, -n)]))
                out += mul(Lam(n), a*C*theta, [wA, II, RR])
            else:   # B == 1, Section 12
                C = Cjb(j, 2)
                out.append((a*C*2**I(n)*M1(R), [wA, ('lin', 0, 1, -n)]))          # T1, far
                out += mul(Lam(n), 2*a*C*theta, [wA, II, RR])                      # T1 + T2^II
                if n == 1:   # int_{r/2}^{3r} rho^{-1/2} = 2(sqrt3 - sqrt(1/2)) r^{1/2}
                    out.append((a*C*theta*2*(iv.sqrt(3) - iv.sqrt(half)), [wA, ('ind', I(R)/2), RR, ('lin', 0, 1, 0.5)]))
                else:        # n = 3/2: log 6
                    out.append((a*C*theta*iv.log(6), [wA, ('ind', I(R)/2), RR]))
                out.append((a*C*(I(9)/4)*theta/(n + half)*2**(I(n) + half), [wA, ('MR', -0.5 - n)]))
                # T2^I: (r/2)^{-n} max{(2/c')M1, 12 M1 + 8 pi sqrt(3/lam) r^{-1/2} log(1+r/2) + 2 theta I0}
                ZI = ('ind', 2*I(R))
                base = [wA, ZI, ('lin', 0, 1, -n)]
                # we bound max{X, Y} <= X + Y (both nonnegative): rigorous, slightly lossy
                out.append((a*C*2**I(n)*(2/cprime)*M1(R), base))
                out.append((a*C*2**I(n)*(12*M1(R) + 2*theta*I0(R)), base))
                out.append((a*C*2**I(n)*8*iv.pi*iv.sqrt(3/lam), base + [('lin', 0, 1, -0.5), ('log', 1, half, 1)]))
        if pot is not None:
            P, m = pot
            if B == 0.5:
                out.append((P*2**I(m)*M1(R), [wA, ('lin', 0, 1, -m), ('lin', 1, 2*lam, 0.5)]))
                if m == 1:
                    out.append((P*iv.sqrt(2)*2*iv.pi*half, [wA, II, RR, ('lin', -1, 1, 1)]))
                    out.append((P*iv.sqrt(3)*iv.pi, [wA, II, RR, ('lin', 0, 1, 1)]))
                else:
                    out.append((P*iv.sqrt(2)*2*iv.pi, [wA, II, RR, ('log', 0, 1, 1)]))
                    out.append((P*4*iv.sqrt(3)*iv.pi/2, [wA, II, RR, ('log', 1, iv.sqrt(lam/3), 0.5)]))
                    out.append((P*4*iv.sqrt(3)*I(5)/2*iv.log(2), [wA, II, RR]))
            elif B == 0:
                assert m == 1
                out.append((P*2*M1(R), [wA, ('lin', 0, 1, -1)]))
                L = [('lin', 0, 3/lam, 0.5)]
                out.append((P*4*iv.pi/2, [wA, II, RR] + L + [('log', 1, iv.sqrt(lam/3), 0.5)]))
                out.append((P*4*I(5)/2*iv.log(2), [wA, II, RR] + L))
            else:
                raise ValueError
        kind, Q = NEAR[name]
        nb = Q/4 if kind == 'Q' else Q
        out.append(((1 + lam)**I(B)*nb, [wA, II, RR]))
    return out

def ev_factor(f, r, R):
    k = f[0]
    if k == 'lin':
        _, a, b, p = f
        return (I(a) + I(b)*r)**I(p)
    if k == 'log':
        _, a, b, q = f
        return iv.log(I(a) + I(b)*r**I(q))
    if k == 'ind':
        return I(1) if r.b > f[1].a else I(0)
    if k == 'RR':
        if r.b <= 2*R: return (1 + I(R))**I(f[1])
        assert r.a >= 2*R
        return (1 + r/2)**I(f[1])
    if k == 'MR':
        if r.b <= I(R)/2: return I(R)**I(f[1])
        assert r.a >= I(R)/2
        return (2*r)**I(f[1])
    raise ValueError(k)

def tail(terms, r1):
    """upper bound of sum of terms on [r1, oo)."""
    tot = I(0)
    for c, facs in terms:
        gam = 0.0; rat = I(1); logf = None
        for f in facs:
            k = f[0]
            if k == 'ind': continue
            if k == 'RR': f = ('lin', 1, half, f[1]); k = 'lin'
            if k == 'MR': f = ('lin', 0, 2, f[1]); k = 'lin'
            if k == 'lin':
                _, a, b, p = f
                if I(b).b == 0:
                    rat *= I(a)**I(p); continue
                gam += p
                e1 = (I(b) + I(a)/r1)**I(p); e2 = I(b)**I(p)
                rat *= I(max(e1.b, e2.b))
            else:
                assert logf is None; logf = f
        if c.b <= 0:
            continue   # nonpositive terms are dropped (upper bound)
        if gam > 1e-12:
            raise AssertionError("CONTROL/FAIL: a term grows like a positive power of r, so no finite constant")
        val = c*rat*r1**I(gam)
        if logf is not None:
            _, a, b, q = logf
            lv = iv.log(I(a) + I(b)*r1**I(q))
            assert gam < -1e-12, "log factor without decay"
            assert lv.a >= q/(-gam), "decrease criterion fails at r1"
            val = val*lv
        tot += val
    return tot

def sup_bound(terms, R, r1, ratio=1.004, rU=1.0):
    pts = {rU, r1}
    for thr in (2*R/3, 2*R, R/2):
        if rU < thr < r1: pts.add(float(thr))
    x = rU
    while x < r1:
        x *= ratio; pts.add(min(x, r1))
    pts = sorted(pts)
    best = I(0); arg = None
    for a, b in zip(pts[:-1], pts[1:]):
        r = iv.mpf([a, b])
        s = I(0)
        for c, facs in terms:
            v = c
            for f in facs:
                v = v*ev_factor(f, r, R)
            s += v
        if s.b > best.b: best, arg = s, (a, b)
    tl = tail(terms, I(r1))
    return max(best.b, tl.b), arg, tl.b

ENTRIES = {'c1 (v1; 1/2,1/2)': (['E11', 'E12'], 0.5, 0.5),
           'c2 (v2; 1,0)': (['E12', 'E22'], 1, 0),
           'c3a (d1 v1; 3/2,1/2)': (['d1E11', 'd1E12'], 1.5, 0.5),
           'c3b (d1 v2; 3/2,1/2)': (['d1E12', 'd1E22'], 1.5, 0.5),
           'c5 (d2 v2; 3/2,1/2)': (['d2E12', 'd2E22'], 1.5, 0.5),
           'c_omega (omega; 1,1)': (['d1G', 'd2G'], 1, 1)}

if __name__ == '__main__' and '--d2' not in sys.argv:
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    stokes = '--stokes' in sys.argv
    Rs = [float(a) for a in args] or [0.0]
    rU = float([a for a in sys.argv if a.startswith('--U=')][0][4:]) if any(a.startswith('--U=') for a in sys.argv) else 1.0
    print("C(j,b):", {(j, b): round(float(Cjb(j, b).b), 5) for j in (0, 0.5, 1, 1.5, 2) for b in (1.5, 2)})
    print("M1(0) <=", float(M1(0).b), " Mhalf(0) <=", float(Mhalf(0).b))
    for R in Rs:
        r1 = 1e6*max(1.0, R, rU)
        res = {}
        for name, (ks, A, B) in ENTRIES.items():
            if stokes and name[:2] != 'c1': continue
            res[name] = sup_bound(terms_for(ks, A, B, R, stokes), R, r1, rU=rU)
            print(f"R={R:g} U=|x|>={rU:g}  {name}: sup <= {float(res[name][0]):.6g}   (max on cell {res[name][1]}, tail bound {float(res[name][2]):.4g})", flush=True)
        if not stokes:
            c4 = mp.sqrt(2*25)*res['c3b (d1 v2; 3/2,1/2)'][0] + res['c_omega (omega; 1,1)'][0]
            print(f"R={R:g}  c4 (d2 v1; 1,1) <= sqrt(2 lam) c3b + c_omega = {float(c4):.6g}")

# ======================= second derivatives (Section 12) =======================
# usage: python3 tail_constants.py --d2 [R ...]
def gen_tables():
    sys.path.insert(0, __file__.rsplit('/', 1)[0])
    import majorant_gen as G
    tab = {**G.numeric_table(G.D1), **G.numeric_table(G.D2)}
    import sympy as _sp
    def to_iv(e):
        # exact enclosure of a sympy number built from rationals, integer powers with rational exponents, +, *
        if e.is_Rational: return I(int(e.p))/I(int(e.q))
        if e.is_Add:
            t = I(0)
            for a in e.args: t += to_iv(a)
            return t
        if e.is_Mul:
            t = I(1)
            for a in e.args: t *= to_iv(a)
            return t
        if e.is_Pow and e.exp == _sp.Rational(1, 2): return iv.sqrt(to_iv(e.base))
        if e.is_Pow and e.exp.is_Integer: return to_iv(e.base)**int(e.exp)
        raise ValueError(f"no enclosure rule for {e!r}")
    out = {}
    for nm, (kk, wl, pl) in tab.items():
        pre = kap**I(kk)/(4*iv.pi)
        out[nm] = ([(pre*to_iv(cf)*k0*kap**(-to_iv(_sp.nsimplify(n))), float(n), float(j)) for cf, n, j in wl if cf != 0],
                   [(pre*to_iv(cf)*kap**(-I(m)), m) for cf, m in pl if cf != 0])
    return out
def int_r4_r2(n):
    """int_{r/4}^{r/2} rho^{1/2-n} d rho = const * r^{3/2-n}: returns (const, power)."""
    e = I(1.5) - I(n)
    if abs(1.5 - n) < 1e-12: return iv.log(2), 0.0
    return ((half)**e - (I(1)/4)**e)/e, 1.5 - n
def d2_terms(F, Z, extras, R, GT):
    A = 1.5; wA = ('lin', 1, 1, A); II = ('ind', 2*I(R)/3); RR = ('RR', -2)
    tf, tg = [], []      # terms multiplying ||f|| and ||grad f||
    for name in F:                       # D1: data f, |z| >= r/4, generated majorants
        wl, pl = GT[name]
        for a, n, j in wl:
            C = Cjb(j, 1.5)
            tf.append((a*C*2**I(n)*Mhalf(R), [wA, ('lin', 0, 1, -n)]))
            cst, pw = int_r4_r2(n)
            tf.append((a*C*theta*cst, [wA, II, RR, ('lin', 0, 1, pw)]))
        for P, m in pl:
            assert m == 3
            tf.append((P*8*M1(R), [wA, ('lin', 0, 1, -3), ('lin', 1, 2*lam, 0.5)]))
            tf.append((P*(iv.sqrt(2)*2*iv.pi*2 + 16*iv.pi*iv.sqrt(3)), [wA, II, RR, ('lin', 0, 1, -1)]))
    for name in Z:
        wl, pot = K[name]                # D2: data grad f, zone II (Section 12) + near
        for a, n, j in wl:
            out = mul(Lam(n), a*Cjb(j, 1.5)*theta, [wA, II, RR])
            tg += out
        if pot is not None:
            P, m = pot; assert m == 2
            tg.append((P*iv.sqrt(2)*2*iv.pi, [wA, II, RR, ('log', 0, 1, 1)]))
            tg.append((P*4*iv.sqrt(3)*iv.pi/2, [wA, II, RR, ('log', 1, iv.sqrt(lam/3), 0.5)]))
            tg.append((P*4*iv.sqrt(3)*I(5)/2*iv.log(2), [wA, II, RR]))
        kind, Q = NEAR[name]
        tg.append(((1 + lam)**half*Q/4, [wA, II, RR]))
        wl, pl = GT[name]                # D3: data f times |grad chi| <= 4/r on r/4 <= |z| <= r/2
        for a, n, j in wl:
            cst, pw = int_r4_r2(n)
            tf.append((4*a*Cjb(j, 1.5)*theta*cst, [wA, II, RR, ('lin', 0, 1, pw - 1)]))
        for P, m in pl:
            assert m == 2
            tf.append((4*P*(iv.sqrt(2)*2*iv.pi*iv.log(2) + 4*iv.pi*iv.sqrt(3)), [wA, II, RR, ('lin', 0, 1, -1)]))
    if extras:                           # d22 v1: + f1 - lam d1Gamma*f1  (and -d11(Gamma*f1) is in F/Z)
        tf.append((I(1), [wA, ('lin', 1, 1, -2), ('ind', I(R) - I(1)/10**9)]))
        tf += [(lam*c_, f_) for c_, f_ in terms_for(['d1G'], A, 0.5, R)]
    return tf, tg
D2COMP = {'d11 v1': (['d11E11', 'd11E12'], ['d1E11', 'd1E12'], False),
          'd11 v2': (['d11E12', 'd11E22'], ['d1E12', 'd1E22'], False),
          'd12 v1': (['d12E11', 'd12E12'], ['d1E11', 'd1E12'], False),
          'd12 v2': (['d12E12', 'd12E22'], ['d1E12', 'd1E22'], False),
          'd22 v2': (['d22E12', 'd22E22'], ['d2E12', 'd2E22'], False),
          'd22 v1': (['d11G', 'd12E12', 'd22E12'], ['d1G', 'd1E12', 'd2E12'], True)}
def run_d2(Rs, rU=1.0):
    GT = gen_tables()
    for R in Rs:
        r1 = 1e6*max(1.0, R, rU)
        worst = [0.0, 0.0]
        for comp, (F, Z, ex) in D2COMP.items():
            tf, tg = d2_terms(F, Z, ex, R, GT)
            a = sup_bound(tf, R, r1, rU=rU)[0]; b = sup_bound(tg, R, r1, rU=rU)[0]
            worst = [max(worst[0], float(a)), max(worst[1], float(b))]
            print(f"R={R:g} U=|x|>={rU:g}  {comp}: <= {float(a):.6g} ||f||_(2,1) + {float(b):.6g} ||grad f||_(2,1)", flush=True)
        print(f"R={R:g}  c6: ||D^2 v||_(3/2,1/2) entrywise <= {worst[0]:.6g} ||f|| + {worst[1]:.6g} ||grad f||")
if __name__ == '__main__' and '--d2' in sys.argv:
    args = [float(a) for a in sys.argv[1:] if not a.startswith('--')] or [0.0]
    rU = float([a for a in sys.argv if a.startswith('--U=')][0][4:]) if any(a.startswith('--U=') for a in sys.argv) else 1.0
    run_d2(args, rU)
