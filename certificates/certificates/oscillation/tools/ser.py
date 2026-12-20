"""Polynomial in lam - lamc on [23.44,23.49]. Stored binary coefficients are exact dyadics.
One space for all lam: the Flow is built at lamc (its theta meshes depend on lam), only s.lam changes.
  python3 tools/ser.py node IN j N OUT [it [wo]]   Newton (far weight wo, default 200) (qrstep) at the j-th of N Chebyshev nodes of I, from the c of IN; OUT: c, lam, lamc, par
  python3 tools/ser.py series IN OUT K PASSES [cw | "k=v,.."]   series Newton (flow.qrstep(ser=)): all Taylor coefficients c_0..c_K at once, each pass one QR at c_0 with K+1 right-hand sides;
                                                 IN: c (a flow at lamc) or cs (a series, resumed); cw: first transfer to the nested theta mesh of that cw (flow.prolong); OUT as join, saved every pass
  python3 tools/ser.py join OUT NODE...       interpolate the node solutions -> cs[k] (coefficient of tau^k, long double = exact dyadic), lamc, par, sha256
Use extended precision for the spline residual in Section 9.
The hash is over the exact (hi, lo) double split of each long double, so it does not see padding bytes.
The coefficients are what they are; the certified residual (tools/resid.py) is taken of the polynomial flow over all of I, so interpolation error is part of what it bounds."""
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import sys, time, hashlib; sys.path.insert(0, 'tools'); import numpy as np, flow
LAMC, HW = 23.465, .025
def nodes(N): return LAMC + HW * np.cos(np.pi * (2 * np.arange(N) + 1) / (2 * N))
def space(par, lamc=LAMC, **k): s = flow.Flow(lam=lamc, **par); [setattr(s, a, v) for a, v in k.items()]; return s
LD = np.longdouble
def coeffs(lams, C):
    """monomial coefficients in tau of the interpolant through (lams, C rows), in long double (Newton divided differences, then expansion)"""
    t = (np.asarray(lams, LD) - LD(LAMC)) / LD(HW); N = len(t); d = [np.asarray(c, LD).copy() for c in C]
    for k in range(1, N):
        for i in range(N - 1, k - 1, -1): d[i] = (d[i] - d[i - 1]) / (t[i] - t[i - k])
    a = [d[N - 1]] + [np.zeros_like(d[0]) for _ in range(N - 1)]   # Horner on the Newton form: a(t) <- a(t)(t - t_i) + d_i
    for i in range(N - 2, -1, -1):
        a = [(a[j - 1] if j else 0) - t[i] * a[j] for j in range(N)]; a[0] = a[0] + d[i]
    return np.array([a[j] / LD(HW) ** j for j in range(N)])
def split(v): v = np.asarray(v, LD); hi = v.astype(np.float64); lo = (v - hi).astype(np.float64); assert ((LD(1) * hi + lo) == v).all(); return hi, lo
def value(cs, lam, k=0):
    """k-th lam-derivative of sum cs[j] tau^j"""
    t = LD(lam) - LD(LAMC); out = np.zeros(cs.shape[1:], LD)
    for j in range(k, len(cs)): out = out + np.prod(np.arange(j - k + 1, j + 1)) * t ** (j - k) * cs[j]
    return out
def digest(cs, lamc, par): h = hashlib.sha256(); [h.update(np.ascontiguousarray(v, '<f8').tobytes()) for v in split(cs)]; h.update(np.float64(lamc).tobytes()); h.update(repr(par).encode()); return h.hexdigest()
if __name__ == '__main__':
    if sys.argv[1] == 'node':
        f, j, N, out = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]; it = int(sys.argv[6]) if len(sys.argv) > 6 else 3; wo = float(sys.argv[7]) if len(sys.argv) > 7 else 200.
        z = np.load(f); par = eval(str(z['par']), {'np': np}); s = space(par, wo=wo); lam = nodes(N)[j]; s.lam = lam; c = z['c'].astype(np.longdouble)
        print('node %d/%d lam %.12f  unknowns %d  wo %g' % (j, N, lam, s.n, wo), flush=True)
        for n in range(it):
            t0 = time.time(); d, J = s.qrstep(c); c = c - d
            print('it %d cost %.4e |d| %.2e F %.8f c1 %.5f c2 %.4e bc %s %.0f s' % (n, J.sum(), abs(d).max(), c[s.n], c[s.n + 1], c[s.n + 2], ' '.join('%.0e' % v for v in s.bc), time.time() - t0), flush=True)
            np.savez(out, c=c, lam=lam, lamc=LAMC, par=np.array(repr(par)))
        R = s.numbers(c); print('rho %.2e  rho_w %.2e  m %.2e  m_e %.2e' % R[:4], flush=True)
    elif sys.argv[1] == 'series':
        f, out, K, P = sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5]); z = np.load(f); par = eval(str(z['par']), {'np': np}); s = space(par)
        S = [v.astype(LD) for v in z['cs']] if 'cs' in z.files else [z['c'].astype(LD)]; S = (S + [np.zeros_like(S[0]) for _ in range(K + 1)])[:K + 1]
        if len(sys.argv) > 6:      # a new cw, or keyword changes of the mesh such as "cg=(3e4,.12)" (meshes nested in the old ones)
            par = dict(par, **(eval('dict(%s)' % sys.argv[6]) if '=' in sys.argv[6] else dict(cw=float(sys.argv[6])))); o, s = s, space(par); t0 = time.time(); S = [flow.prolong(o, v, s) for v in S]; del o; print('prolonged to %s: n %d  %.0f s' % (sys.argv[6], s.n, time.time() - t0), flush=True)
        print('series K %d  unknowns %d  par %s' % (K, s.n, par), flush=True)
        for n in range(P):
            t0 = time.time(); X, J = s.qrstep(None, ser=S); S = [S[k] - X[:, k] for k in range(K + 1)]; cs = np.array(S)
            print('pass %d cost %.4e  |dc_k| H^k %s  F %.8f c1 %.5f  bc %s  %.0f s' % (n, J.sum(), ' '.join('%.1e' % (abs(X[:, k]).max() * HW ** k) for k in range(K + 1)), S[0][s.n], S[0][s.n + 1], ' '.join('%.0e' % v for v in s.bc), time.time() - t0), flush=True)
            h = digest(cs, LAMC, par); np.savez(out, cs=cs, lamc=LAMC, par=np.array(repr(par)), sha256=h)
        print('sha256', h, flush=True)
        for l in (LAMC - HW, LAMC, LAMC + HW): s.lam = l; R = s.numbers(value(cs, l)); print('lam %.3f: rho %.2e  rho_w %.2e  m %.2e  m_e %.2e' % ((l,) + tuple(R[:4])), flush=True)
    elif sys.argv[1] == 'join':
        out, fs = sys.argv[2], sys.argv[3:]; Z = [np.load(f) for f in fs]; par = eval(str(Z[0]['par']), {'np': np}); lams = [float(z['lam']) for z in Z]
        assert all(eval(str(z['par']), {'np': np}) == par for z in Z); cs = coeffs(lams, [z['c'] for z in Z])
        for k in range(len(cs)): print('tau^%d: |psi| %.3e  globals %s' % (k, abs(cs[k][:-5]).max(), ' '.join('%.4e' % v for v in cs[k][-5:])))
        for l, z in zip(lams, Z): print('reproduces node %.6f to %.1e' % (l, abs(value(cs, l) - z['c']).max()))
        h = digest(cs, LAMC, par); np.savez(out, cs=cs, lamc=LAMC, par=np.array(repr(par)), sha256=h); print('sha256', h)
