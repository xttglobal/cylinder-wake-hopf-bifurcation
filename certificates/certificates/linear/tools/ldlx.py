# certified inertia bound through ldlx.c: neg(M - diag(dl)) <= neg(D) of a long double L D L^T, the rounding covered by a per-row shift checked after the factorisation
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import ctypes as C, os, subprocess, numpy as np, scipy.sparse as sp
H = os.path.dirname(os.path.abspath(__file__)); so = os.path.join(H, 'libldlx.so'); src = os.path.join(H, 'ldlx.c')
if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(src):      # with CHOLMOD (AMD order) where it is installed, gcc only otherwise (nested dissection below)
    t = '%s.%d' % (so, os.getpid())
    try: subprocess.check_call(['gcc', '-O2', '-shared', '-fPIC', '-DHAVE_CHOLMOD', '-o', t, src, '-I/usr/include/suitesparse', '-lcholmod', '-lm'], stderr=subprocess.DEVNULL)
    except subprocess.CalledProcessError: subprocess.check_call(['gcc', '-O2', '-shared', '-fPIC', '-o', t, src, '-lm'])
    os.replace(t, so)
l = C.CDLL(so); P = C.c_void_p; l.ldlx_perm.restype = C.c_int64; l.ldlx_perm.argtypes = [C.c_int64, P, P, P, P]; l.ldlx.restype = C.c_int; l.ldlx.argtypes = [C.c_int64] + [P] * 9
def nd(U, leaf=32):
    """fill-reducing order by nested dissection on the graph of U (any order is sound; this one needs scipy only): BFS level structure from a
    pseudo-peripheral node, the median level (its nodes adjacent to the next level) is the separator, numbered last"""
    from scipy.sparse.csgraph import connected_components, shortest_path
    n = U.shape[0]; G = (U + U.T).tocsr(); G.setdiag(0); G.eliminate_zeros(); G.data[:] = 1; out = []
    # A global tail touches every exterior cell. Eliminate it last, or the
    # graph distances used below would collapse along the entire annulus.
    dense = np.diff(G.indptr) > 1024
    stack = [(None, np.flatnonzero(dense)), np.flatnonzero(~dense)]
    def far(S, v): d = shortest_path(S, unweighted=True, indices=v); f = np.isfinite(d); return d, int(np.flatnonzero(f)[np.argmax(d[f])])
    while stack:
        I = stack.pop()
        if isinstance(I, tuple): out.append(I[1]); continue
        if len(I) <= leaf: out.append(I); continue
        S = G[I][:, I]; nc, lab = connected_components(S, directed=False)
        if nc > 1: stack.extend(I[lab == c] for c in range(nc)); continue
        d, v = far(S, 0)
        for _ in range(2): d, v = far(S, v)
        d = d.astype(np.int64); cs = np.cumsum(np.bincount(d)); m = int(np.searchsorted(cs, cs[-1] / 2))
        if m == 0 or m >= d.max(): out.append(I); continue
        nxt = (d == m + 1).astype(float); sep = (d == m) & (S @ nxt > 0)
        stack.append((None, I[sep])); stack.append(I[d > m]); stack.append(I[(d < m) | ((d == m) & ~sep)])
    return np.concatenate(out)
def perm_of(n, a, how='auto'):
    perm = np.zeros(n, np.int64)
    if how != 'nd' and l.ldlx_perm(n, *[v.ctypes.data for v in a], perm.ctypes.data) >= 0: return perm
    return nd(sp.csc_matrix((a[2], a[1], a[0]), shape=(n, n))).astype(np.int64)
def upper(M):
    U = sp.triu(M).tocsc(); U.sum_duplicates(); U.sort_indices(); n = U.shape[0]
    d = U.diagonal(); assert np.all(d != 0) and np.all(np.isfinite(U.data)), 'every diagonal entry must be stored and nonzero'
    return n, U.indptr.astype(np.int64), U.indices.astype(np.int64), U.data.astype(float)
def factor(n, a, dl, sh, perm):
    need = np.zeros(n); out = np.zeros(3, np.int64); dout = np.zeros(3)
    z = lambda v: None if v is None else np.ascontiguousarray(v, float).ctypes.data
    dlc = None if dl is None else np.ascontiguousarray(dl, float); shc = None if sh is None else np.ascontiguousarray(sh, float)
    r = l.ldlx(n, a[0].ctypes.data, a[1].ctypes.data, a[2].ctypes.data, None if dlc is None else dlc.ctypes.data, None if shc is None else shc.ctypes.data, perm.ctypes.data, need.ctypes.data, out.ctypes.data, dout.ctypes.data)
    if r: raise RuntimeError('ldlx: %s' % ('allocation' if r < 0 else 'zero pivot %d' % (r - 1)))
    return need, dict(neg=int(out[0]), nnz=int(out[1]), cmax=int(out[2]), dmin=dout[0], need=dout[1], rmax=dout[2])
def negbound(M, dl=None, sh=None, grow=2., how='auto', perm=None, verbose=False):
    """an upper bound of neg(M - diag(dl)) that holds for the real matrix whose upper triangle are the doubles of M: two factorisations,
    the second with sh = grow * need of the first (scaled units), checked; returns (bound, info). sh may also be given."""
    n, *a = upper(M)
    perm = perm_of(n, a, how) if perm is None else np.ascontiguousarray(perm, np.int64)
    assert np.array_equal(np.sort(perm), np.arange(n))
    if sh is None:
        need, i0 = factor(n, a, dl, None, perm); sh = grow * need + 1e-300
        if verbose: print('LDL unshifted', n, i0, flush=True)
    need, i = factor(n, a, dl, sh, perm); ok = bool(np.all(sh >= need)); i.update(ok=ok, shmax=float(sh.max()), slack=float(np.min(sh - need)))
    if verbose: print('LDL checked', n, i, flush=True)
    return (i['neg'] if ok else None), i
if __name__ == '__main__':          # random test against dense eigenvalues, and a control: a matrix with a tiny negative eigenvalue
    r = np.random.default_rng(2); n = 400; A = sp.random(n, n, .02, random_state=3); M = (A + A.T + sp.diags(r.normal(size=n) + .1)).tocsc()
    print(negbound(M)[0], int((np.linalg.eigvalsh(M.toarray()) < 0).sum()))
    Q, _ = np.linalg.qr(r.normal(size=(60, 60))); e = np.abs(r.normal(size=60)) + 1e-3; e[7] = -1e-15; B = (Q * e) @ Q.T
    print('tiny -1e-15:', negbound(sp.csc_matrix(B))[0], 'expect 1;', 'with +1e-15:', negbound(sp.csc_matrix((Q * np.abs(e)) @ Q.T))[0], 'expect 0')
