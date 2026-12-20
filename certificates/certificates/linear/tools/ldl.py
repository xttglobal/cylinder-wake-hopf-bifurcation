# sparse L D L^T without pivoting through ldl.c: inertia of a symmetric matrix, and of M + Z Z^T by the Schur complement
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import ctypes as C, os, subprocess, numpy as np, scipy.sparse as sp
H = os.path.dirname(os.path.abspath(__file__)); so = os.path.join(H, 'ldl_shim.so')
if not os.path.exists(so) or os.path.getmtime(so) < os.path.getmtime(os.path.join(H, 'ldl.c')): subprocess.check_call(['gcc', '-O2', '-shared', '-fPIC', '-o', so, os.path.join(H, 'ldl.c'), '-I/usr/include/suitesparse', '-lcholmod'])
l = C.CDLL(so); l.ldl_new.restype = C.c_void_p; P = C.c_void_p; l.ldl_new.argtypes = [C.c_int64, P, P, P, P, P]; l.ldl_solve.argtypes = [P, C.c_int64, C.c_int64, P]; l.ldl_free.argtypes = [P]
class LDL:
    def __init__(s, M):
        U = sp.triu(M).tocsc(); U.sort_indices(); s.n = U.shape[0]; s.d = [U.indptr.astype(np.int64), U.indices.astype(np.int64), U.data.astype(float)]; inf = np.zeros(4, np.int64); dm = np.zeros(1)
        s.h = l.ldl_new(s.n, *[a.ctypes.data for a in s.d], inf.ctypes.data, dm.ctypes.data); assert inf[0] >= 0 and inf[1] >= 0 and inf[2] == s.n, inf; s.neg, s.nnz, s.dmin = int(inf[1]), int(inf[3]), dm[0]
    def growth(s): m = np.zeros(1, np.int64); l.ldl_growth.restype = C.c_double; l.ldl_growth.argtypes = [P, P]; return l.ldl_growth(s.h, m.ctypes.data), int(m[0])          # norm of |L||D||L^T|, longest row
    def solve(s, b): x = np.array(b, order='F', dtype=float); assert l.ldl_solve(s.h, s.n, 1 if x.ndim == 1 else x.shape[1], x.ctypes.data) == 0; return x
    def __del__(s): l.ldl_free(s.h)
def excess(M, Z):
    """number of negative eigenvalues of M + Z Z^T; smallest pivot; nnz(L)"""
    f = LDL(M); w = np.linalg.eigvalsh(np.eye(Z.shape[1]) + Z.T @ f.solve(Z)); return f.neg - int((w < 0).sum()), f.dmin, f.nnz, f.neg
if __name__ == '__main__':
    r = np.random.default_rng(1); n = 300; A = sp.random(n, n, .01, random_state=1); M = A + A.T + sp.diags(r.normal(size=n)); Z = r.normal(size=(n, 20)); print(excess(M, Z)[0], int((np.linalg.eigvalsh(M.toarray() + Z @ Z.T) < 0).sum()))
