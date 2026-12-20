# ctypes interface to ILP64 OpenBLAS. Matrix dimensions and strides use signed 64-bit integers.
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import os, glob, ctypes as C, numpy as np
_i = C.c_int64; _p = C.c_void_p
class _L:
    """OpenBLAS with ordinary symbols or SciPy ILP64 symbols."""
    def __init__(s):
        if os.path.exists('/usr/lib/libopenblas64_.so'): s.l, s.f = C.CDLL('/usr/lib/libopenblas64_.so'), '%s'
        else: g = glob.glob(os.path.join(os.path.dirname(np.__file__),'../numpy.libs/libscipy_openblas64_*.so')); s.l, s.f = C.CDLL(g[0]), 'scipy_%s64_'
    def __getattr__(s, n): return getattr(s.l, s.f % n)
_l = _L()
def threads(n): _l.openblas_set_num_threads(C.c_int(n))
threads(int(os.environ.get('OMP_NUM_THREADS') or os.environ.get('OPENBLAS_NUM_THREADS') or 1))     # never all cores by default
def _c(a): return np.ascontiguousarray(a, dtype=np.complex128)
def gemm(a, b, ca=False, cb=False, alpha=1., beta=0., out=None):
    """alpha op(a) op(b) + beta out, row major; op = conjugate transpose if ca / cb"""
    a, b = _c(a), _c(b); m, k = a.shape[::-1] if ca else a.shape; k2, n = b.shape[::-1] if cb else b.shape; assert k == k2
    if out is None: out = np.zeros((m, n), complex); beta = 0.
    assert out.flags.c_contiguous and out.shape == (m, n); al, be = np.array([alpha], complex), np.array([beta], complex)
    _l.cblas_zgemm(C.c_int(101), C.c_int(113 if ca else 111), C.c_int(113 if cb else 111), _i(m), _i(n), _i(k), al.ctypes.data_as(_p), a.ctypes.data_as(_p), _i(a.shape[1]),
                   b.ctypes.data_as(_p), _i(b.shape[1]), be.ctypes.data_as(_p), out.ctypes.data_as(_p), _i(n)); return out
def chol(a):
    """lower Cholesky factor (row major) of a Hermitian matrix"""
    a = np.array(a, dtype=np.complex128, order='C'); n = a.shape[0]; r = _l.LAPACKE_zpotrf(C.c_int(101), C.c_char(b'L'), _i(n), a.ctypes.data_as(_p), _i(n))
    if r: raise np.linalg.LinAlgError('zpotrf %d' % r)
    return np.tril(a)
def trsm(l, b, ct=False):
    """solve l x = b, or l^* x = b if ct, for lower triangular l"""
    b = np.array(b, dtype=np.complex128, order='C'); one = np.array([1.], complex)
    _l.cblas_ztrsm(C.c_int(101), C.c_int(141), C.c_int(122), C.c_int(113 if ct else 111), C.c_int(131), _i(b.shape[0]), _i(b.shape[1]), one.ctypes.data_as(_p),
                   _c(l).ctypes.data_as(_p), _i(l.shape[0]), b.ctypes.data_as(_p), _i(b.shape[1])); return b
def qr(a):
    """triangular factor of a real matrix given in Fortran order (destroyed)"""
    assert a.flags.f_contiguous and a.dtype == np.float64; m, n = a.shape; k = min(m, n); tau = np.empty(k); r = _l.LAPACKE_dgeqrf(C.c_int(102), _i(m), _i(n), a.ctypes.data_as(_p), _i(m), tau.ctypes.data_as(_p)); assert r == 0; return np.triu(a[:k])
if __name__ == '__main__':
    import time; threads(1); r = np.random.default_rng(0); a = r.random((1500, 1500)) + 1j * r.random((1500, 1500)); t = time.time(); h = gemm(a, a, cb=True); print('gemm %.2f s' % (time.time() - t))
    l = chol(h + 1e3 * np.eye(1500)); x = trsm(l, trsm(l, a), True); print('err', abs(gemm(h, x) + 1e3 * x - a).max())
