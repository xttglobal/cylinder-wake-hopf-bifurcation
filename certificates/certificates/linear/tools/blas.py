# ctypes interface to ILP64 OpenBLAS. Matrix dimensions and strides use signed 64-bit integers.
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import ctypes as C, numpy as np
_l = C.CDLL('/usr/lib/libopenblas64_.so'); _l.openblas_set_num_threads(C.c_int(1)); _i, _p, _d, _e = C.c_int64, C.c_void_p, C.c_double, C.c_int
def gemm(a, b, ta=False, tb=False):
    a, b = np.ascontiguousarray(a, dtype=float), np.ascontiguousarray(b, dtype=float); m, k = a.shape[::-1] if ta else a.shape; k2, n = b.shape[::-1] if tb else b.shape; assert k == k2; o = np.zeros((m, n))
    if m * n * k: _l.cblas_dgemm(_e(101), _e(112 if ta else 111), _e(112 if tb else 111), _i(m), _i(n), _i(k), _d(1), a.ctypes.data_as(_p), _i(a.shape[1]), b.ctypes.data_as(_p), _i(b.shape[1]), _d(0), o.ctypes.data_as(_p), _i(n))
    return o
def gram(a):
    """a^T a"""
    a = np.ascontiguousarray(a, dtype=float); m, n = a.shape; o = np.zeros((n, n))
    if m * n: _l.cblas_dsyrk(_e(101), _e(121), _e(112), _i(n), _i(m), _d(1), a.ctypes.data_as(_p), _i(n), _d(0), o.ctypes.data_as(_p), _i(n))
    return np.triu(o) + np.triu(o, 1).T
