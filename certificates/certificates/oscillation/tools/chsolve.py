# Blocked CHOLMOD solve for a cvxopt factor.  cvxopt.cholmod.solve loops over the columns of the right side (one pass over the
# factor per column, and 32-bit offsets); cholmod_l_solve on a dense block does all columns in one supernodal pass (BLAS 3).
if not __debug__: raise RuntimeError("Replay requires assertions enabled")
import ctypes as C, numpy as np
class Dense(C.Structure): _fields_ = [('nrow', C.c_size_t), ('ncol', C.c_size_t), ('nzmax', C.c_size_t), ('d', C.c_size_t), ('x', C.c_void_p), ('z', C.c_void_p), ('xtype', C.c_int), ('dtype', C.c_int)]
_lib = _com = None
def _init():
    global _lib, _com
    import cvxopt.cholmod
    path = next(l.split()[-1] for l in open('/proc/self/maps') if 'libcholmod' in l)
    _lib = C.CDLL(path); _com = C.create_string_buffer(1 << 20); _lib.cholmod_l_start(_com)
    _lib.cholmod_l_solve.restype = C.POINTER(Dense); _lib.cholmod_l_solve.argtypes = [C.c_int, C.c_void_p, C.POINTER(Dense), C.c_void_p]
    _lib.cholmod_l_free_dense.argtypes = [C.POINTER(C.POINTER(Dense)), C.c_void_p]
def _factor(F):
    g = C.pythonapi; g.PyCapsule_GetName.restype = C.c_char_p; g.PyCapsule_GetName.argtypes = [C.py_object]
    g.PyCapsule_GetPointer.restype = C.c_void_p; g.PyCapsule_GetPointer.argtypes = [C.py_object, C.c_char_p]
    return g.PyCapsule_GetPointer(F, g.PyCapsule_GetName(F))
def solve(F, R, block=2 * 10**9):
    """F^-1 R in place (R: (n, m) float64 or complex128), A x = b with the permutation, in column blocks of about `block` bytes"""
    if _lib is None: _init()
    L = _factor(F); n = R.shape[0]; cx = R.dtype == complex; k = max(1, block // (R.itemsize * max(1, n)))
    for i in range(0, R.shape[1], k):
        B = np.asfortranarray(R[:, i:i + k]); m = B.shape[1]
        D = Dense(n, m, n * m, n, B.ctypes.data, None, 2 if cx else 1, 0); X = _lib.cholmod_l_solve(0, L, C.byref(D), _com)
        if not X: raise RuntimeError('cholmod_l_solve failed, status %d' % C.cast(_com, C.POINTER(C.c_int))[0])
        x = np.ctypeslib.as_array(C.cast(X.contents.x, C.POINTER(C.c_double)), (m * n * (2 if cx else 1),))
        R[:, i:i + k] = (x.view(complex) if cx else x).reshape(m, n).T; _lib.cholmod_l_free_dense(C.byref(X), _com)
    return R
