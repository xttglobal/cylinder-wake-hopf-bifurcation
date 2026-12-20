// Sparse L D L^T without pivoting (CHOLMOD, simplicial, AMD or METIS) of a symmetric matrix given by its upper triangle in CSC; inertia and solves.
// gcc -O2 -shared -fPIC -o ldl_shim.so ldl.c -I/usr/include/suitesparse -lcholmod
#include <cholmod.h>
#include <stdlib.h>
#include <math.h>
typedef struct { cholmod_common c; cholmod_factor *L; } H;
void *ldl_new(int64_t n, int64_t *p, int64_t *i, double *x, int64_t *info, double *dmin) {
  H *h = malloc(sizeof(H)); cholmod_l_start(&h->c); cholmod_common *c = &h->c; c->supernodal = CHOLMOD_SIMPLICIAL; c->final_ll = 0; c->print = 0; c->nmethods = 0; c->postorder = 1;
  cholmod_sparse A = {0}; A.nrow = A.ncol = n; A.nzmax = p[n]; A.p = p; A.i = i; A.x = x; A.stype = 1; A.itype = CHOLMOD_LONG; A.xtype = CHOLMOD_REAL; A.dtype = CHOLMOD_DOUBLE; A.sorted = 1; A.packed = 1;
  h->L = cholmod_l_analyze(&A, c); cholmod_l_factorize(&A, h->L, c); info[0] = c->status; info[1] = -1; info[2] = h->L->minor; info[3] = (int64_t)c->lnz; *dmin = 1e300;
  if (h->L->xtype == CHOLMOD_REAL && !h->L->is_ll && !h->L->is_super) { int64_t *Lp = h->L->p, k; double *Lx = h->L->x; info[1] = 0; for (k = 0; k < n; k++) { double d = Lx[Lp[k]]; if (!isfinite(d)) info[0] = -99; info[1] += d < 0; if (fabs(d) < *dmin) *dmin = fabs(d); } }
  return h; }
double ldl_growth(void *v, int64_t *mrow) {   // || |L||D||L^T| ||_inf; mrow: largest number of nonzeros in a row of L
  H *h = v; cholmod_factor *F = h->L; int64_t n = F->n, *p = F->p, *i = F->i, *nz = F->nz, k, q; double *x = F->x, *y = calloc(n, 8), m = 0; int64_t *r = calloc(n, 8);
  for (k = 0; k < n; k++) { double t = 1; for (q = p[k] + 1; q < p[k] + nz[k]; q++) t += fabs(x[q]); t *= fabs(x[p[k]]); y[k] += t; for (q = p[k] + 1; q < p[k] + nz[k]; q++) { y[i[q]] += fabs(x[q]) * t; r[i[q]]++; } }
  *mrow = 0; for (k = 0; k < n; k++) { if (y[k] > m) m = y[k]; if (r[k] > *mrow) *mrow = r[k]; } free(y); free(r); return m; }
int ldl_solve(void *v, int64_t n, int64_t m, double *b) {   // column major, in place
  H *h = v; cholmod_dense B = {0}; B.nrow = n; B.ncol = m; B.nzmax = n * m; B.d = n; B.x = b; B.xtype = CHOLMOD_REAL; B.dtype = CHOLMOD_DOUBLE;
  cholmod_dense *X = cholmod_l_solve(CHOLMOD_A, h->L, &B, &h->c); if (!X) return 1; double *x = X->x; for (int64_t k = 0; k < n * m; k++) b[k] = x[k]; cholmod_l_free_dense(&X, &h->c); return 0; }
void ldl_free(void *v) { H *h = v; cholmod_l_free_factor(&h->L, &h->c); cholmod_l_finish(&h->c); free(h); }
