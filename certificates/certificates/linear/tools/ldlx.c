// Certified inertia bound of a sparse symmetric matrix: L D L^T without pivoting in x87 long double (u = 2^-64), in CHOLMOD's AMD order where CHOLMOD is installed, else in an order given by the caller.
// M is given by its upper triangle (CSC, double entries, taken as exact) and a vector dl >= 0 (double): the matrix bounded is M_low = M - diag(dl).
// With S = diag(2^-e_i) (exact) and a shift sh >= 0 (scaled units) the program factors X = S M S off the diagonal, X_ii = down(down(s_i^2 m_ii - s_i^2 dl_i) - sh_i).
// Computed factors satisfy L D L^T = X + E, |E| <= gamma(c_i+4) |L||D||L^T| row by row (c_i = nonzeros in row i of L, unit diagonal included); r_i bounds the row sums
// of |L||D||L^T| from above (upward rounding), need_i = gamma(c_i+4) r_i (upward). If sh_i >= need_i for all i then S M_low S - L D L^T = diag(S M_low S - X) - E >= diag(sh) - E >= 0
// (Gershgorin), hence neg(M_low) <= neg(D).          gcc -O2 -shared -fPIC -o libldlx.so ldlx.c -I/usr/include/suitesparse -lcholmod -lm
#ifdef HAVE_CHOLMOD
#include <cholmod.h>
#endif
#include <fenv.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#pragma STDC FENV_ACCESS ON
typedef long double R;

#ifdef HAVE_CHOLMOD
int64_t ldlx_perm(int64_t n, int64_t *p, int64_t *i, double *x, int64_t *perm) {   // AMD order (CHOLMOD simplicial analyze, postordered)
  cholmod_common c; cholmod_l_start(&c); c.supernodal = CHOLMOD_SIMPLICIAL; c.nmethods = 0; c.postorder = 1; c.print = 0;
  cholmod_sparse A = {0}; A.nrow = A.ncol = n; A.nzmax = p[n]; A.p = p; A.i = i; A.x = x; A.stype = 1; A.itype = CHOLMOD_LONG; A.xtype = CHOLMOD_REAL; A.dtype = CHOLMOD_DOUBLE; A.sorted = 1; A.packed = 1;
  cholmod_factor *L = cholmod_l_analyze(&A, &c); if (!L) return -1; int64_t *P = L->Perm, k, lnz = (int64_t)c.lnz; for (k = 0; k < n; k++) perm[k] = P[k];
  cholmod_l_free_factor(&L, &c); cholmod_l_finish(&c); return lnz; }
#else
int64_t ldlx_perm(int64_t n, int64_t *p, int64_t *i, double *x, int64_t *perm) { return -1; }   // no CHOLMOD: the caller orders (ldlx.py nd)
#endif

static R gam(int64_t m) { R u = 0x1p-64L, a = m * u; return a / (1 - 2 * a); }   // called with rounding upward; up(1 - 2a) <= 1 - a (a >= u), so this bounds gamma_m = a/(1 - a)

// returns: 0 on success, k+1 if pivot k is exactly 0, -1 on allocation failure.  out[0] = neg(D), out[1] = nnz(L), out[2] = max c_i; dout[0] = min |D|, dout[1] = max need_i, dout[2] = max r_i
int ldlx(int64_t n, int64_t *p, int64_t *ix, double *x, double *dl, double *sh, int64_t *perm, double *need, int64_t *out, double *dout) {
  int64_t *pinv = malloc(8 * n), *Cp = calloc(n + 1, 8), *par = malloc(8 * n), *flag = malloc(8 * n), *lnz = calloc(n, 8), *Lp = malloc(8 * (n + 1)), *pat = malloc(8 * n), *cnt = calloc(n, 8), k, q;
  int *ex = malloc(4 * n); R *D = malloc(sizeof(R) * n), *Y = calloc(n, sizeof(R));
  if (!pinv || !Cp || !par || !flag || !lnz || !Lp || !pat || !cnt || !ex || !D || !Y) return -1;
  for (k = 0; k < n; k++) pinv[perm[k]] = k;
  for (k = 0; k < n; k++) { int e = 0; for (q = p[k]; q < p[k + 1]; q++) if (ix[q] == k && x[q] != 0) e = ilogb(fabs(x[q])) / 2; ex[k] = e; }
  for (k = 0; k < n; k++) for (q = p[k]; q < p[k + 1]; q++) { int64_t a = pinv[ix[q]], b = pinv[k]; Cp[(a > b ? a : b) + 1]++; }
  for (k = 0; k < n; k++) Cp[k + 1] += Cp[k];
  int64_t nc = Cp[n], *Ci = malloc(8 * nc), *w = malloc(8 * n); R *Cx = malloc(sizeof(R) * nc); if (!Ci || !w || !Cx) return -1;
  for (k = 0; k < n; k++) w[k] = Cp[k];
  fesetround(FE_DOWNWARD);                                      // the diagonal: down(down(s^2 m - s^2 dl) - sh); off the diagonal the scaling is exact
  for (k = 0; k < n; k++) for (q = p[k]; q < p[k + 1]; q++) {
    int64_t i0 = ix[q], a = pinv[i0], b = pinv[k], cc = a > b ? a : b, r = a > b ? b : a, t = w[cc]++; Ci[t] = r;
    R v = ldexpl((R)x[q], -ex[i0] - ex[k]);
    if (i0 == k) { v = v - ldexpl((R)(dl ? dl[k] : 0), -2 * ex[k]); v = v - (R)(sh ? sh[k] : 0); }
    Cx[t] = v; }
  fesetround(FE_TONEAREST);
  for (k = 0; k < n; k++) { par[k] = -1; flag[k] = k; lnz[k] = 0;                 // elimination tree and column counts (T. Davis, LDL)
    for (q = Cp[k]; q < Cp[k + 1]; q++) { int64_t i = Ci[q]; if (i < k) for (; flag[i] != k; i = par[i]) { if (par[i] == -1) par[i] = k; lnz[i]++; flag[i] = k; } } }
  Lp[0] = 0; for (k = 0; k < n; k++) Lp[k + 1] = Lp[k] + lnz[k];
  int64_t nl = Lp[n]; int32_t *Li = malloc(4 * (nl ? nl : 1)); R *Lx = malloc(sizeof(R) * (nl ? nl : 1)); if (!Li || !Lx) return -1;
  int ret = 0;
  for (k = 0; k < n; k++) {                                                        // up-looking numeric factorisation, row k of L
    int64_t top = n; Y[k] = 0; flag[k] = k; lnz[k] = 0;
    for (q = Cp[k]; q < Cp[k + 1]; q++) { int64_t i = Ci[q], len = 0; Y[i] += Cx[q]; for (; flag[i] != k; i = par[i]) { pat[len++] = i; flag[i] = k; } while (len > 0) pat[--top] = pat[--len]; }
    R d = Y[k]; Y[k] = 0;
    for (; top < n; top++) { int64_t i = pat[top], p2 = Lp[i] + lnz[i]; R yi = Y[i]; Y[i] = 0;
      for (q = Lp[i]; q < p2; q++) Y[Li[q]] -= Lx[q] * yi;
      R l = yi / D[i]; d -= l * yi; Li[q] = (int32_t)k; Lx[q] = l; lnz[i]++; }
    D[k] = d; if (d == 0 && !ret) ret = (int)(k + 1); }
  free(Ci); free(Cx); free(Y); free(w);
  fesetround(FE_UPWARD);                                                           // r = |L| (|D| (|L^T| 1)), c_i, need_i, all rounded up
  R *rr = calloc(n, sizeof(R)); int64_t neg = 0, cmax = 0; R dmin = INFINITY, nmax = 0, rmax = 0;
  for (k = 0; k < n; k++) cnt[k] = 1;
  for (k = 0; k < n; k++) { R t = 1; for (q = Lp[k]; q < Lp[k + 1]; q++) { t += fabsl(Lx[q]); cnt[Li[q]]++; } t *= fabsl(D[k]); rr[k] += t; for (q = Lp[k]; q < Lp[k + 1]; q++) rr[Li[q]] += fabsl(Lx[q]) * t;
    neg += D[k] < 0; if (fabsl(D[k]) < dmin) dmin = fabsl(D[k]); }
  for (k = 0; k < n; k++) { R v = gam(cnt[k] + 4) * rr[k]; int64_t o = perm[k]; need[o] = (double)v; if (cnt[k] > cmax) cmax = cnt[k]; if (v > nmax) nmax = v; if (rr[k] > rmax) rmax = rr[k]; }
  fesetround(FE_TONEAREST);
  out[0] = neg; out[1] = nl; out[2] = cmax; dout[0] = (double)dmin; dout[1] = (double)nmax; dout[2] = (double)rmax;
  free(rr); free(Li); free(Lx); free(D); free(pinv); free(Cp); free(par); free(flag); free(lnz); free(Lp); free(pat); free(cnt); free(ex); return ret; }
