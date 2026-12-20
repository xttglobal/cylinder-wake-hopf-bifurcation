// products of ball matrices: midpoints in x87 extended precision, radii in double (inflated).  gcc -O3 -shared -fPIC -o ball.so ball.c
#include <stdlib.h>
#include <math.h>
#include <fenv.h>
#include <float.h>
#include <assert.h>
#if LDBL_MANT_DIG != 64 || LDBL_MIN_EXP != -16381 || DBL_MANT_DIG != 53
#error needs extended precision and binary64
#endif
void environment(void) {
  volatile long double one = 1, a = 0x1p-63L;
  volatile double b = 0x1p-1022;
  assert(fegetround() == FE_TONEAREST && (one+a)-one == a && b*0.5 > 0);
}
/* Floating-point guard. fpg_start() clears the status flags; fpg_check() rejects
   the run, exit status 70, if invalid, overflow or division by zero was raised
   since. Call it after the accepted values have been stored or passed to FPG_USE.
   fpg_fmaxl and fpg_fminl replace fmaxl and fminl and reject a NaN. */
#ifndef FPG_GUARD
#define FPG_GUARD
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>
static void fpg_fail(const char*w){fprintf(stderr,"FLOATING-POINT GUARD: %s\n",w);fflush(stderr);_Exit(70);}
static inline void fpg_start(void){if(feclearexcept(FE_ALL_EXCEPT))fpg_fail("flags not cleared");}
static inline void fpg_check(void){int f=fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO);if(f)fpg_fail(f&FE_INVALID?"invalid operation":f&FE_OVERFLOW?"overflow":"division by zero");}
#define FPG_USE(x) __asm__ __volatile__("" : : "m"(x) : "memory")
static inline long double fpg_fmaxl(long double a,long double b){if(a!=a||b!=b)fpg_fail("NaN in max");return a<b?b:a;}
static inline long double fpg_fminl(long double a,long double b){if(a!=a||b!=b)fpg_fail("NaN in min");return b<a?b:a;}
static inline double fpg_fmax(double a,double b){if(a!=a||b!=b)fpg_fail("NaN in max");return a<b?b:a;}
static inline double fpg_fmin(double a,double b){if(a!=a||b!=b)fpg_fail("NaN in min");return b<a?b:a;}
#endif
typedef long double L;
#define U 1.0842021724855045e-19   /* 2^-63 */
// C = A B, nb matrices, A n x k, B k x m (row major; stride 0 = the same matrix for all); radii may be NULL; sym: B = A^T, only j >= i computed and mirrored
void gemmb(long nb, long n, long k, long m, const L *A, const double *Ar, long sa, const L *B, const double *Br, long sb, L *C, double *Cr, int sym) {
  assert(0 <= k && k <= 8192);
  fpg_start();
  L *T = aligned_alloc(64, ((m * k + 4) * sizeof(L) + 63) / 64 * 64); double *P = aligned_alloc(64, ((m * k + 8) * 8 + 63) / 64 * 64), *Q = aligned_alloc(64, ((m * k + 8) * 8 + 63) / 64 * 64), *row = aligned_alloc(64, ((m + 8) * 8 + 63) / 64 * 64); double g = (k + 3) * U, SL = 1 + 1e-11;
  assert(T && P && Q && row);
  for (long b = 0; b < nb; b++, A += sa, B += sb, C += n * m, Cr += n * m) {
    if (Ar && b) Ar += sa; if (Br && b) Br += sb;
    if (!b || sb) for (long i = 0; i < k; i++) for (long j = 0; j < m; j++) { L v = B[i * m + j]; double a = (fabs((double)v)+1e-300) * (1 + 1e-15), r = Br ? Br[i * m + j] : 0; T[j * k + i] = v; P[i * m + j] = r + g * a + 1e-300; Q[i * m + j] = a + r; }
    for (long i = 0; i < n; i++) { const L *a = A + i * k; long j = sym ? i : 0;
      for (; j + 4 <= m; j += 4) { const L *t0 = T + j * k, *t1 = t0 + k, *t2 = t1 + k, *t3 = t2 + k; L s0 = 0, s1 = 0, s2 = 0, s3 = 0; for (long q = 0; q < k; q++) { L x = a[q]; s0 += x * t0[q]; s1 += x * t1[q]; s2 += x * t2[q]; s3 += x * t3[q]; } L *c = C + i * m + j; c[0] = s0; c[1] = s1; c[2] = s2; c[3] = s3; }
      for (; j < m; j++) { const L *t = T + j * k; L s = 0; for (long q = 0; q < k; q++) s += a[q] * t[q]; C[i * m + j] = s; }
      long j0 = sym ? i : 0; for (j = j0; j < m; j++) row[j] = 1e-280;
      for (long q = 0; q < k; q++) { double x = (fabs((double)a[q])+1e-300) * (1 + 1e-15), y = Ar ? Ar[i * k + q] : 0; const double *p = P + q * m, *z = Q + q * m; if (y) for (j = j0; j < m; j++) row[j] += x * p[j] + y * z[j]; else if (x) for (j = j0; j < m; j++) row[j] += x * p[j]; }
      for (j = j0; j < m; j++) Cr[i * m + j] = row[j] * SL; }
    if (sym) for (long i = 0; i < n; i++) for (long j = 0; j < i; j++) { C[i * m + j] = C[j * m + i]; Cr[i * m + j] = Cr[j * m + i]; } }
  free(T); free(P); free(Q); free(row); fpg_check(); }
