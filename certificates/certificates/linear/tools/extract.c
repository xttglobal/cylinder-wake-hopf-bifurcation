// Restrict a union of x87 spline spans to Bernstein form by the polar
// (multiaffine) de Boor algorithm. The interval [a,b] is inside a single
// span [K[j],K[j+1]]. Binary64 knots and abscissae are exact.
// Each active coefficient is used along convex paths of length p.
// Two subtractions and division for a nonnegative weight, multiplication,
// then addition give under 6*p*2^-64 times max |active coefficient| plus an absolute floor
// in absolute error. The caller uses 10*(p+1)*2^-64 and verifies the
// size range. No fast math or contraction assumptions.
#include <float.h>
#include <math.h>
#include <stdint.h>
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
typedef long double R;
#if LDBL_MANT_DIG != 64
#error requires an x87 extended precision long double
#endif
int restrict1(int p, int n, int N, const int64_t *span, const double *K,
              const double *x, const R *c, R *out, double *scale) {
    fpg_start();
    if (p < 1 || p > 16) return 1;
    for (int q=0; q<n; ++q) {
        int j=span[q];
        R a=x[q], b=x[q+1], A[17][17], B[17][17], C[17][17], D[17][17], m=0;
        if (j<p || j>=N || K[j]>a || K[j+1]<b || !(a<b)) return 2;
        for (int k=0; k<=p; ++k) m=fpg_fmaxl(m,fabsl(c[j-p+k]));
        scale[q]=(double)m;
        for (int r=1; r<=p; ++r) for (int k=r; k<=p; ++k) {
            int i=j-p+k;
            R lo=K[i], hi=K[i+p-r+1], h=hi-lo;
            if (!(h>0)) return 3;
            A[r][k]=(hi-a)/h; B[r][k]=(a-lo)/h;
            C[r][k]=(hi-b)/h; D[r][k]=(b-lo)/h;
        }
        for (int h=0; h<=p; ++h) {
            R d[17];
            for (int k=0; k<=p; ++k) d[k]=c[j-p+k];
            for (int r=1; r<=p; ++r) {
                const R *u=r<=p-h ? A[r] : C[r], *v=r<=p-h ? B[r] : D[r];
                for (int k=p; k>=r; --k) d[k]=u[k]*d[k-1]+v[k]*d[k];
            }
            *out++=d[p];
        }
    }
    fpg_check();
    return 0;
}
