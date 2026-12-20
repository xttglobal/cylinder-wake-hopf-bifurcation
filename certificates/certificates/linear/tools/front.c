// Multifrontal lower form, comparison in Section 10. Long double throughout.
// At each step the exact rank-one matrix used in the proof is y y^T / d
// with y the computed pivot row (including the deliberately lowered d).
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if LDBL_MANT_DIG != 64
#error needs 64-bit mantissa
#endif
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
typedef int32_t I;

static inline int64_t start(I n,I i) {return (int64_t)i*(2*n-i+1)/2;}
static inline int64_t pos(I n,I i,I j) {
  return i<=j ? start(n,i)+j-i : start(n,j)+i-j;
}
// One leaf, possibly with repeated indices, or two injective child maps.
// Inputs and output use the packed upper triangle, one row after another.
static void add(I n,R *S,I m,const I *ip,const R *A) {
  int64_t z=0;
  for (I i=0;i<m;i++) for (I j=i;j<m;j++) {
    R a=A[z++]; if (i!=j && ip[i]==ip[j]) a*=2;
    S[pos(n,ip[i],ip[j])]+=a;
  }
}
int partial(I n,I k,I m,I r,const I *ip,const R *A,const double *rad,
            const R *B,R *out,double *stats) {
  if (!(0<=k && k<=n && n<=16000 && m>=0 && r>=0)) return -1;
  fpg_start();
  int64_t size=start(n,n);
  R *S=calloc(size,sizeof(R)), *w=malloc(n*sizeof(R)), *err=calloc(n,sizeof(R));
  if (!S || !w || !err) {free(S);free(w);free(err);return -2;}
  add(n,S,m,ip,A);
  if (r) add(n,S,r,ip+m,B);
  int ret=0,neg=0;
  R maxchange=0,mindiag=1e300L;
  for (I i=0;i<n;i++) {
    R d=fabsl(S[start(n,i)]);
    if (!isfinite(d) || d>1e100L) {ret=-3;goto end;}
    // Any positive weights give the weighted diagonal dominance test.
    w[i]=1/sqrtl(fpg_fmaxl(1e-80L,d));
    if (!(1e-51L <= w[i] && w[i] <= 1e41L)) {ret=-6;goto end;}
  }
  if (rad) {
    // At most four terms per entry on identifying coincident DOFs.
    int64_t z=0;
    for (I i=0;i<m;i++) for (I j=i;j<m;j++) {
      I a=ip[i],b=ip[j];
      R e=(R)rad[z]+0x1p-60L*fabsl(A[z]); z++;
      err[a]+=e*w[b]; if(i!=j) err[b]+=e*w[a];
    }
  }
  // Inflate leaf errors into the accumulator before the common
  // row factor. The conversion includes room for all positive sums.
  if (rad) for (I i=0;i<n;i++)
    err[i]*=1.000000001L/((R)((i<k ? i : k)+6)*0x1p-63L);
  // For two children, each entry takes at most one rounded addition.
  // Its error is included in the coefficient (i+6)*2^-63 below.
  for (I i=0;i<n;i++) {
    R *y=S+start(n,i);
    R norm=0;
    if (i>=k) {
      // Accumulate off-diagonal entries of the surviving triangle
      // in the two relevant row sums, only once for each entry.
      for (I j=i+1;j<n;j++) {
        R a=fabsl(y[j-i]); norm+=a*w[j]; err[j]+=a*w[i];
      }
    } else {
      for (I j=i+1;j<n;j++) norm+=fabsl(y[j-i])*w[j];
    }
    // In err, the leaf radii must be charged in full, not times gamma.
    // They have been converted above at initialisation (see leaf block).
    R g=(R)((i<k ? i : k)+6)*0x1p-63L;
    R price=g*((err[i]+norm)/w[i]+fabsl(*y))+1e-280L;
    if (!isfinite(price) || price>1e100L) {ret=-4;goto end;}
    R rel=price*w[i]*w[i]; if(rel>maxchange) maxchange=rel;
    R d=*y-price;
    *y=d;
    if(i>=k)continue;
    if(!isfinite(d) || fabsl(d)<1e-200L || fabsl(d)>1e100L) {ret=-5;goto end;}
    if(fabsl(d)*w[i]*w[i]<mindiag)mindiag=fabsl(d)*w[i]*w[i];
    neg+=d<0;
    // y_j y_h / d on the uneliminated block contributes this weighted
    // absolute row sum, plus |y_j| w_i for the pivot entry itself.
    R factor=norm/fabsl(d)+w[i];
    for(I j=i+1;j<n;j++) {
      R a=y[j-i];
      if(a==0)continue;
      err[j]+=fabsl(a)*factor;
      R l=a/d;
      R *z=S+start(n,j);
      const R *v=y+j-i;
      for(I h=0;h<n-j;h++) z[h]-=l*v[h];
    }
  }
  if(k<n)memcpy(out,S+start(n,k),(size-start(n,k))*sizeof(R));
  stats[0]=(double)maxchange;stats[1]=(double)mindiag;
  FPG_USE(neg);
  fpg_check();
  ret=neg;
end:
  free(S);free(w);free(err);return ret;
}
