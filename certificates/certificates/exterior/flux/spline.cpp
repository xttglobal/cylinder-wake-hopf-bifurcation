// Long-double interval evaluation of 1-D B-spline derivatives on the
// original knot sequence. No finite difference at sampled points.
#include <cmath>
#include <cfloat>
#include <cassert>
#include <algorithm>
// Floating-point guard. fpg_main() or fpg_start() clears the status flags;
// fpg_check() rejects the run, exit status 70, if invalid, overflow or division
// by zero was raised since. Call it after the accepted values have been computed
// (printed, compared or passed to FPG_USE) and before the verdict. Buffered output
// is discarded on rejection. The max and min below take precedence over std::max
// and std::min for floating arguments and reject a NaN.
#ifndef FPG_GUARD
#define FPG_GUARD
#include <cfenv>
#include <cstdio>
#include <cstdlib>
[[noreturn]] static void fpg_fail(const char*w){fprintf(stderr,"FLOATING-POINT GUARD: %s\n",w);fflush(stderr);_Exit(70);}
static inline void fpg_start(){if(feclearexcept(FE_ALL_EXCEPT))fpg_fail("flags not cleared");}
static inline void fpg_main(){static char buf[1<<22];if(setvbuf(stdout,buf,_IOFBF,sizeof buf))fpg_fail("no buffer");fpg_start();}
static inline void fpg_check(){int f=fetestexcept(FE_INVALID|FE_OVERFLOW|FE_DIVBYZERO);if(f)fpg_fail(f&FE_INVALID?"invalid operation":f&FE_OVERFLOW?"overflow":"division by zero");}
#define FPG_USE(x) __asm__ __volatile__("" : : "m"(x) : "memory")
static inline double max(double a,double b){if(a!=a||b!=b)fpg_fail("NaN in max");return a<b?b:a;}
static inline double min(double a,double b){if(a!=a||b!=b)fpg_fail("NaN in min");return b<a?b:a;}
static inline long double max(long double a,long double b){if(a!=a||b!=b)fpg_fail("NaN in max");return a<b?b:a;}
static inline long double min(long double a,long double b){if(a!=a||b!=b)fpg_fail("NaN in min");return b<a?b:a;}
#endif
using L=long double;
static_assert(LDBL_MANT_DIG>=64);
struct C{
    L x,r;
    C(L v=0,L e=0):x(v),r(e){}
};
C rounded(L v,L r){return {v,(r+0x1p-63L*fabsl(v)+1e-300L)*(1+1e-16L)};}
C operator+(C a,C b){return rounded(a.x+b.x,a.r+b.r);}
C operator-(C a,C b){return rounded(a.x-b.x,a.r+b.r);}
C operator*(C a,C b){return rounded(a.x*b.x,fabsl(a.x)*b.r+(fabsl(b.x)+b.r)*a.r);}
C rec(C v){assert(v.x>v.r);return rounded(1/v.x,v.r/(v.x*(v.x-v.r)));}
extern "C" void spline(int n,int num,int nd,const double* K,const L* A,const L* x,const double* err,L* m,double* r){
    constexpr int d=12;
    assert(n>12&&n<512&&nd>0&&nd<=12);
    fpg_start();
    C a[12][512],inv[13][512];
    for(int j=0;j<n;j++)a[0][j]=C(A[j]);
    for(int p=1;p<=12;p++)for(int i=0;i<n+d+1-p;i++)
        if(K[i+p]>K[i])inv[p][i]=rec(C(K[i+p])-C(K[i]));
    for(int k=1;k<nd;k++)for(int j=k;j<n;j++)
        a[k][j]=(a[k-1][j]-a[k-1][j-1])*C(13-k)*inv[13-k][j];
    for(int i=0;i<num;i++){
        C y(x[i],err[i]);
        int h=std::upper_bound(K,K+n+d+1,x[i])-K-1;
        assert(h>=d&&h<n&&x[i]-K[h]>err[i]*1.001L&&K[h+1]-x[i]>err[i]*1.001L);
        C p[13];p[0]=1;
        // At degree p only basis functions h-p,...,h are active.
        for(int b=0;b<=12;b++){
            if(b){
                C u;
                for(int j=0;j<b;j++){
                    int l=h-b+1+j;
                    C f=p[j]*inv[b][l];
                    p[j]=u+(C(K[l+b])-y)*f;
                    u=(y-C(K[l]))*f;
                }
                p[b]=u;
            }
            int k=12-b;
            if(k<nd){
                C v;
                for(int j=0;j<=b;j++)v=v+p[j]*a[k][h-b+j];
                m[k*num+i]=v.x;r[k*num+i]=double(v.r)*(1+1e-13);
            }
        }
    }
    fpg_check();
}
