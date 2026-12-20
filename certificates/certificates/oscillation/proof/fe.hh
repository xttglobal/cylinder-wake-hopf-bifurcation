// Binary64 interval arithmetic. The caller establishes upward rounding.
#pragma once
#include <cmath>
#include <cfenv>
#include <cassert>
#include <algorithm>
#include <array>
#include <limits>
#include <immintrin.h>
using std::max; using std::min; using std::abs; using std::fma;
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
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
struct Round {
    fenv_t saved;
    Round(){
        assert(!feholdexcept(&saved));
        assert(!fesetround(FE_UPWARD));
        assert((_mm_getcsr() & (0x8040|_MM_ROUND_MASK))==_MM_ROUND_UP);
        volatile double u=1.,e=0x1p-54;
        assert(u+e>1. && -u-e==-1. && std::sqrt(2*u)>0x1.6a09e667f3bccp+0);
    }
    ~Round(){
        fpg_check();
        assert(!fesetenv(&saved));
    }
};
struct I {
    double l,h; // [-l,h]
    I()=default;
    I(double a):l(-a),h(a){}
    I(double l,double h):l(l),h(h){}
    double mag()const{return max(l,h);}
    double low()const{return max(0.,-min(l,h));}
    I operator-()const{return {h,l};}
    I operator+(I b)const{return {l+b.l,h+b.h};}
    I operator-(I b)const{return {l+b.h,h+b.l};}
    void operator+=(I b){*this=*this+b;}
    I operator*(I b)const{
        // For x=a or -c, max x*y uses y=b.h or -b.l.
        auto top=[](double a,double c,I b){
            return max(a*(a>=0?b.h:-b.l),c*(c>=0?b.l:-b.h));
        };
        return {top(l,h,b),top(h,l,b)};
    }
    I operator*(double a)const{return a>=0?I(l*a,h*a):I(h*(-a),l*(-a));}
    I sq()const{return {fma(-low(),low(),0.),mag()*mag()};}
};
I operator*(double a,I b){return b*a;}
struct C {
    I x,y;
    C()=default;
    C(I x,I y):x(x),y(y){}
    C operator+(C z)const{return {x+z.x,y+z.y};}
    C operator-(C z)const{return {x-z.x,y-z.y};}
    C operator-()const{return {-x,-y};}
    C operator*(C z)const{return {x*z.x-y*z.y,x*z.y+y*z.x};}
    C operator*(I z)const{return {x*z,y*z};}
    C operator*(double a)const{return {x*a,y*a};}
    void operator+=(C b){*this=*this+b;}
    C conj()const{return {x,-y};}
    I norm()const{return x.sq()+y.sq();}
    double n2()const{return fma(x.mag(),x.mag(),y.mag()*y.mag());}
};
struct Complex {double x,y; operator C()const{return {I(x),I(y)};}};
struct Ball {double m,r;};
inline Ball enclose(I a){
    double m=(a.h-a.l)*.5;
    return {m,max(a.h-m,a.l+m)};
}
// For each fixed radial row and derivative form all angular samples.
// A dot product accumulates two signed centre products and one radius.
template<int N> struct Row {
    double m[N],r[N];
};
template<int S,int N> struct Tab {
    Row<N> a[3][S];
};
template<int N> struct Dot {
    double h[N],l[N],r[N];
    void add(double a,double b,const Row<N>& v){
        double u=abs(a)+b;
        #pragma omp simd
        for(int j=0;j<N;j++){
            h[j]=fma(a,v.m[j],h[j]); l[j]=fma(-a,v.m[j],l[j]);
            r[j]=fma(u,v.r[j],fma(b,abs(v.m[j]),r[j]));
        }
    }
    void save(Row<N>& v){
        #pragma omp simd
        for(int j=0;j<N;j++){
            double m=(h[j]-l[j])*.5;
            v.m[j]=m; v.r[j]=max(h[j]-m,l[j]+m)+r[j];
        }
    }
};
template<int S,int N>
struct Poly {
    const Tab<S,N>& x;
    Row<N> r[3][S][2];
    Poly(const Tab<S,N>& x,const Tab<S,N>& t,const C* a,int nd=3):x(x){
        for(int i=0;i<S;i++) for(int d=0;d<nd;d++){
            Dot<N> u[2]{};
            for(int j=0;j<S;j++){
                C z=a[i*S+j];
                Ball p=enclose(z.x),q=enclose(z.y);
                u[0].add(p.m,p.r,t.a[d][j]); u[1].add(q.m,q.r,t.a[d][j]);
            }
            for(int k=0;k<2;k++)u[k].save(r[d][i][k]);
        }
    }
    void diff(int dx,int dt,C* v)const{
        for(int i=0;i<N;i++){
            Dot<N> u[2]{};
            for(int j=0;j<S;j++){
                auto& a=x.a[dx][j];
                for(int k=0;k<2;k++)u[k].add(a.m[i],a.r[i],r[dt][j][k]);
            }
            for(int j=0;j<N;j++){
                auto get=[&](int k){return I(u[k].l[j]+u[k].r[j],u[k].h[j]+u[k].r[j]);};
                v[i*N+j]=C(get(0),get(1));
            }
        }
    }
};
template<int N> struct Deriv {
    C x[N*N],t[N*N],xx[N*N],tt[N*N],xt[N*N];
    template<int S> void set(const Tab<S,N>& a,const Tab<S,N>& b,const C* v,int n){
        Poly<S,N> p(a,b,v,n==1?2:3);
        p.diff(1,0,x); p.diff(0,1,t);
        if(n>1){p.diff(2,0,xx);p.diff(0,2,tt);}
        if(n>2)p.diff(1,1,xt);
    }
    C lap(int j)const{return xx[j]+tt[j];}
    C e(int j)const{return (xt[j]-t[j])*2.;}
    C g(int j)const{return tt[j]-xx[j]+x[j]*2.;}
    double f2(int j,bool adj)const{
        return adj?e(j).n2()+g(j).n2():x[j].n2()+t[j].n2();
    }
};
// Upper bound for exact square from quadrature on a cell.
const double qfactor=0x1.00000000011a0p+0; // 1+4512*2^-52 > 1+1e-12
static_assert(4512LL*1000000000000LL>(1LL<<52));
