// Elementary functions for far3 and near3. Round to nearest. See elementary.md.
#pragma once
#include <cmath>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <cstdio>
#include <cfenv>
// Floating-point guard for the programs that test the status flags of each
// accepted result themselves. A NaN reaching max or min raises the invalid
// flag, so that the program's own flag test rejects the result. These max and
// min take precedence over std::max and std::min for double arguments.
// FPG_USE(x) makes x computed before the flag test that follows it.
#ifndef FPG_RAISE
#define FPG_RAISE
#include <cfenv>
#include <initializer_list>
#define FPG_USE(x) __asm__ __volatile__("" : : "m"(x) : "memory")
static inline void fpg_nan(double a,double b){if(a!=a||b!=b)std::feraiseexcept(FE_INVALID);}
static inline double max(double a,double b){fpg_nan(a,b);return a<b?b:a;}
static inline double min(double a,double b){fpg_nan(a,b);return b<a?b:a;}
static inline double max(std::initializer_list<double> l){double m=*l.begin();for(double x:l){fpg_nan(m,x);if(m<x)m=x;}return m;}
static inline double min(std::initializer_list<double> l){double m=*l.begin();for(double x:l){fpg_nan(m,x);if(x<m)m=x;}return m;}
#endif

namespace elementary {
constexpr double log2v=0x1.62e42fefa39efp-1;
constexpr double log2h=0x1.62e42fefa0000p-1,log2l=0x1.cf79abc9e3b3ap-40;
constexpr double quadrant[9][2]={
    {0x0p+0,0x0p+0},
    {0x1.921fb54442d18p+0,0x1.1a62633145c07p-54},
    {0x1.921fb54442d18p+1,0x1.1a62633145c07p-53},
    {0x1.2d97c7f3321d2p+2,0x1.a79394c9e8a0ap-53},
    {0x1.921fb54442d18p+2,0x1.1a62633145c07p-52},
    {0x1.f6a7a2955385ep+2,0x1.60fafbfd97309p-52},
    {0x1.2d97c7f3321d2p+3,0x1.a79394c9e8a0ap-52},
    {0x1.5fdbbe9bba775p+3,0x1.ee2c2d963a10cp-52},
    {0x1.921fb54442d18p+3,0x1.1a62633145c07p-51}};
[[noreturn]] inline void domain(const char* fun,double x){
    std::fprintf(stderr,"unsupported argument %s %.17g\n",fun,x);
    std::abort();
}
inline uint64_t bits(double v){uint64_t i;std::memcpy(&i,&v,8);return i;}
inline double value(uint64_t i){double v;std::memcpy(&v,&i,8);return v;}
constexpr uint64_t unit=uint64_t(1)<<52;
inline double split(double x,int& n){
    uint64_t i=bits(x);
    if(!(x>=0x1p-1000 && x<=0x1p1000))domain("log",x);
    n=int(i>>52)-1023;
    double y=value((i&(unit-1))|(1023*unit));
    if(y>1.4142135623730951){++n;y*=.5;}
    return y;
}
template<int n> inline double series(double z){
    if constexpr(n==25)return 1./25;
    else return 1./n+z*series<n+2>(z);
}
inline double atanh2(double x){return 2*x*series<1>(x*x);}
inline double elog(double x){
    int n; double y=split(x,n);
    return n*log2v+atanh2((y-1)/(y+1));
}
inline double elog1p(double x){
    if(!(x>=0))domain("log1p",x);
    if(x<0x1p-40)return x-x*x/2;
    if(x<=.5)return atanh2(x/(2+x));
    return elog(1+x);
}
constexpr uint64_t fac(int n){return n<2?1:n*fac(n-1);}
template<int n,int step,int end> inline double poly(double z){
    if constexpr(n==end)return 1./fac(n);
    else return 1./fac(n)+z*poly<n+step,step,end>(z);
}
inline double eexp(double x){
    if(!(x>=-700 && x<=700)){
        if(x < -700){std::feraiseexcept(FE_UNDERFLOW);return 0;}
        domain("exp",x);
    }
    int n=int(x*1.4426950408889634+(x<0?-.5:.5));
    double z=(x-n*log2h)-n*log2l;
    return value(uint64_t(n+1023)<<52)*poly<0,1,14>(z);
}
template<bool cosine> inline double trig(double v){
    double x=std::abs(v);
    if(!(x<=12.75))domain("trig",x);
    int n=int(x*0.6366197723675814+.5);
    double r=(x-quadrant[n][0])-quadrant[n][1];
    int k=n+int(cosine);
    double y=(k&1)?poly<0,2,20>(-r*r):r*poly<1,2,19>(-r*r);
    return (bool(k&2)^(!cosine && v<0))?-y:y;
}
inline double esin(double x){return trig<false>(x);}
inline double ecos(double x){return trig<true>(x);}
inline double ehypot(double x,double y){return std::sqrt(x*x+y*y);}
inline double epow(double x,double p){
    if(p==0)return 1;
    if(p==1)return x;
    if(p==.5)return std::sqrt(x);
    if(p==1.5)return x*std::sqrt(x);
    if(p==-.5)return 1/std::sqrt(x);
    if(p==-1)return 1/x;
    if(p==-1.5)return 1/(x*std::sqrt(x));
    int b=p==-.3?3:p==-.6?6:p==-1.3?13:p==-1.6?16:0;
    if(b){
        int n;double y=split(x,n);
        int l=-b*n,k=(l+(l<0?-5:5))/10,r=l-10*k;
        if(k<-1000||k>1000)domain("power scale",k);
        double z=atanh2((y-1)/(y+1));
        return value(uint64_t(1023+k)<<52)*eexp((r*log2v-b*z)/10);
    }
    if(p<-.9&&p>-.97&&x>=.049&&x<=1.01)return eexp(p*elog(x));
    if(p<-.33&&p>-.36&&x>=.99&&x<=80.01)return eexp(p*elog(x));
    if((p>0&&p<1)||p==2.3)return eexp(p*elog(x)); // mesh only
    domain("power exponent",p);
}
} // namespace elementary
