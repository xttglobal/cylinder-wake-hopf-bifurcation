// Serial D4 and D_R. The two leading includes are the only source inputs.
#include "../far3/enclosed.h"
#include <ctime>
#include <vector>
#include <algorithm>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <cmath>
#include <cfenv>

static double arc_hi(double x){
    if(!(x>=0&&x<=1.0000000000001))std::abort();
    double z=min(1.,x*(1+1e-15));
    for(int i=0;i<2;i++)z/=std::sqrt(2*(1+std::sqrt((1-z)*(1+z))));
    double t=1,s=1;
    for(int j=1;j<=23;j++){
        t*=z*z*(2*j-1)*(2*j-1)/((2*j)*(2*j+1));
        s+=t;
        if(t<1e-22)break;
    }
    return 4*z*s;
}
static inline double exp_hi(double x){
    if(x>128)return INFINITY;
    return elementary::eexp(x< -128?-128:x);
}
static inline double power(double x,double p){
    if(p==.25)return std::sqrt(std::sqrt(x));
    if(p==2)return x*x;
    if(p>=0&&p<10000&&int(p)==p){
        int n=int(p);
        double y=1;
        for(;n;n>>=1){
            if(n&1)y*=x;
            if(n>1)x*=x;
        }
        return y;
    }
    return elementary::epow(x,p);
}
#define sin elementary::esin
#define cos elementary::ecos
#define log elementary::elog
#define log1p elementary::elog1p
#define exp exp_hi
#define asin arc_hi
#define pow power
#define main run_d4
#include "d4c.cpp"
#undef main
int main(int argc,char**argv){
    if(std::fegetround()!=FE_TONEAREST)std::abort();
    std::feclearexcept(FE_ALL_EXCEPT);
    int rc=run_d4(argc,argv);
    int flags=std::fetestexcept(FE_INVALID|FE_OVERFLOW|FE_UNDERFLOW|FE_DIVBYZERO);
    std::printf("arithmetic flags %d\n",flags);
    return flags?2:rc;
}
