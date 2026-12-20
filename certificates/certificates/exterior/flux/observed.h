// Same Bessel table, elementary functions and D4 bounds as the serial
// verification. The surrounding flux code uses both sides of exp.
#pragma once
#include <array>
#include <fstream>
#include <cassert>
#include <sstream>
#include <map>
#include <set>
#include <sys/resource.h>
#define Cell TargetD4
#include "serial-core.inc"
#undef Cell
#undef main
#undef exp
#undef asin
#undef pow
inline double arc_small(double x){
    if(!(std::abs(x)<=.1))elementary::domain("asin",x);
    double t=x,s=x;
    for(int j=1;j<=12;j++){
        t*=x*x*(2*j-1)*(2*j-1)/((2*j)*(2*j+1));s+=t;
    }
    return s;
}
inline double flux_atan2(double y,double x){
    if(!(y>=0&&std::isfinite(y)&&std::isfinite(x)))elementary::domain("atan2",y);
    if(y==0&&x==0)return 0;
    double h=std::abs(x),w=min(h,y)/max(h,y);
    w/=1+std::sqrt(1+w*w);
    w/=1+std::sqrt(1+w*w);
    double s=1./25;
    for(int j=23;j>0;j-=2)s=1./j-w*w*s;
    double a=4*w*s;
    if(y>h)a=PI/2-a;
    return x<0?PI-a:a;
}
inline double flux_asinh(double x){
    if(!(x>=0&&x<1e100))elementary::domain("asinh",x);
    return elementary::elog1p(x+x*x/(1+std::sqrt(1+x*x)));
}
inline double flux_tanh(double x){
    if(!(x>=0&&x<100))elementary::domain("tanh",x);
    if(x<.125){
        double v=2*x*elementary::poly<1,1,16>(2*x);
        return v/(2+v);
    }
    double v=elementary::eexp(-2*x);
    return (1-v)/(1+v);
}
inline double flux_pow(double x,double p){
    if(p>=0&&p<=128&&int(p)==p)return power(x,p);
    if(!(x>0&&std::abs(p)<=20))elementary::domain("exponent",p);
    double y=p*elementary::elog(x);
    if(!(std::abs(y)<600))elementary::domain("power",y);
    return elementary::eexp(y);
}
// The flags are cleared at start and tested before every verdict line and at exit.
inline void arithmetic_check(){
    int f=std::fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO);
    if(f)elementary::domain("flags",f);
}
struct Arithmetic {
    Arithmetic(){if(std::fegetround()!=FE_TONEAREST)std::abort();std::feclearexcept(FE_ALL_EXCEPT);}
    ~Arithmetic(){arithmetic_check();}
} arithmetic;
#define pow flux_pow
#define exp elementary::eexp
#define asin arc_small
#define tanh flux_tanh
#define asinh flux_asinh
#define atan2 flux_atan2
#define hypot elementary::ehypot
