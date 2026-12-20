// Binary64 balls, round to nearest, contraction disabled.
#pragma once
#include <cmath>
#include <algorithm>
#include <cassert>
#include <cfloat>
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
struct I {
  double c,r;
  I(double v=0,double e=0):c(v),r(e){}
  double hi() const {return (std::abs(c)+r)*(1+1.e-14)+1.e-290;}
  double lo() const {return c-r-2.e-15*(std::abs(c)+r)-1.e-290;}
};
inline I rnd(double v,double r){return I(v,(r+0x1p-52*std::abs(v)+1.e-297)*(1+1.e-14));}
inline I operator+(I a,I b){return rnd(a.c+b.c,a.r+b.r);}
inline I operator-(I a,I b){return rnd(a.c-b.c,a.r+b.r);}
inline I operator-(I a){return {-a.c,a.r};}
inline I operator*(I a,I b){return rnd(a.c*b.c,std::abs(a.c)*b.r+(std::abs(b.c)+b.r)*a.r);}
inline I operator*(double b,I a){return rnd(b*a.c,std::abs(b)*a.r);}
inline I inv(I a){assert(a.c>a.r*1.1&&a.c>1.e-100);return rnd(1/a.c,a.r/(a.c*(a.c-a.r)));}
inline I operator/(I a,I b){return a*inv(b);}
inline I sqrti(I a){assert(a.c>a.r*1.1&&a.c>1.e-200);double d=std::sqrt(a.c);return rnd(d,a.r/d);}
inline I widen(I a,double d){return I(a.c,(a.r+d)*(1+1.e-14));}
inline I frac(double v,double w){return rnd(v/w,0);}
inline I expi(I a){
  if(a.c+a.r< -50.001)return {0,2.e-22};
  assert(a.hi()<52);
  int k=0;while(a.hi()>.25){a=.5*a;k++;}
  I p(1);
  for(int j=14;j>=1;--j)p=1+frac(1,j)*(p*a);
  p=widen(p,2.e-21);
  while(k-->0)p=p*p;
  return p;
}
inline void cs(I a,I& c,I& s){
  assert(a.hi()<3.142);a=.0625*a;
  I x=a*a;
  c=1;s=1;
  for(int i=14;i>=2;i-=2){c=1-frac(1,i*(i-1))*x*c;s=1-frac(1,i*(i+1))*x*s;}
  c=widen(c,1e-23);s=widen(s*a,1e-23);
  for(int j=0;j<4;++j){I h=c*c-s*s;s=2*c*s;c=h;}
}
const I pi(3.14159265358979323846,2.e-16),lambda=frac(4693,200),kap=.5*lambda,fac=inv(4*pi);
inline void scaled(I t,const double* tab,I& a,I& b){
    if(t.c>=32){
        assert(t.lo()>=31.99);
        I h=inv(8*t),u(1),v(1);a=b=1;
        for(int i=1;i<=17;++i){
            int j=(2*i-1)*(2*i-1);
            u=u*h*frac(-j,i);v=v*h*frac(4-j,i);
            if(i<17){a=a+u;b=b+v;}
            else{a=widen(a,u.hi());b=widen(b,v.hi());}
        }
        I g=sqrti(pi/(2*t));a=a*g;b=b*g;
    }else{
        int p;std::frexp(t.c,&p);p--;
        assert(p>=1&&p<=4);
        int i=int(std::ldexp(t.c,6-p))-64;
        assert(i>=0&&i<64);
        double center=std::ldexp(129+2*i,p-7);
        I x=(t-center)*inv(center);
        assert(x.hi()<.008);
        auto q=tab+32*((p-1)*64+i);
        auto poly=[&](const double* z){
            I s;
            for(int j=15;j>=0;j--)s=s*x+I(z[j],1.e-15);
            return widen(s,1.e-25);
        };
        a=poly(q);b=poly(q+16);
    }
}
// Row of d_1 E at (X,Y). At the wall also its two spatial derivatives
// with respect to the displacement, and E_i2 for the stream function.
struct Pair{I a,b;};
struct Ker{Pair p,dx,dy;I stream;};
inline Ker kernel(I X,I Y,const double* tab,int row,bool wall){
    I r=sqrti(X*X+Y*Y),ir=inv(r),a=X*ir,b=Y*ir,T=kap*r;
    I u,v;scaled(T,tab,u,v);
    I g=fac*expi(-kap*(Y*Y/(r+X)));
    I k0=g*u,k1=g*v,h=fac*inv(T),D=k1-h;
    I U=kap*(k0-a*k1),V=kap*(k1-a*k0)-a*ir*D;
    I A=(1-a*a)*ir,B=-a*b*ir;
    I G=A*D+a*V,H=B*D+b*V;
    Ker o;o.p=row?Pair{H,U-G}:Pair{U+G,H};
    if(wall){
        o.stream=row?k0-a*D:b*D;
        for(int l=0;l<2;l++){
            I z=l?b:a,da=l?B:A,db=l?(1-b*b)*ir:B;
            I du=l?-kap*b*k1:U,dv=l?-kap*b*k0-b*ir*k1:V-a*ir*h;
            I dD=dv+z*ir*h;
            I dU=kap*(du-da*k1-a*dv);
            I dV=kap*(dv-da*k0-a*du)-(da-z*a)*ir*D-a*ir*dD;
            I dA=-2*a*da*ir-z*ir*A,dB=-(da*b+a*db)*ir-z*ir*B;
            I dG=dA*D+A*dD+da*V+a*dV,dH=dB*D+B*dD+db*V+b*dV;
            (l?o.dy:o.dx)=row?Pair{dH,dU-dG}:Pair{dU+dG,dH};
        }
    }
    return o;
}
