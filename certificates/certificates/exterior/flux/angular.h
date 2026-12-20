// Taylor models in t on [-1,1]. Polynomial coefficients are binary64,
// plus one uniform radius. Compile with contraction and fast math disabled.
#pragma once
#include "elementary.h"
#include <array>
#ifndef POWER
#define POWER 5
#endif
constexpr int N=POWER+1;
static_assert(N>=4 && N<=13);
struct T {
    double a[N]={},r=0;
    T()=default;
    explicit T(double v){a[0]=v;}
    explicit T(I v):r(v.r){a[0]=v.c;}
    double sum() const {double s=0;for(double x:a)s+=std::abs(x);return s;}
    double hi() const {return (sum()+r)*1.000000000001+1.e-280;}
    void pad(double e){r=(r+e+1.e-285)*(1+1.e-13);}
};
inline T operator-(T a){for(auto& x:a.a)x=-x;return a;}
inline T operator+(T a,const T& b){
    for(int i=0;i<N;i++)a.a[i]+=b.a[i];
    a.pad(b.r+3.e-16*a.sum());return a;
}
inline T operator-(T a,const T& b){return a+(-b);}
inline T operator*(const T& a,const T& b){
    T z;double lost=0;
    for(int j=0;j<N;j++){
        for(int i=0;i<N-j;i++)z.a[i+j]+=a.a[i]*b.a[j];
        for(int i=N-j;i<N;i++)lost+=std::abs(a.a[i]*b.a[j]);
    }
    double p=a.sum(),q=b.sum();
    z.pad(lost+(p+a.r)*b.r+q*a.r+5.e-15*p*q);
    return z;
}
inline T operator*(I b,T a){
    double ab=std::abs(b.c);
    a.r=ab*a.r+b.r*(a.sum()+a.r);
    for(auto& v:a.a)v*=b.c;
    a.pad(3.e-16*a.sum());return a;
}
inline T operator*(T a,I b){return b*a;}
inline T operator*(double b,T a){return I(b)*a;}
inline T operator*(T a,double b){return I(b)*a;}
inline T operator+(I a,T b){return T(a)+b;}
inline T operator+(T a,I b){return a+T(b);}
inline T operator-(I a,T b){return T(a)-b;}
inline T operator-(T a,I b){return a-T(b);}
inline T operator-(double a,T b){return T(a)-b;}
inline T operator+(double a,T b){return T(a)+b;}
inline T operator-(T a,double b){return a-T(b);}
inline T operator+(T a,double b){return a+T(b);}
inline T model(const double *p){T z;for(int i=0;i<N;i++)z.a[i]=p[i];return z;}
inline T expT(const T& u) {
    double x=0;for(int i=1;i<N;i++)x+=std::abs(u.a[i]);
    double y=(x+u.r)*(1+1.e-13);
    if(u.a[0]+y< -50.01 && y<1.e10)return T(I(0,2.e-22));
    assert(y<40 && u.a[0]<=1.e-6 && u.a[0]>-91);
    // Coefficients of the exponential, and of a nonnegative majorant.
    T z(1);double g[N]={1.};
    for(int i=1;i<N;i++){
        double p=0,q=0;
        for(int j=1;j<=i;j++){
            p+=j*u.a[j]*z.a[i-j];
            q+=j*std::abs(u.a[j])*g[i-j];
        }
        z.a[i]=p/i;g[i]=q/i;
    }
    double v=0;for(double a:g)v+=a;
    // Through degree i each path has fewer than 5i rounded operations.
    double E=expi(I(y)).hi();
    z.pad(max(0.,E-v)+2.e-13*E);
    return (u.a[0]<-49?expi(I(u.a[0])+I(40))*expi(I(-40)):expi(I(u.a[0])))*z;
}
struct Rotation {
    T c,s;
    Rotation(double a,double h){
        I co,si;cs(I(a),co,si);assert(std::abs(h)<=.1);
        I u(1);
        for(int i=0;i<N;i++){
            I x=co*u,y=si*u;
            c.a[i]=x.c;s.a[i]=y.c;c.r+=x.r;s.r+=y.r;
            auto t=co;co=-si;si=t;u=u*I(h)*frac(1,i+1);
        }
        c.pad(u.hi());s.pad(u.hi());
    }
};
const I LHmid(23.465,.02500000000001),KHmid=.5*LHmid;
struct Jet{T v,x,y;};
inline Jet operator+(Jet a,Jet b){return {a.v+b.v,a.x+b.x,a.y+b.y};}
inline Jet operator-(Jet a,Jet b){return {a.v-b.v,a.x-b.x,a.y-b.y};}
inline Jet operator*(Jet a,Jet b){return {a.v*b.v,a.x*b.v+a.v*b.x,a.y*b.v+a.v*b.y};}
inline Jet operator*(I a,Jet b){return {a*b.v,a*b.x,a*b.y};}
inline Jet operator*(double a,Jet b){return I(a)*b;}
inline Jet operator-(double a,Jet b){return {a-b.v,-b.x,-b.y};}
template<class V> inline void longitudinal(int j,const V& a,const V& c,
        const V& b,const V& d,const V& ir,V& p,V& q){
    // b=k0, d=k1-k0, K=b+d-H. stable formula for all three entries.
#ifdef EXP_PART
    V K=b+d;
#else
    V K=b+d-frac(1,4)*inv(pi*KHmid)*ir;
#endif
    V A=(1.-2.*(a*a))*K*ir;
    V B=c*(KHmid*((1.-a)*b+d)-2.*a*K*ir);
    if(j==0){p=KHmid*(c*c*b)+A;q=B;}
    else{p=B;q=KHmid*((1.-a)*(1.-a)*b-2.*a*d)-A;}
}
#ifdef WAKE
#include "wake.h"
#define ROWS wake_row
#define SCALED wake_scaled
#else
#define ROWS longitudinal
#define SCALED scaled
#endif
struct KernelT{
    T v[2],dx[2],dy[2],psi;
    // U,V are chart Cartesian displacement components, gamma rotates
    // into the physical coordinates. dx,dy are physical derivatives.
    KernelT(I U,I V,const Rotation& g,const double *table,int j,bool wall) {
        I R=sqrti(U*U+V*V),ir=inv(R);
        T a=g.c*(U*ir)-g.s*(V*ir),c=g.s*(U*ir)+g.c*(V*ir);
        T power=expT((-KHmid*R)*(1.-a))*fac;
        I b,d;SCALED(kap*R,table,b,d);
        d=d-b;
        // Variation in the scaled K0 and the scaled difference over lambda.
        I lo=I(11.71999)*R,root=sqrti(pi/(2*lo)),delta=I(.012501)*R;
        b=widen(b,(delta*root/(2*lo)).hi());
        d=widen(d,(3*delta*root/(4*lo*lo)).hi());
        T B=b*power,D=d*power;
        if(!wall){
            ROWS(j,a,c,B,D,T(ir),v[0],v[1]);
            return;
        }
        T h((fac/KHmid)*ir);
        psi=j?(1.-a)*B-a*(D-h):c*(B+D-h);
        Jet A={a,ir*(1.-a*a),-ir*(a*c)},C={c,A.y,ir*(1.-c*c)};
        Jet J={T(ir),(-ir*ir)*a,(-ir*ir)*c};
        Jet L={B,KHmid*((1.-a)*B-a*D),(-KHmid)*(c*(B+D))};
        Jet M={D,KHmid*((1.+a)*D)-ir*(a*(B+D)),
                 KHmid*(c*D)-ir*(c*(B+D))};
        Jet r[2];ROWS(j,A,C,L,M,J,r[0],r[1]);
        for(int k=0;k<2;k++){
            v[k]=r[k].v;dx[k]=r[k].x;dy[k]=r[k].y;
        }
    }
};

#undef ROWS
#undef SCALED
