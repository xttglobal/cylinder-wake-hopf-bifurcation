// See ../strip.md. Binary64, RN, no contraction, gradual underflow.
// The geometric mesh need only cover. All bounds on each box are intervals.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <limits>
#include <sys/resource.h>
#include <vector>
using std::max;
using std::min;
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
[[maybe_unused]] static inline long double max(long double a,long double b){if(a!=a||b!=b)fpg_fail("NaN in max");return a<b?b:a;}
[[maybe_unused]] static inline long double min(long double a,long double b){if(a!=a||b!=b)fpg_fail("NaN in min");return b<a?b:a;}
#endif
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
double floorb(double x){return x-(5e-16*std::abs(x)+1e-40);}
double ceilb(double x){return x+(5e-16*std::abs(x)+1e-40);}
struct I {
    double l,h;
    I(double v=0):l(floorb(v)),h(ceilb(v)){}
    I(double a,double b):l(a),h(b){assert(a<=b && std::isfinite(a) && std::isfinite(b));}
};
I box(double l,double h){return {floorb(l),ceilb(h)};}
I operator+(I a,I b){return box(a.l+b.l,a.h+b.h);}
I operator-(I a,I b){return box(a.l-b.h,a.h-b.l);}
I operator*(I a,I b){
    double v[]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};
    return box(min(min(v[0],v[1]),min(v[2],v[3])),max(max(v[0],v[1]),max(v[2],v[3])));
}
I operator/(I a,I b){assert(b.l>0);return a*box(1/b.h,1/b.l);}
I least(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I most(I a,I b){return {max(a.l,b.l),max(a.h,b.h)};}
I root(I a){return box(std::sqrt(max(0.,a.l)),std::sqrt(max(0.,a.h)));}
I sq(I a){return a*a;}
I pow5(I a){return a*sq(sq(a));}
I norm(I a,I b){return root(sq(a)+sq(b));}
I up(I a){return {a.h,a.h};}
I down(I a){return {a.l,a.l};}
I mag(I a){return up(most(a,I(0)-a));}
const I pi(3.14159265358979,3.14159265358980), f=1/(4*pi);
const I R=1600, delta=.005000000001, ell=.08429, chord=.99999999;
const I l0=23.44,l1=23.49,k0=l0/2,k1=l1/2;
const I alpha[]={1,.5085,5.2205,6.4201,5.8808};
const I hp=13.26, edge=318, i2=.30029;
void constants(){
    assert((k1*norm(delta,(1+delta/R)*ell)).h<1);
    assert((1-sq(ell/R)/24).l>chord.h);
    I p=1;
    for(int j=20;j>=1;--j)p=1+I(4.22)*p/j;
    assert(p.l>(4*ell/delta).h);
    assert(pow5(hp/80).l>(I(.05)*sq(.05)).h);
    assert(pow5(edge/80).h<(.05/delta*sq(.05/delta)).l);
    assert(pow5(24).h<(1/(delta*sq(delta))).l);
    assert(pow5(.4*i2).l>sq(delta).h);
}
I small_kernel(){
    // t in [0,1], c in [-1,1]. No division by t.
    double w=0;
    constexpr int n=200;
    for(int j=0;j<n;++j){
        I t=I(j,j+1)/n,k=root(pi*t/2);
        I X((root(2*pi)*t/root(1+4*t)).l,k.h);
        I d((1-2*k/3).l,1),Y=1+t*d;
        for(int i=-n;i<n;++i){
            I c=I(i,i+1)/n,b=root(1-sq(c)),q=t*(1-c);
            I H=1;
            for(int m=21;m>=2;--m)H=1-q*H/m;
            H=H+I(-1e-11,1e-11); // (1-exp(-q))/q
            I e=1-q*H,Z=d*e-(1-c)*H,L=(1-2*sq(c))*Z;
            I A=(1-sq(c))*e*X+L, B=b*(e*(Y-c*X)-2*c*Z);
            I D=e*((1+sq(c))*X-2*c*Y)-L, C=b*(e*(c*X+Y)+2*c*Z);
            w=max(w,(f*most(norm(most(mag(A),mag(D)),B),mag(C))).h);
        }
    }
    std::printf("small-kernel upper %.12g\n",w);
    return I(w,w);
}
// Enclosures at endpoints and all intervening extrema, for |x| <= 4.8.
I sine(I x){
    assert(mag(x).h<4.8);
    x=x/4;
    I a=1,b=1,v=sq(x),rem(-1e-16,1e-16);
    for(int i=12;i>=1;--i){
        a=1-a*v/(2*i*(2*i+1));
        b=1-b*v/(2*i*(2*i-1));
    }
    a=a*x+rem;b=b+rem;
    return 4*a*b*(sq(b)-sq(a));
}
I sinrange(I x){
    I l=sine(down(x)),r=sine(up(x));
    double lo=min(l.l,r.l),hi=max(l.h,r.h);
    for(int i:{-3,-1,1,3}){
        I p=i*pi/2;
        if(x.l<=p.h && x.h>=p.l){
            if(i==-1 || i==3) lo=-1; else hi=1;
        }
    }
    return {max(-1.,lo),min(1.,hi)};
}
I wake(I x){return most(0,2*I(R.l,(R+delta).h)*sq(sinrange(x/2)));}
std::array<I,5> weights(I r,I s){
    I a=1/root(1+r),b=1/root(1+s);
    return {a*b,sq(a),a*sq(a)*b,sq(a*b),a*sq(a)*b};
}
struct Outer { I axial,c1,c2,value1,value2; };
Outer kernel(I z,I sl,I sh){
    I t=k0*z,p=1/t,a=root(pi*p/2),b=a*(1+3*p/8),dk=a*p/2;
    I ex=1/(1+k0*sl/1024);
    for(int i=0;i<10;++i)ex=sq(ex);
    I u=least(2,sh/z),g=least(1,root(2*u)),K=k1*f;
    I dc=2*b*p+u*a+dk;
    I d=ex*(u*b+dk+dc)+sq(p),off=ex*g*dc+sq(p);
    return {K*norm(d,off),K*(ex*g*(b+2*b*p+a)+sq(p)),K*(ex*(b*p+least(1,2*u)*a)+sq(p)),
            f*(ex*(a+b)+p),f*g*(ex*b+p)};
}
struct Forces { I p1,q1,p2,q2; };
Forces source(I angle){
    I s=wake(angle),m=least(1,l1*up(s)/900),F=33.1;
    auto w=weights(R,l0*down(s));
    I o[5],u[5],K[]={.002836,.000545,.004296,.027554,.004296};
    auto e=kernel(R,down(s),up(s));
    I E[]={e.value1,e.value2,e.axial,e.c1,e.c2};
    for(int j=0;j<5;++j){
        o[j]=alpha[j]*w[j];
        u[j]=F*E[j]+1.1*sq(F)*K[j]/40*w[j]+(j<2?7/sq(R):14/(R*sq(R)));
    }
    I h0=most(1,5*m),h1=7.2,z=hp*most(1,40*m),h2=1.1*z,h3=most(z,2500*m);
    I p=u[2]*h0*o[0],q=u[0]*h2*o[2];
    return {l1*(p+u[3]*h1*o[1]),l1*(q+u[1]*h3*o[3]),
            l1*(p+u[4]*h1*o[1]),l1*(q+u[1]*h2*o[4])};
}
std::vector<double> mesh(double start,double factor){
    std::vector<double> v={start};
    while(v.back()<pi.h)v.push_back(min(pi.h,v.back()*factor));
    return v;
}
int main(){
    fpg_main();
    constants();
    I C=small_kernel(),h=4*ell;
    I j1=2*delta*(4.22+1+delta/(2*h)),j2=2*i2*(4.22+2.5+.4*delta/(1.4*h));
    auto th=mesh(.0002,1.025),del=mesh(.00005268,1.022);
    assert((R*del.front()).h<ell.l);
    th.insert(th.begin(),0);
    double worst[2]={},ctl=0;
    for(size_t i=1;i<th.size();++i){
        I x(th[i-1],th[i]),s=wake(x),m=least(1,l0*down(s)/900),z=edge*most(1,40*m);
        auto W=weights(R+delta,l1*up(s));
        I den[]={alpha[2]*W[2]*1.1*z,alpha[3]*W[3]*most(z,2500*m*24*.999999)};
        auto a=source(x+I(-1,1)*ell/R);
        I in=(1+delta/R)*C*((a.p1+a.p2)*j1+(a.q1+a.q2)*j2)/chord;
        I total[]={in,in};
        for(int sign:{-1,1})for(size_t j=1;j<del.size();++j){
            I D(del[j-1],del[j]),y=x+sign*D;
            auto b=source(y);
            I m1=delta*b.p1+i2*b.q1,m2=delta*b.p2+i2*b.q2;
            I chord0=2*R*sinrange(D/2),s0=chord0*(1-sign*sinrange((x+y)/2));
            auto k=kernel(down(chord0),most(0,down(s0)-.0101),up(s0)+.0201);
            I width=(R+delta)*(up(D)-down(D));
            total[0]=total[0]+width*k.axial*(m1+m2);
            total[1]=total[1]+width*(k.c1*m1+k.c2*m2);
        }
        for(int j=0;j<2;++j){
            I num=total[j]*sq(1+delta/R);
            worst[j]=max(worst[j],(num/den[j]).h);
            ctl=max(ctl,(num/(alpha[2+j]*W[2+j])).h);
        }
    }
    std::printf("cells %zu x (1+2*%zu)\n",th.size()-1,del.size()-1);
    std::printf("body row 2 %.12g row 3 %.12g control no edge %.12g\n",worst[0],worst[1],ctl);
    rusage ru{};getrusage(RUSAGE_SELF,&ru);
    std::printf("maxrss KiB %ld\n",ru.ru_maxrss);
    FPG_USE(worst);FPG_USE(ctl);fpg_check();
    if(worst[0]>=I(.11).l || worst[1]>=I(.003).l || ctl<=.34)return 1;
    std::puts("PASS");
}
