// Signed fixed point, checked integer accumulations. The unit is 2^-104.
#pragma once
#ifdef NDEBUG
#error Need assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <vector>
#include <sys/resource.h>
#include <flint/arb.h>
using namespace std;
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
using I=__int128_t;
using U=__uint128_t;
using W=uint64_t;
constexpr int bits=104;
constexpr I unit=I(1)<<bits;
inline I add(I a,I b){I c; assert(!__builtin_add_overflow(a,b,&c)); return c;}
inline I scale(I a,int b){I c; assert(!__builtin_mul_overflow(a,b,&c));return c;}
inline I magi(I a){assert(a!=I(U(1)<<127));return a<0?-a:a;}
template<int shift=bits> inline I mul(I a,I b){
    U x=magi(a),y=magi(b);
    W x0=x,y0=y,x1=x>>64,y1=y>>64;
    U mid=U(x0)*y1+U(y0)*x1+((U(x0)*y0)>>64);
    U hi=U(x1)*y1+(mid>>64);
    if(hi>>(shift-1)){fprintf(stderr,"mul overflow %.8Lg %.8Lg\n",(long double)a*0x1p-104L,(long double)b*0x1p-104L);abort();}
    I z=I((hi<<(128-shift))|(W(mid)>>(shift-64)));
    return (a<0)==(b<0)?z:-z;
}
inline I up(I a,I b){assert(a>=0&&b>=0);return (!a||!b)?0:add(mul(a,b),1);}
inline double ub(I a){
    assert(a>=0);
    // Each limb is exactly representable. Only additions round.
    return ((double(W(U(a)>>96))*0x1p96 + double(W(U(a)>>48)&0xffffffffffffULL)*0x1p48)
         +double(W(a)&0xffffffffffffULL))*0x1p-104;
}
constexpr long prec=190;
struct A {
    arb_t a;
    A(){arb_init(a);}
    A(int n):A(){arb_set_si(a,n);}
    A(double x):A(){arb_set_d(a,x);}
    A(const A&b):A(){arb_set(a,b.a);}
    A& operator=(const A&b){arb_set(a,b.a);return *this;}
    ~A(){arb_clear(a);}
    double endpoint(bool upper)const{
        assert(arb_is_finite(a));
        arf_t r;arf_init(r);
        if(upper) arb_get_ubound_arf(r,a,prec); else arb_get_lbound_arf(r,a,prec);
        double v=arf_get_d(r,upper?ARF_RND_CEIL:ARF_RND_FLOOR);
        arf_clear(r);return v;
    }
    double lo()const{return endpoint(false);}
    double hi()const{return endpoint(true);}
};
#define BIN(op,func) inline A operator op(const A&x,const A&y){A z;func(z.a,x.a,y.a,prec);return z;}
BIN(+,arb_add) BIN(-,arb_sub) BIN(*,arb_mul) BIN(/,arb_div)
#undef BIN
inline A operator-(const A&x){A z;arb_neg(z.a,x.a);return z;}
#define FN(name,func) inline A name(const A&x){A z;func(z.a,x.a,prec);return z;}
FN(sn,arb_sin) FN(cs,arb_cos) FN(ex,arb_exp) FN(sqroot,arb_sqrt) FN(loga,arb_log)
#undef FN
inline A power(const A&x,int n){A z;arb_pow_ui(z.a,x.a,n,prec);return z;}
inline A pi(){A z;arb_const_pi(z.a,prec);return z;}
inline A interval(const A&x,const A&y){A z;arb_union(z.a,x.a,y.a,prec);return z;}
inline A exact(I x){
    U m=magi(x);
    A z;arb_set_ui(z.a,W(m>>64));arb_mul_2exp_si(z.a,z.a,64);
    arb_add_ui(z.a,z.a,W(m),prec);arb_mul_2exp_si(z.a,z.a,-bits);
    return x<0?-z:z;
}
inline I quant(const A&x){
    // Require a one-unit enclosure around the chosen integer.
    assert(arb_is_finite(x.a));
    A z;arb_mul_2exp_si(z.a,x.a,bits);
    fmpz_t v;fmpz_init(v);arf_get_fmpz(v,arb_midref(z.a),ARF_RND_NEAR);
    arb_sub_fmpz(z.a,z.a,v,prec);assert(arb_contains_zero(z.a)||arb_is_finite(z.a));
    assert(z.lo()>=-1 && z.hi()<=1);
    int sign=fmpz_sgn(v);fmpz_abs(v,v);assert(fmpz_bits(v)<127);
    W l=fmpz_get_ui(v);fmpz_tdiv_q_2exp(v,v,64);
    I y=(I(fmpz_get_ui(v))<<64)|l;fmpz_clear(v);return sign<0?-y:y;
}
constexpr int stride=64, plane=4096, N=32, K=16;
struct Term {I c;int j;};
struct P {
    vector<Term> v;
    I r=0,n=0;
    void put(int j,I a){
        if(!a)return;
        assert((j&63)<N&&((j>>6)&63)<N&&unsigned(j)<K*plane);
        v.push_back({a,j});n=add(n,magi(a));
    }
    void finish(){sort(v.begin(),v.end(),[](const Term&a,const Term&b){return magi(a.c)>magi(b.c);});}
    I bound()const{return add(n,r);}
    P(){}
    explicit P(const A&x){put(0,quant(x));r=1;}
    static P whole(int i){P z;z.put(0,scale(unit,i));return z;}
};
struct Accum {
    I a[K*plane]={};
    int ids[K*plane]={},m=0;
    bool live[K*plane]={};
    void inc(int j,I c){
        if(!c)return;
        if(!live[j]){ids[m++]=j;live[j]=true;}
        a[j]=add(a[j],c);
    }
    P get(I r){
        P z; z.r=r;z.v.reserve(m);
        for(int l=0;l<m;l++){int j=ids[l];z.put(j,a[j]);a[j]=0;live[j]=false;}
        m=0;z.finish();return z;
    }
};
static Accum buf;
inline P join(const P&a,const P&b,int sg){
    for(auto t:a.v)buf.inc(t.j,t.c);
    for(auto t:b.v)buf.inc(t.j,sg*t.c);
    return buf.get(add(a.r,b.r));
}
inline P operator+(const P&a,const P&b){return join(a,b,1);}
inline P operator-(const P&a,const P&b){return join(a,b,-1);}
inline P operator*(int k,P a){
    for(auto&t:a.v)t.c=scale(t.c,k);
    a.n=scale(a.n,abs(k));a.r=scale(a.r,abs(k));return a;
}
inline P operator-(P a){return -1*move(a);}
inline P operator*(const P&a,const P&b){
    if(a.v.size()>b.v.size())return b*a;
    I r=add(up(a.r,b.bound()),up(a.n,b.r));
    I cut=mul(a.n,b.n)>>90;
    for(const auto &u:a.v){
        I rem=b.n;
        for(const auto &v:b.v){
            I w=mul(u.c,v.c);
            if(magi(w)<=cut){r=add(r,up(magi(u.c),rem));break;}
            rem-=magi(v.c);
            r=add(r,1);
            int j=u.j+v.j;
            if((j&0x820)||j>=K*plane)r=add(r,magi(w));
            else buf.inc(j,w);
        }
    }
    return buf.get(r);
}
inline P restrictp(const P&x,bool deriv=false){
    P z; z.r=x.r;
    for(auto t:x.v){
        int k=t.j/plane;
        if(deriv && !k)continue;
        I a=deriv?scale(t.c,k):t.c;
        I b=a/(1<<k);
        if(b*(1<<k)!=a)z.r=add(z.r,1);
        z.put(t.j-(deriv?plane:0),b);
    }
    z.finish();return z;
}
inline P analytic(A mid,A half,int axis,int kind,int den=1){
    // kind = 10,11 for sin,cos or exponent numerator otherwise.
    A y=kind>=10?half:half*kind/den;
    assert(y.lo()>=-.5&&y.hi()<=.5);
    A sc[4]={sn(mid),cs(mid),-sn(mid),-cs(mid)};
    A t=kind>=10?A(1):ex(mid*kind/den);
    P p;
    for(int k=0;k<20;k++){
        p.put(k*axis,quant(kind>=10?t*sc[(k+kind-10)%4]:t));
        t=t*y/(k+1);
    }
    p.r=add(21,magi(quant(2*t)));
    p.finish();return p;
}
template<class T>T read1(){T x;assert(fread(&x,sizeof(T),1,stdin)==1);return x;}
template<class T>void readn(T* x,int n){assert(fread(x,sizeof(T),n,stdin)==size_t(n));}
