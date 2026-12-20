// Local Taylor polynomials on [-1,1]^2, for mean.cpp.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cfloat>
#include <cstdio>
#include <vector>

using namespace std;
using L=long double;
static_assert(LDBL_MANT_DIG==64 && DBL_MANT_DIG==53);
struct B {
    L m,e;
    B(L v=0,L r=0):m(v),e(r){}
    L up()const{return (fabsl(m)+e)*1.000000000000000001L+1e-400L;}
};
B operator+(B x,B y){
    L m=x.m+y.m;
    return {m,(x.e+y.e+fabsl(m)*1e-19L)*1.000000000000000001L+1e-400L};
}
B operator-(B x){return {-x.m,x.e};}
B operator-(B x,B y){return x+(-y);}
B operator*(B x,B y){
    L m=x.m*y.m;
    return {m,(x.e*fabsl(y.m)+y.e*(fabsl(x.m)+x.e)+fabsl(m)*1e-19L)*1.000000000000000001L+1e-400L};
}
B inv(B x){
    L m=1/x.m;
    assert(fabsl(x.m)>2*x.e);
    L v=fabsl(m);
    return {m,(x.e*v/(fabsl(x.m)-x.e)+1e-19L*v)*1.000000000000000001L+1e-400L};
}
B operator/(B x,B y){return x*inv(y);}
B sqrtpoint(L x){
    assert(x>=0 && isfinite(x));
    if(x<1e-300L)return B(0,1e-150L);
    L m=sqrtl(x);
    assert(m>0);
    // |m-sqrt(x)| <= |m^2-x|/m.
    return {m,((B(m)*m-x).up()/m)*1.000000000000000001L+1e-400L};
}
B root(B x){
    B a=sqrtpoint(x.m);
    assert(x.e<x.m/2 && a.e<a.m/4);
    a.e+=x.e/a.m*1.000000000000000001L+1e-400L;
    return a;
}
B ex(B x){
    assert(x.up()<180);
    B a=1,z=x/256;
    // On [-1,1], exp remainder at order 24 is at most 3/25!.
    for(int i=24;i>=1;i--)a=1+a*z/i;
    a.e+=2e-25L;
    for(int i=0;i<8;i++)a=a*a;
    return a;
}
B trig0(B x,bool co){
    assert(x.up()<30);
    B u=1,v=1,z=B(x.m)/32,w=-z*z;
    for(int i=12;i>=1;i--){
        u=1+u*w/(2*i*(2*i+1));
        v=1+v*w/(2*i*(2*i-1));
    }
    u=u*z;
    u.e+=1e-25L;v.e+=1e-25L;
    for(int i=0;i<5;i++){
        B a=u;u=2*u*v;v=v*v-a*a;
    }
    B y=co?v:u;
    y.e=(y.e+x.e)*1.000000000000000001L+1e-400L;return y;
}
B sn(B x){return trig0(x,false);}
B cs(B x){return trig0(x,true);}
B lg(int r){
    auto twice=[](B t){
        B z=1;
        assert(t.up()<.334L);
        for(int i=30;i>=1;i--)z=inv(2*i-1)+z*t*t;
        // The last term has coefficient one instead of 1/61.
        z.e+=1e-27L;
        return 2*t*z;
    };
    assert(r==1280||r==1600);
    return 10*twice(inv(3))+twice(B(r-1024)/(r+1024));
}
const B pi(3.141592653589793238462643383279502884L,2e-19L);
B erfcball(B x){
    L lo=max(0.L,x.m-2*x.e);
    if(lo>7)return B(0,1e-21L);
    B y=x.m,z=y*y;
    assert(y.up()<7.1);
    B w=1;
    // erf = 2y exp(-y^2)/sqrt(pi) sum (2 y^2)^k/(2k+1)!!
    // The next ratio after k=200 is below 1/3.
    w.e=1;
    for(int i=200;i>0;i--)w=1+w*z*2/(2*i+1);
    B a=1-2*y*ex(-z)*w/root(pi);
    a.e+=1.13L*ex(-B(lo)*lo).up()*x.e+1e-400L;
    return a;
}
const B lc=B(2346396844LL)/1e8L;
const B lam(lc.m,53e-6L); // includes [23.463916,23.464021]
const L pi0=3.141592653589793;
constexpr int N=13;
struct U {
    B c[N];
    B& operator[](int i){return c[i];}
    B operator[](int i)const{return c[i];}
    U(B k=0){c[0]=k;}
};
U operator+(U a,const U& b){for(int i=0;i<N;i++)a[i]=a[i]+b[i];return a;}
U operator-(U a,const U& b){for(int i=0;i<N;i++)a[i]=a[i]-b[i];return a;}
U operator*(U a,B b){for(auto& k:a.c)k=k*b;return a;}
U lin(const U &a,B x,B h,int n=N-1){
    U b; b[0]=a[0]*x;
    for(int i=1;i<=n;i++)b[i]=a[i]*x+a[i-1]*h;
    return b;
}
struct Axis {
    B l,r,m,w,h,ih;
    Axis(B a,B b):l(a),r(b),m((a+b)*.5),w((b-a)*.5),h(w),ih(1){
        // For nearly coincident knots work on a larger polynomial chart
        // and restrict to the actual cell after differentiation.
        if(h.m<1e-5L)h=B(1e-5L);ih=inv(h);assert(w.m+w.e>=0);
    }
};
struct Set {
    U b[N];
    U& operator[](int i){return b[i];}
    const U& operator[](int i)const{return b[i];}
};
// active B-splines in their local order, j = left active index
Set bs(const vector<B>&k,int j,int p,const Axis& a){
    assert(j>=0&&j+2*p+1<int(k.size()));
    Set z;
    z[0][0]=1;
    for(int d=1;d<=p;d++){
        U carry;
        for(int h=0;h<d;h++){
            int i=j+p-d+1+h;
            B den=inv(k[i+d]-k[i]);
            U y=lin(z[h],(a.m-k[i])*den,a.h*den,d);
            for(int m=0;m<=d;m++){
                z[h][m]=carry[m]+(z[h][m]-y[m]);
                carry[m]=y[m];
            }
        }
        z[d]=carry;
    }
    return z;
}
// Cubic Hermite pieces, physical slopes, and 16s^2(1-s)^2 P_j(2s-1).
Set herm(const vector<B>&k,int j,const Axis& a){
    B d=k[j+1]-k[j],id=inv(d),x=(a.m-k[j])*id,h=a.h*id;
    U one(B(1)),s=lin(one,x,h),t=one-s;
    U s2=lin(s,x,h),t2=lin(t,1-x,-h);
    Set z;
    z[1]=lin(t2,x,h);z[3]=lin(s2,x-1,h);
    z[0]=t2+z[1]*2;
    z[2]=s2-z[3]*2;
    z[1]=z[1]*d;z[3]=z[3]*d;
    z[4]=lin(lin(s2,1-x,-h),1-x,-h)*16;
    for(int i=1;i<=3;i++){
        U v=lin(z[3+i],2*x-1,2*h)*(2*i-1);
        if(i>1)v=v-z[i+2]*(i-1);
        z[i+4]=v*inv(i);
    }
    return z;
}
constexpr double pad=1.000000000002;
struct P {
    double c[N][N]={},e=0;
    double* operator[](int i){return c[i];}
    const double* operator[](int i)const{return c[i];}
    double norm()const{
        double s=0;for(auto& a:c)for(double b:a)s+=abs(b);
        return s*pad+1e-260;
    }
    double up()const{return (e+norm())*pad;}
    void put(int i,int j,B b){
        double m=b.m;
        c[i][j]=m;
        e+=double(b.e)+abs(m)*2e-16+1e-280;
    }
    void finish(){e=e*pad+1e-260;}
};
P operator+(const P& x,const P& y){
    P a;double v=0;
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        a[i][j]=x[i][j]+y[i][j];v+=abs(a[i][j]);
    }
    a.e=x.e+y.e+2e-16*v; a.finish();return a;
}
P operator-(P x){for(auto& r:x.c)for(double& a:r)a=-a;return x;}
P operator-(const P& a,const P& b){return a+(-b);}
P operator*(P a,B b){
    double m=b.m,v=0;
    for(auto& r:a.c)for(double& x:r){v+=abs(x);x*=m;}
    a.e=(abs(m)+double(b.e))*a.e+(double(b.e)+4e-16*abs(m)+1e-280)*v;
    a.finish();return a;
}
P mul(const P& x,const P& y){
    // Sup error. For the truncated product charge the union of the two
    // discarded coordinate tails by triangle inequality.
    P a;double u[N]={},v[N]={},s[N]={},t[N]={};
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        u[i]+=abs(x[i][j]);v[i]+=abs(y[i][j]);
        s[j]+=abs(x[i][j]);t[j]+=abs(y[i][j]);
    }
    for(int i=N-2;i>=0;i--){
        u[i]+=u[i+1];v[i]+=v[i+1];s[i]+=s[i+1];t[i]+=t[i+1];
    }
    double dropped=0;
    for(int i=1;i<N;i++)dropped+=u[i]*v[N-i]+s[i]*t[N-i];
    for(int i=0;i<N;i++)for(int k=0;k<N-i;k++)for(int j=0;j<N;j++){
        double c=x[i][j];
        if(c!=0)for(int l=0;l<N-j;l++)a[i+k][j+l]+=c*y[k][l];
    }
    a.e=x.e*(v[0]+y.e)+y.e*u[0]+dropped+5e-14*u[0]*v[0];
    a.finish();return a;
}
P operator*(const P& x,const P& y){return mul(x,y);}
P tensor(const U& x,const U& y){
    P a;
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)a.put(i,j,x[i]*y[j]);
    a.finish();return a;
}
// Functions of one coordinate. Error bounds here are uniform on the chart.
P elem(const Axis& a,int f){ // 0 sin(t),1 cos(t),2 r,3 1/r,4 1/r^2
    P y;
    B x=f<2?sn(a.m):ex(a.m*(f==2?1:f==3?-1:-2));
    B c=f<2?cs(a.m):0,b=1;
    int k=f<2?1:f==2?1:f==3?-1:-2;
    for(int i=0;i<N;i++){
        if(f<2)y.put(0,i,b*(f==0?x:c));
        else y.put(i,0,b*x);
        b=b*a.h*k/(i+1);
        if(f<2){B z=c;c=-x;x=z;}
    }
    assert(a.h.m*abs(k)<.6L);
    y.e+=2*b.up()*(f<2?1.L:x.up());y.finish();return y;
}
B ave(const P& a){ // normalized flat average
    double v=0;
    for(int i=0;i<N;i+=2)for(int j=0;j<N;j+=2)v+=a[i][j]/((1+i)*(1+j));
    return {v,(a.e+2e-14*a.norm())*pad+1e-250};
}
B dot(const P& a,const P& b){
    double d[N][N]={},r=0;
    for(int i=0;i<N;i++)for(int k=i%2;k<N;k+=2)
        for(int j=0;j<N;j++)d[i][j]+=a[k][j]/(i+k+1);
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        double v=0;for(int k=j%2;k<N;k+=2)v+=d[i][k]/(j+k+1);
        r+=v*b[i][j];
    }
    double x=a.norm(),y=b.norm();
    return {r,(a.e*(b.e+y)+x*b.e+5e-14*x*y)*pad+1e-250};
}
B sq(const P& a){return dot(a,a);}
// Restrict a chart enlarged for stable differentiation back to its cell.
P restrict_to(P a,const Axis& x,const Axis& t){
    if(x.h.m==x.w.m && t.h.m==t.w.m)return a;
    B s=x.h.m==x.w.m?B(1):x.w*x.ih;
    B v=t.h.m==t.w.m?B(1):t.w*t.ih;
    B u=1;
    for(int i=0;i<N;i++){
        B d=u;
        for(int j=0;j<N;j++){a.put(i,j,d*a[i][j]);d=d*v;}
        u=u*s;
    }
    a.finish();return a;
}
P avet(const P& a){
    P b;
    for(int i=0;i<N;i++)for(int j=0;j<N;j+=2)b[i][0]+=a[i][j]/(j+1);
    b.e=a.e+5e-15*a.norm();b.finish();return b;
}
P primitive(const P& a,B w,P& initial){
    P y=initial;
    for(int i=0;i<N;i++)for(int j=0;j<N;j++){
        B b=w*a[i][j]/(j+1);
        y.put(i,0,B(y[i][0])+(j%2?-b:b));
        if(j+1<N)y.put(i,j+1,b);
        else y.e+=b.up();
    }
    y.e+=2*w.up()*a.e;y.finish();
    initial=initial+avet(a)*(2*w);
    return y;
}
