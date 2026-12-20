// Far numbers q_f, q_a of Section 12 (F) for lambda in I: absolute values, sources |y| > R1, weights W(r) h_k(r, L) omega_k.  See Section 12.
// Derived from ./{far,far2}.cpp (second order on every cell; interval arithmetic with outward widening), with
// kappa an interval carrying its own derivative lane, the edge weights h_k, the cut at |y| = R1 and a partition of unity that keeps the x-centred chart off the circle.
// Build: g++ -std=c++17 -O3 -mavx2 -mfma -o far3 far3.cpp
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <ctime>
#include <cfenv>
#include <type_traits>
using namespace std;
static const double PI=3.14159265358979323846, F0=33.1, R1=1600, R2=6400, RE=5e6;
static double K0=11.72,K1=11.745;
struct I{double lo,hi;};
static inline I mk(double a,double b){return {a,b};}
static const double UP=4.5e-16; // > 4 unit roundoffs: every + - * / sqrt below is widened by this relative amount
static inline I wd(double a,double b){return {a-UP*fabs(a),b+UP*fabs(b)};}
static const double UL=1e-14; // relative widening of every libm call in an enclosure
static inline I wl(double a,double b){return {a-UL*fabs(a),b+UL*fabs(b)};}
static inline I expI(I L){return {L.hi>900?0:exp(-.5*L.hi)*(1-1e-13),exp(-.5*min(L.lo,900.))*(1+1e-13)};} // exp(-L/2), L >= 0, never underflows
static inline I operator+(I a,I b){return wd(a.lo+b.lo,a.hi+b.hi);}
static inline I operator-(I a,I b){return wd(a.lo-b.hi,a.hi-b.lo);}
static inline I operator*(double k,I a){return k>=0?wd(k*a.lo,k*a.hi):wd(k*a.hi,k*a.lo);}
static inline I operator*(I a,I b){double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return wd(min(min(p,q),min(r,s)),max(max(p,q),max(r,s)));}
static inline I pm(I a,I b){return wd(a.lo*b.lo,a.hi*b.hi);}            // both >= 0
static inline I pdv(I a,I b){return wd(a.lo/b.hi,a.hi/b.lo);}           // both >= 0
static inline I sdv(I a,I b){return wd(a.lo>=0?a.lo/b.hi:a.lo/b.lo,a.hi>=0?a.hi/b.lo:a.hi/b.hi);} // b > 0
static inline I sq(I a){double x=a.lo*a.lo,y=a.hi*a.hi;return a.lo>=0?wd(x,y):a.hi<=0?wd(y,x):wd(0,max(x,y));}
static inline double ab(I a){return max(-a.lo,a.hi);}
static inline I cap(I a,I b){I c={max(a.lo,b.lo),min(a.hi,b.hi)}; if(c.lo>c.hi){I d={c.hi,c.lo};return d;} return c;}
// ---- Bessel table: nodes 2^e(1+i/256), e=-12..24
static double (*HT)[3]; static const int HE0=-12,HE1=24,HN=9217; static const double SP=1.2533141373155003; // sqrt(pi/2)
static void loadH(const char*fn){HT=(double(*)[3])malloc(HN*24);FILE*f=fopen(fn,"rb");if(!f||fread(HT,24,HN,f)!=(size_t)HN){fprintf(stderr,"no table\n");exit(2);}fclose(f);}
static inline int hidx(double T){uint64_t b;memcpy(&b,&T,8);return (int)(int64_t)(b>>44)-((1023+HE0)<<8);}
static inline double node(int i){uint64_t b=((uint64_t)(i+((1023+HE0)<<8)))<<44;double T;memcpy(&T,&b,8);return T;}
static const bool PT=false;
// h0=sqrt(T)H0 increasing, h1=sqrt(T)H1 decreasing, h2=T(h1-h0) increasing
static inline void hh(I T,I&h0,I&h1,I&h2){
  int i=hidx(T.lo),j=hidx(T.hi)+1; if(i<0){fprintf(stderr,"T small %g\n",T.lo);exit(3);}
  if(PT&&j<HN){double a=node(i),b=node(j),w=(T.lo-a)/(b-a),s=sqrt(T.lo);auto L=[&](int k,double p){return exp((1-w)*log(HT[i][k])+w*log(HT[j][k]))*p;};
    double x=L(0,s),y=L(1,s),z=L(2,s*T.lo);h0={x,x};h1={y,y};h2={z,z};return;}
  if(i>=HN-1){i=HN-1;double a=node(i),s=sqrt(a);h0.lo=s*HT[i][0];h1.hi=s*HT[i][1];h2.lo=a*s*HT[i][2];}
  else{double a=node(i),s=sqrt(a);h0.lo=s*HT[i][0];h1.hi=s*HT[i][1];h2.lo=a*s*HT[i][2];}
  if(j>=HN-1){h0.hi=SP;h1.lo=SP;h2.hi=SP/2;}
  else{double a=node(j),s=sqrt(a);h0.hi=s*HT[j][0];h1.lo=s*HT[j][1];h2.hi=a*s*HT[j][2];}
  const double z=2e-15;h0.lo*=1-z;h0.hi*=1+z;h1.lo*=1-z;h1.hi*=1+z;h2.lo*=1-z;h2.hi*=1+z;
}
struct Tg{bool ctr;double r0,r1;int th;double a,b; I K,kr,u,r,Lx,Gx,thx,qx,sx,cx,Jx;};
struct Pt{I m,L,p,c,g,G;}; // m=|w|/r, L=lam s(w), p=s/|w|, c=w1/|w|, g=w2/|w|, G=g/u
static inline I isin(I a){ // a in [-5pi/2,5pi/2]
  double x=sin(a.lo),y=sin(a.hi);I r=wl(min(x,y),max(x,y));
  if(a.hi>=2.5*PI*(1-UP))r.hi=1;if(a.lo<=-2.5*PI*(1-UP))r.lo=-1;if(a.lo<=PI/2&&a.hi>=PI/2)r.hi=1;if(a.lo<=-PI/2&&a.hi>=-PI/2)r.lo=-1;if(a.hi>3*PI/2*(1-UP)&&a.lo<3*PI/2*(1+UP))r.lo=-1;if(a.lo<-3*PI/2*(1-UP)&&a.hi>-3*PI/2*(1+UP))r.hi=1;return r;}
static inline I icos(I a){double x=cos(a.lo),y=cos(a.hi);I r=wl(min(x,y),max(x,y));if(a.lo<0&&a.hi>0)r.hi=1;if((a.hi>PI*(1-UP)&&a.lo<PI*(1+UP))||(a.lo<-PI*(1-UP)&&a.hi>-PI*(1+UP)))r.lo=-1;if(a.hi>2*PI*(1-UP)||a.lo<-2*PI*(1-UP))r.hi=1;return r;}
static inline double sinc(double x){x=fabs(x);return x<1e-4?1-x*x/6:sin(x)/x;}
static inline I isincabs(I a){double h=max(fabs(a.lo),fabs(a.hi)),l=(a.lo<=0&&a.hi>=0)?0:min(fabs(a.lo),fabs(a.hi));if(h>PI+1e-9)return {-1,1};return {h>=PI?-1e-9:max(0.,sinc(h)*(1-1e-14)-1e-15),l>=PI?1e-9:min(1.,sinc(l)*(1+1e-14)+1e-15)};}
static inline I isin2h(I D){ // sin^2(D/2), D in [-2pi,2pi]
  double x=sin(D.lo/2),y=sin(D.hi/2);x*=x;y*=y;I r=wl(min(x,y),max(x,y));if((D.lo<=0&&D.hi>=0)||D.lo<=-2*PI||D.hi>=2*PI)r.lo=0;if((D.lo<=PI&&D.hi>=PI)||(D.lo<=-PI&&D.hi>=-PI))r.hi=1;return r;}
struct Cell{double b0,b1;int th;double a,b;}; // b=beta scaled radius; th: 1 = angle theta, 0 = q
static const double SL=1e-13;
static inline void angles(const Cell&C,const Tg&X,I&th,I&q){
  double s0=sqrt(X.kr.lo*C.b0),s1=sqrt(X.kr.hi*C.b1); if(PT)s1=s0;else{s0*=1-4*UP;s1*=1+4*UP;}
  auto d=[](I a,double x,double y){return wd(a.lo>=0?a.lo/y:a.lo/x,a.hi>=0?a.hi/x:a.hi/y);};
  if(C.th){th={C.a,C.b};q=wd(C.a>=0?C.a*s0:C.a*s1,C.b>=0?C.b*s1:C.b*s0);}
  else{q={C.a,C.b};th=d(q,s0,s1);if(th.lo < -PI || th.hi > PI)abort();}
}
static inline Pt own(const Cell&C,const Tg&X,I th,I q){
  Pt w;w.m={C.b0,C.b1};I s=sq(isin(0.5*th));I rr=wd(X.kr.lo*C.b0*(1-UP),X.kr.hi*C.b1*(1+UP));if(PT)rr.hi=rr.lo;
  w.p=2.*s;w.L=4.*pm(rr,s);if(!C.th)w.L=cap(w.L,pm(sq(q),sq(isincabs(0.5*th))));
  I ct=icos(th);w.c={-ct.hi,-ct.lo};w.g=isin(th);
  I iM=wd(1/sqrt(C.b1)*(1-UP),1/sqrt(C.b0)*(1+UP));
  I iu=wd(sqrt(X.kr.lo),sqrt(X.kr.hi));if(PT)iu.hi=iu.lo;else iu=wd(iu.lo,iu.hi);
  w.G=C.th?w.g*iu:iM*(q*isincabs(th));
  return w;}
static inline Pt other(const Cell&C,const Tg&X,I th,I q){
  Pt w;I be={C.b0,C.b1};
  I s=isin2h(X.thx-th);I d=wd(1-C.b1,1-C.b0);I m2=sq(d)+4.*pm(be,s);
  w.m={sqrt(m2.lo)*(1-SL),sqrt(m2.hi)*(1+SL)+1e-300};
  I ct=icos(th);I Re=X.cx-be*ct;Re.lo-=SL*(1+C.b1);Re.hi+=SL*(1+C.b1);
  I st=isin(th);I Im=X.sx-be*st;{double z=SL*(1+C.b1);Im.lo-=z;Im.hi+=z;}
  I rb=wd(sqrt(C.b0),sqrt(C.b1));I Jb=rb*(q*isincabs(th));I J=X.Jx-Jb;
  {double z=SL*(ab(X.Jx)+ab(Jb));J.lo-=z;J.hi+=z;}
  I iu=wd(sqrt(X.kr.lo),sqrt(X.kr.hi));if(PT)iu.hi=iu.lo;else iu=wd(iu.lo,iu.hi);
  J=cap(J,Im*iu);
  Im=cap(Im,J*X.u);                                              // same r in J and Im
  {I h2=sq(Re)+sq(Im);w.m.lo=max(w.m.lo,sqrt(h2.lo)*(1-SL));w.m.hi=min(w.m.hi,sqrt(h2.hi)*(1+SL)+1e-300);if(w.m.lo>w.m.hi)swap(w.m.lo,w.m.hi);}
  I kr=wd(X.kr.lo,X.kr.hi);if(PT)kr.hi=kr.lo;
  I L={0,1e300};
  I mp={max(0.,w.m.lo+Re.lo),w.m.hi+Re.hi}; if(Re.lo>=0)mp.lo=max(mp.lo,2*Re.lo);
  {double z=2*SL*(1+C.b1);mp.lo=max(0.,mp.lo-z);mp.hi+=z;}
  I J2=2.*sq(J); if(mp.hi>0)L.lo=J2.lo/mp.hi*(1-UP); if(mp.lo>0)L.hi=J2.hi/mp.lo*(1+UP);
  I mm={max(0.,w.m.lo-Re.hi),min(2*w.m.hi,w.m.hi-Re.lo)};
  if(Re.hi<0)mm.lo=max(mm.lo,-2*Re.hi);
  mm.lo=max(0.,mm.lo-2*SL*(1+C.b1));mm.hi+=2*SL*(1+C.b1);
  L=cap(L,2.*pm(kr,mm));w.L=L;
  if(w.m.lo<=0){w.p={0,2};w.c={-1,1};w.g={-1,1};w.G={-iu.hi,iu.hi};return w;}
  w.p=cap(pdv(L,2.*pm(kr,w.m)),mk(0,2));
  w.c=cap(cap(wd(w.p.lo-1,w.p.hi-1),sdv(mk(-Re.hi,-Re.lo),w.m)),mk(-1,1));
  w.G=sdv(J,w.m);w.g=cap(cap(sdv(Im,w.m),w.G*X.u),mk(-1,1));
  return w;}
static double TMIN=0.002,TFAR=1e11;
#ifdef RECUT
static const bool RCUT=true;
#else
static const bool RCUT=false;
#endif
static inline double mid(double a,double b){return .5*(a+b);}
static const int FX=FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW|FE_UNDERFLOW; // status flags that reject an accepted cell (the max and min of enclosed.h and vmin, vmax raise FE_INVALID on a NaN)
typedef double v8 __attribute__((vector_size(64)));
typedef long m8 __attribute__((vector_size(64)));
static inline void vnan(v8 a,v8 b){m8 m=(a!=a)|(b!=b);long s=0;for(int i=0;i<8;i++)s|=m[i];if(s)feraiseexcept(FE_INVALID);} // a NaN is rejected by the flag test
static inline v8 vmin(v8 a,v8 b){vnan(a,b);return a<b?a:b;}
static inline v8 vmax(v8 a,v8 b){vnan(a,b);return a>b?a:b;}
static inline v8 vabs(v8 a){return a>0?a:-a;}
struct V{v8 lo,hi;};
static const v8 Z4={0,0,0,0,0,0,0,0};
static inline V wv(v8 a,v8 b){return {a-UP*vabs(a),b+UP*vabs(b)};}
static inline V operator+(const V&a,const V&b){return wv(a.lo+b.lo,a.hi+b.hi);}
static inline V operator-(const V&a,const V&b){return wv(a.lo-b.hi,a.hi-b.lo);}
static inline V operator*(I a,const V&b){v8 p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return wv(vmin(vmin(p,q),vmin(r,s)),vmax(vmax(p,q),vmax(r,s)));}
static inline V operator*(double k,const V&b){return k>=0?wv(k*b.lo,k*b.hi):wv(k*b.hi,k*b.lo);}
struct D{I v;V d;};
static inline I sm(I a,I b){return a*b;}
static inline D operator+(const D&a,const D&b){return {a.v+b.v,a.d+b.d};}
static inline D operator-(const D&a,const D&b){return {a.v-b.v,a.d-b.d};}
static inline D operator*(const D&a,const D&b){return {a.v*b.v,a.v*b.d+b.v*a.d};}
static inline D operator*(double k,const D&a){return {k*a.v,k*a.d};}
static inline I con(double c,const I*){return {c,c};}
static inline D con(double c,const D*){return {{c,c},{Z4,Z4}};}
static inline I absN(I a){return a.lo>=0?a:a.hi<=0?mk(-a.hi,-a.lo):mk(0,max(-a.lo,a.hi));}
static inline D absN(const D&a){if(a.v.lo>=0)return a;if(a.v.hi<=0)return {{-a.v.hi,-a.v.lo},{-a.d.hi,-a.d.lo}};
  v8 h=vmax(vabs(a.d.lo),vabs(a.d.hi));return {{0,max(-a.v.lo,a.v.hi)},{-h,h}};}
static inline I sqN(I a){return sq(a);}
static inline D sqN(const D&a){return {sq(a.v),(2.*a.v)*a.d};}
static inline I val(I a){return a;} static inline I val(const D&a){return a.v;}
// power-type factors: value given, derivative = value * k * dlog
static double *K2T;
static void loadK(){K2T=(double*)malloc(HN*8);const char*p=getenv("K2TAB");FILE*f=fopen(p?p:"./k2tab.bin","rb");if(!f||fread(K2T,8,HN,f)!=(size_t)HN){fprintf(stderr,"no k2 table\n");exit(2);}fclose(f);}
static inline I hull(I a,I b){return {min(a.lo,b.lo),max(a.hi,b.hi)};}
static inline I isect(I a,I b){I c={max(a.lo,b.lo),min(a.hi,b.hi)};return c.lo<=c.hi?c:a;}
static inline I k2enc(I T){ // enclosure of k2 = T h2' on T:  -1 <= dlog k2/dlog T <= 1/2 , k2 <= h2/2, k2 <= .235/T
  int i=hidx(T.lo),j=hidx(T.hi)+1; I cap2={0,.2351/T.lo}; if(i<0||j>=HN)return cap2;
  double a=node(i),b=node(j),r=b/a*(1+1e-15),s=sqrt(r)*(1+1e-15),x=K2T[i],y=K2T[j];
  I e={max(x/r,y/s)*(1-1e-14),min(x*s,y*r)*(1+1e-14)};e.hi=min(e.hi,cap2.hi);return e;}
static inline I logI(I a){double x=log(a.lo),y=log(a.hi);return {x-UL*fabs(x)-1e-16,y+UL*fabs(y)+1e-16};}
struct H{I h0,h1,h2,k0,k1,k2;};
static inline H hall(I T){H h;hh(T,h.h0,h.h1,h.h2);
  auto ks=[&](I Q){h.k0=0.5*h.h0-h.h2;h.k1=h.h2-0.5*h.h1;if(h.k0.lo<0)h.k0.lo=0;if(h.k1.hi>0)h.k1.hi=0;h.k2=k2enc(Q);};ks(T);
  if(T.hi<T.lo*1.003&&T.lo<1e7){ // Taylor step from the node at or below T.lo, gradient enclosed on the hull
    int i=hidx(T.lo);double n=node(i),s=sqrt(n);const double z=2e-15;I N={n,T.hi},dl=logI({T.lo/n*(1-UP),T.hi/n*(1+UP)});dl.lo=max(0.,dl.lo);
    h.k2=k2enc(N); // the gradient is needed on the hull [n,T.hi]; k0,k1 from hh hold from node to node already
    auto pt=[&](double v,I k){I p=wd(v*(1-z),v*(1+z));return p+k*dl;};
    I a=pt(s*HT[i][0],h.k0),b=pt(s*HT[i][1],h.k1),c=pt(n*s*HT[i][2],h.k2);
    h.h0=isect(h.h0,a);h.h1=isect(h.h1,b);h.h2=isect(h.h2,c);ks(T);}
  return h;}
template<class N>struct Q{N m,im,iM,M,u,L,c,g,G,e,h0,h1,h2,iS,iSh;}; // a point w in the units of r
static inline void fill(Q<I>&q,const Pt&w,I kr,I u){ // values
  q.m=w.m;q.M=wd(sqrt(w.m.lo),sqrt(w.m.hi));q.im=wd(1/w.m.hi,1/w.m.lo);q.iM=wd(1/q.M.hi,1/q.M.lo);q.u=u;q.L=w.L;q.c=w.c;q.g=w.g;q.G=w.G;
  q.e=expI(w.L);H h=hall(pm(kr,w.m));q.h0=h.h0;q.h1=h.h1;q.h2=h.h2;
  q.iS=wd(1/(1+w.L.hi)*(1-UP),1/(1+w.L.lo)*(1+UP));q.iSh=wd(sqrt(q.iS.lo),sqrt(q.iS.hi));}
// dm = d log m, au = d alpha / u, dr = d log(kappa r) (r: reference length of this chart)
static inline void fill(Q<D>&q,const Pt&w,I kr,I u,const V&dm,const V&au,const V&dr){
  Q<I> a;fill(a,w,kr,u);H h=hall(pm(kr,w.m));
  q.m={a.m,a.m*dm};q.im={a.im,(-1.*a.im)*dm};q.M={a.M,(.5*a.M)*dm};q.iM={a.iM,(-.5*a.iM)*dm};q.u={u,(-.5*u)*dr};
  V dT=dr+dm;q.L={a.L,a.L*dT+(2.*(a.m*a.G))*au};q.c={a.c,(a.g*u)*au};q.g={a.g,((-1.*a.c)*u)*au};q.G={a.G,(-1.*a.c)*au+(.5*a.G)*dr};
  q.e={a.e,(-.5*a.e)*q.L.d};q.h0={a.h0,h.k0*dT};q.h1={a.h1,h.k1*dT};q.h2={a.h2,h.k2*dT};
  q.iS={a.iS,(-1.*sq(a.iS))*q.L.d};q.iSh={a.iSh,(-.5*(a.iSh*a.iS))*q.L.d};}
template<class N>struct Kr{N A1,A2,A3,B11,B12,B22,B21;};
template<class N>static inline Kr<N> kerN(const Q<N>&w){
  Kr<N> K;const N one=con(1,(N*)0);N um=w.u*w.im,eM=w.e*w.iM,eh1=eM*w.h1,dd=eh1-um,c2=w.c*um,gm=w.g*w.im,eMm=eM*w.im,eh0=eM*w.h0;
  N ch1=w.c*w.h1,ch2=w.c*w.h2,o2=(one-2.*sqN(w.c))*(dd*w.im),cgu=2.*((w.c*gm)*um),Lh0=.5*(w.L*w.h0);
  K.A1=absN(eM*(w.h0-ch1)+c2);
  K.A2=absN(w.G*eh1-gm);
  K.A3=absN(w.u*(eMm*(w.h2-.5*(w.L*w.h1)))+w.c*w.im);
  K.B11=absN(eh0*sqN(w.G)+o2);
  K.B12=absN(w.g*(eMm*(w.h2+Lh0+2.*ch1))-cgu);
  K.B22=absN(eMm*(.25*(sqN(w.u*w.L)*(w.im*w.h0))+2.*ch2)-o2);
  K.B21=absN((w.G*eM)*(w.h1*(one-2.*(c2*w.u))-w.c*w.h0)+cgu*w.u);
  return K;}
// ---------------------------------------------------------------- constants, weights, edge weights
static const double AL[5]={1,.5085,5.2205,6.4201,5.8808},AA[5]={.5,1,1.5,1,1.5},BB[5]={.5,0,.5,1,.5};
// the envelope of Section 3, fifth line: F0 |entry of E| + F0^2 KWx r^-1/2 W_k + dipole (DIP r^-2 on the entries, 2 DIP r^-3 on the gradients), and + .02 alpha_k W_k beyond R2; KWx = 1.1 k_i of REPLAY.md 4
static const double KWx[5]={1.1*0.002836,1.1*0.000545,1.1*0.004296,1.1*0.027554,1.1*0.004296},DIP=7;
static bool FAIL=false;static double GOAL=1,PW=0,TC=0.1,LW=0.9;static const long NMAX=9000000;static const double PIU=3.1415926535897936;
static double PAO=.005; // PA for "out" targets (env PAO, default .005): PA, PB enter only the partition of unity psi and the skip tests built on it, so any 0<PA<PB is valid; PA changes only the cost
static double PA=.15,PB=.6; // the x-centred chart has weight 0 where |y|-R1 <= PA|z| and may have weight 1 only where |y|-R1 >= PB|z|
static const I I1={1,1},I0={0,0};
static inline V vec(I a,I b,I c,I d,I e){V r;r.lo=v8{a.lo,b.lo,c.lo,d.lo,e.lo,0,0,0};r.hi=v8{a.hi,b.hi,c.hi,d.hi,e.hi,0,0,0};return r;}
static inline V hullV(const V&a,const V&b){return {vmin(a.lo,b.lo),vmax(a.hi,b.hi)};}
static inline I maxN(I a,I b){return {max(a.lo,b.lo),max(a.hi,b.hi)};}
static inline I minN(I a,I b){return {min(a.lo,b.lo),min(a.hi,b.hi)};}
static inline D maxN(const D&a,const D&b){if(a.v.lo>=b.v.hi)return a;if(b.v.lo>=a.v.hi)return b;return {maxN(a.v,b.v),hullV(a.d,b.d)};}
static inline D minN(const D&a,const D&b){if(a.v.hi<=b.v.lo)return a;if(b.v.hi<=a.v.lo)return b;return {minN(a.v,b.v),hullV(a.d,b.d)};}
static inline I powI(I a,double p){return p>=0?wl(pow(a.lo,p),pow(a.hi,p)):wl(pow(a.hi,p),pow(a.lo,p));} // a > 0
static inline I powN(I a,double p){return powI(a,p);}
static inline D powN(const D&a,double p){return {powI(a.v,p),(p*powI(a.v,p-1))*a.d};}
static inline I nexpN(I a,double c){return wl(a.hi>1.2e5?0:exp(-a.hi*c),exp(-a.lo*c));}                // exp(-c a)
static inline D nexpN(const D&a,double c){I e=nexpN(a.v,c);return {e,(-c*e)*a.d};}
static inline I invN(I a){return wd(1/a.hi,1/a.lo);}
static inline D invN(const D&a){I i=invN(a.v);return {i,(-1.*sq(i))*a.d};}
// hp: broken line in log-log through (.05,80),(1,4.5),(80,1), slope -.6 below .05, constant 1 beyond 80
static const double HS1=log(4.5/80)/log(20.),HS2=log(1/4.5)/log(80.);
static inline double hp(double d){return d<=.05?80*pow(d/.05,-.6):d<=1?4.5*pow(d,HS1):d<80?4.5*pow(d,HS2):1;}
static inline I hpI(I d,I&E){double lo=0,hi=-9;auto t=[&](double a,double b,double e){if(d.hi>=a*(1-1e-12)&&d.lo<=b*(1+1e-12)){lo=min(lo,e);hi=max(hi,e);}};
  t(0,.05,-.6);t(.05,1,HS1);t(1,80,HS2);t(80,1e300,0);E={lo-1e-14,hi>=0?0:hi+1e-14};return wl(hp(d.hi)*(1-1e-13),hp(d.lo)*(1+1e-13));}
static inline I hpN(I d){I E;return hpI(d,E);}
static inline D hpN(const D&d){I E;I h=hpI(d.v,E);return {h,(E*pdv(h,d.v))*d.d};}
static const double CK[5]={1,1.2,1.1,1,1.1}; // constant factors of h_k
// h_k as functions of d = |y|-R1 and L = lam s(y); strip: d = w fixed, mean over 0 < d < w of the singular ones (they are ~ d^-.6 there)
template<class N>static inline bool edge(const N&d,const N&L,bool strip,N h[5]){
  const N one=con(1,(N*)0);if(val(d).lo>1.2e5){for(int k=0;k<5;k++)h[k]=con(CK[k],(N*)0);return true;}  // every candidate below is < 1 there
  N m=minN(one,(1/900.)*L),e=strip?one:nexpN(d,1/20000.),d1=maxN(d,one);
  h[0]=maxN(one,5.*(m*e));
  h[1]=val(d).lo>102?one:maxN(one,minN(con(6,(N*)0),4.*powN(d,-.3)));
  h[2]=hpN(d);if(val(d).lo<1601)h[2]=h[2]*maxN(one,40.*(m*powN(d1,-.5)));
  N x=2500.*((m*powN(d1,-.3))*e);if(val(d).lo<1)x=x*maxN(one,powN(d,-.6));
  h[3]=maxN(h[2],x);h[4]=h[2];
  if(strip)for(int k=2;k<5;k++)h[k]=(2.5*(1+1e-4))*h[k];
  for(int k=1;k<5;k++)if(k!=3)h[k]=CK[k]*h[k];
  return false;}
// W(rho) = (rho/R2)^PW below R2, rho/R2 up to RE, constant beyond; given d log rho
static inline double Wf(double x){return x<=R2?(PW==0?1:PW==1.5?x/R2*sqrt(x/R2):pow(x/R2,PW)):min(x,RE)/R2;}
static inline I WN(I rho,const I&){return wl(Wf(rho.lo),Wf(rho.hi));}
static inline D WN(I rho,const V&dl){I w=wl(Wf(rho.lo),Wf(rho.hi));double a=9,b=-9;auto t=[&](double x,double y,double e){if(rho.hi>=x&&rho.lo<=y){a=min(a,e);b=max(b,e);}};
  t(0,R2,PW);t(R2,RE,1);t(RE,1e300,0);return {w,(mk(a,b)*w)*dl};}
// second weight of the same pass (rows 6..11): the factor gf(rho) = min(1,(rho/R2)^PG) of the annulus rows, used for |x| <= R2
static double PG=1.5,GOAL2=.92;static int NR=6;static bool BOTH=false;
static inline double gf(double x){return x>=R2?1:PG==1.5?x/R2*sqrt(x/R2):pow(x/R2,PG);}
static inline I gN(I rho,const I&){return wl(gf(rho.lo),gf(rho.hi));}
static inline D gN(I rho,const V&dl){I w=wl(gf(rho.lo),gf(rho.hi));double a=rho.hi>=R2?0:PG,b=rho.lo<=R2?PG:0;return {w,(mk(a,b)*w)*dl};}
static Tg target(double r0,double r1,int thf,double a,double b,bool ctr){
  Tg X;X.ctr=ctr;double kc=sqrt(K0*K1);X.K=ctr?mk(kc*(1-1e-15),kc*(1+1e-15)):mk(K0,K1);X.r0=r0;X.r1=r1;X.r={r0,r1};X.th=thf;X.a=a;X.b=b;X.kr=pm(X.K,X.r);X.u=wd(1/sqrt(X.kr.hi),1/sqrt(X.kr.lo));
  Cell C={1,1,thf,a,b};angles(C,X,X.thx,X.qx);Pt o=own(C,X,X.thx,X.qx);X.sx=isin(X.thx);X.cx=icos(X.thx);X.Jx=X.qx*isincabs(X.thx);X.Lx=o.L;X.Gx=o.G;return X;}
static Tg UNIT,UNITc;static double PREF[5];
struct Gq{};
template<class N>struct Cst{N k1,C,lam,row[5];double k2;}; // constants with their powers of kappa
static inline void kpow(I K,double c,double p,I&o){o=(c*(1+0.))*powI(K,p);}
static inline void kpow(I K,double c,double p,D&o){I v=c*powI(K,p);o={v,vec(I0,I0,I0,I0,p*v)};}
static double RW[12]={1,1,1,1,1,1,1,1,1,1,1,1}; // weight of the error of each row in the mesh control (small for rows with room to spare); steering only, no bound depends on it
template<class N>static Cst<N> mkC(I K){Cst<N> c;const double f=F0/(2*PI);kpow(K,f,.5,c.k1);kpow(K,f,1,c.C);kpow(K,2,1,c.lam);c.k2=f*(1+1e-15);const int d[5]={0,0,1,1,1};for(int k=0;k<5;k++)kpow(K,1,d[k]-AA[k],c.row[k]);return c;}
static Cst<I> CI,CIc;static Cst<D> CD;
// Euclidean norm of the two axial derivatives of E e_1, in common units.
static inline I colnorm(I x,I y){
  I v=sq(x)+sq(y);return wd(sqrt(v.lo),sqrt(v.hi));}
static inline D colnorm(const D&x,const D&y){
  I r=colnorm(x.v,y.v),U=mk(0,1);
  I a=r.lo>0?cap(U,pdv(x.v,r)):U,b=r.lo>0?cap(U,pdv(y.v,r)):U;
  return {r,a*x.d+b*y.d};}
// |y|^2 lambda Phi_i[W h omega](y): ind: the class slack (present beyond R2 only) is counted
template<class N>static inline void src(const Cst<N>&c,const Kr<N>&K,const Q<N>&w,const N&W,const N h[5],const N&ri,N P[2],bool ind){
  N m32=w.m*w.M,iSM=w.iSh*w.M,a2=AL[2]*h[2],a3=AL[3]*h[3],a4=AL[4]*h[4],a0=AL[0]*h[0],a1=AL[1]*h[1],a=(c.k1*a2)*(K.A1*iSM);
  N norm2=colnorm(K.B11,K.B12);
  P[0]=a+c.k2*(a3*(K.A2*(w.iS*w.m)))+(c.k1*a0)*(norm2*(w.iSh*m32))+(c.C*a1)*(K.B21*w.m);
  P[1]=a+(c.k2*(a4*(K.A2*iSM))+(c.k1*a1)*(K.B11*w.m))*ri+(c.k1*a0)*(norm2*(w.iSh*m32));
  N rt=ri*w.iM,f2=c.lam*w.iS,f3=c.lam*(w.iSh*rt),e[5];
  for(int k=0;k<5;k++){e[k]=(F0*F0*KWx[k]*(1+1e-14))*rt;if(ind)e[k]=e[k]+con(.02*AL[k]*(1+1e-14),(N*)0);}
  N s02=e[0]*a2+e[2]*a0;
  N r2=rt*rt,r3=(r2*rt)*w.iSh,dp=r3*(a2+2.*a0)+(2.*(r2*r2))*a1,lD=DIP*c.lam; // r^2 (d W_2 a2 + d W_3 a3 + 2d/r (W_0 a0 + W_1 a1)), d = r^-2
  P[0]=(P[0]+f2*(s02+e[1]*a3+e[3]*a1)+lD*(dp+(r2*w.iS)*a3))*W;
  P[1]=(P[1]+f2*s02+f3*(e[1]*a4+e[4]*a1)+lD*(dp+r3*a4))*W;}
template<class N>static inline void rowsN(const Kr<N>&K,const Q<N>&z,const N&Sh,N o[6][2]){
  N S=Sh*Sh,b11=K.B11*Sh,b12=K.B12*Sh;
  o[0][0]=K.A1*Sh;o[0][1]=z.u*(K.A2*Sh);o[1][0]=K.A2;o[1][1]=K.A3;o[2][0]=b11;o[2][1]=b12;o[5][0]=b12;o[5][1]=K.B22*Sh;
  o[3][0]=K.B21*S;o[3][1]=z.u*(K.B11*S);o[4][0]=b11;o[4][1]=b12;}
struct Cs{double cen[12],U[12],G3[12],G4[12],G5[12],ey1,ey2,ex3,ex4,ex5,w1,w2;};
struct Job{Tg X,Xc;double h3,h4,h5,w;}; // target cell, its centre; w: width of the strip at the circle
struct AccS{double CE[12],U[12],G3[12],G4[12],G5[12],EY[12],EX3[12],EX4[12],EX5[12];long n;};
// kinds: 0 y-chart |y| = b r ; 1 z-chart |z| = b r ; 2 y-chart |y| = b ; 3 the strip R1 <= |y| <= R1+w in chart 2 ; 4 as 0, turning with the target
// ROT (targets near the circle): in kinds 2,3,4 the angular coordinate is phi = angle(y)-angle(x) (mode th only): the source turns with the target, so the
// fine scale of K(x-y) (wake width (|z|/kappa)^(1/2) with |z| ~ |x|-R1) does not enter the dependence on the target angle
static bool ROT=false;
static inline bool unsc(int kind){return kind==2||kind==3;}
static inline bool rotk(int kind){return ROT&&kind>=2;}
static inline const Tg& ownT(int kind,const Tg&X){return unsc(kind)?(X.ctr?UNITc:UNIT):X;}
static inline void angy(const Cell&C,const Tg&O,const Tg&X,I th,I&ty,I&qy){ // angle of y = angle(x)+phi, brought back to [-pi,pi] when the whole interval is outside; qy = ty (kappa |y|)^(1/2)
  ty=X.thx+th;if(ty.lo>PI)ty=ty-mk(2*3.1415926535897931,2*3.1415926535897936);else if(ty.hi<-PI)ty=ty+mk(2*3.1415926535897931,2*3.1415926535897936);
  qy=ty*wd(sqrt(O.kr.lo*C.b0),sqrt(O.kr.hi*C.b1));}
static inline Pt otherR(const Cell&C,const Tg&X,I ph){ // z/r = e^{i theta_x} (A + i B), A = 1 - b cos phi, B = - b sin phi
  Pt w;I be={C.b0,C.b1};const double z=SL*(1+C.b1);
  I s=isin2h(ph);I d=wd(1-C.b1,1-C.b0);I m2=sq(d)+4.*pm(be,s);w.m={sqrt(m2.lo)*(1-SL),sqrt(m2.hi)*(1+SL)+1e-300};
  I A=d+2.*pm(be,s),B=(-1.*be)*isin(ph);A.lo-=z;A.hi+=z;B.lo-=z;B.hi+=z;
  I iu=wd(sqrt(X.kr.lo),sqrt(X.kr.hi));
  I Re=A*X.cx-B*X.sx,Im=A*X.sx+B*X.cx,J=cap(A*X.Jx+(X.cx*B)*iu,Im*iu);Im=cap(Im,J*X.u);
  {I h2=sq(Re)+sq(Im);w.m.lo=max(w.m.lo,sqrt(h2.lo)*(1-SL));w.m.hi=min(w.m.hi,sqrt(h2.hi)*(1+SL)+1e-300);if(w.m.lo>w.m.hi)swap(w.m.lo,w.m.hi);}
  I L={0,1e300},mp={max(0.,w.m.lo+Re.lo),w.m.hi+Re.hi};if(Re.lo>=0)mp.lo=max(mp.lo,2*Re.lo);mp.lo=max(0.,mp.lo-2*z);mp.hi+=2*z;
  I J2=2.*sq(J);if(mp.hi>0)L.lo=J2.lo/mp.hi*(1-UP);if(mp.lo>0)L.hi=J2.hi/mp.lo*(1+UP);
  I mm={max(0.,w.m.lo-Re.hi),min(2*w.m.hi,w.m.hi-Re.lo)};if(Re.hi<0)mm.lo=max(mm.lo,-2*Re.hi);mm.lo=max(0.,mm.lo-2*z);mm.hi+=2*z;
  I kr=wd(X.kr.lo,X.kr.hi);L=cap(L,2.*pm(kr,mm));w.L=L;
  if(w.m.lo<=0){w.p={0,2};w.c={-1,1};w.g={-1,1};w.G={-iu.hi,iu.hi};return w;}
  w.p=cap(pdv(L,2.*pm(kr,w.m)),mk(0,2));w.c=cap(cap(wd(w.p.lo-1,w.p.hi-1),sdv(mk(-Re.hi,-Re.lo),w.m)),mk(-1,1));
  w.G=sdv(J,w.m);w.g=cap(cap(sdv(Im,w.m),w.G*X.u),mk(-1,1));return w;}
static bool geo(const Cell&C,const Tg&X,int kind,Pt&o,Pt&w,I&th,I&q,Cell&B){
  const Tg&O=ownT(kind,X);angles(C,O,th,q);
  if(rotk(kind)){I ty,qy;angy(C,O,X,th,ty,qy);o=own(C,O,ty,qy);}else o=own(C,O,th,q);
  B=C;if(unsc(kind)){B.b0=C.b0/X.r1*(1-UP);B.b1=C.b1/X.r0*(1+UP);}
  w=rotk(kind)?otherR(B,X,th):other(B,X,th,q);return true;}
static inline I Tw(I m,const Pt&p){return pm(m,wd(1+p.L.lo,1+p.L.hi));}
static inline I smst(I s){auto f=[](double t){return t<=0?0.:t>=1?1.:t*t*(3-2*t);};return {max(0.,f(s.lo)-1e-14),min(1.,f(s.hi)+1e-14)};}
static inline I smN(I s,const I&){return smst(s);}
static inline D smN(I s,const V&ds){I c={max(0.,min(1.,s.lo)),max(0.,min(1.,s.hi))};
  I g={-1e-14+6*(1-1e-14)*min(c.lo*(1-c.lo),c.hi*(1-c.hi)),(c.lo<=.5&&c.hi>=.5)?1.5:1e-14+6*(1+1e-14)*max(c.lo*(1-c.lo),c.hi*(1-c.hi))};return {smst(s),g*ds};}
// geometry of a cell that both the skip test and the partition of unity need
struct Pu{I rho,d,zz,Ty,Tz;double dmin;};
static inline Pu pgeo(const Tg&X,int kind,const Pt&o,const Pt&w,const Cell&B){
  Pu p;const bool isz=kind==1;p.rho=isz?pm(X.r,w.m):unsc(kind)?o.m:pm(X.r,o.m);p.zz=pm(X.r,isz?o.m:w.m);
  I my=isz?w.m:mk(B.b0,B.b1);p.Ty=Tw(my,isz?w:o);p.Tz=Tw(isz?o.m:w.m,isz?o:w);
  p.d=wd(p.rho.lo-R1,p.rho.hi-R1);p.dmin=isz?PA*p.zz.lo*(1-1e-12):0;p.d.lo=max(p.d.lo,p.dmin);p.d.hi=max(p.d.hi,p.d.lo);p.rho.lo=max(p.rho.lo,R1);p.rho.hi=max(p.rho.hi,p.rho.lo);return p;}
static void __attribute__((noinline)) evalc(const Cell&C,const Job&J,int kind,const Pt&o,const Pt&w,I th,I q,const Cell&B,Cs&R,bool der,const Cell&Cc,bool ind){
  const bool isz=kind==1,strip=kind==3;const double h1=C.b1>C.b0?log1p((C.b1-C.b0)/C.b0)*(1+1e-14):0,h2=C.b-C.a,vol=h1*h2*(1+1e-12);
  auto common=[&](auto*tag,const Cell&C,const Tg&X,const Pt&o,const Pt&w,I th,I q,const Cell&B,const auto&K,auto out[12]){
    typedef typename remove_reference<decltype(*tag)>::type N;constexpr bool dv=is_same<N,D>::value;
    const Tg&O=ownT(kind,X);I be={B.b0,B.b1},isb=wd(1/sqrt(B.b1),1/sqrt(B.b0)),iSC=wd(1/sqrt(C.b1),1/sqrt(C.b0));
    Pu g=pgeo(X,kind,o,w,B);I sT=0.5*I1+(0.5/LW)*(logI(g.Ty)-logI(g.Tz));
    const double LB=log(PB/PA);I dz=strip?I0:pdv(g.d,g.zz);I sd=strip?I0:(1/LB)*logI((1/PA)*dz);
    I Jv=C.th?I1:unsc(kind)?wd(1/sqrt(X.K.hi*C.b1),1/sqrt(X.K.lo*C.b0)):pm(isb,X.u);
    if(isz)Jv=pm(Jv,pm(sq(be),wd(1/(w.m.hi*w.m.hi),1/(w.m.lo*w.m.lo))));
    I riv=!unsc(kind)?wd(1/sqrt(X.r1),1/sqrt(X.r0)):I1,Lx=wd(1+X.Lx.lo,1+X.Lx.hi),Shx=wd(sqrt(Lx.lo),sqrt(Lx.hi)),dx=wd(X.r0-R1,X.r1-R1);
    Q<N> qo,qw;N Jn,psi,ri,Sh,W,Wx,gy,gx,dy,dX,LX,h[5],hx[5];
    if constexpr(!dv){fill(qo,o,O.kr,O.u);fill(qw,w,X.kr,X.u);Jn=Jv;psi=strip?I0:smst(sT)*smst(sd);ri=riv;Sh=Shx;W=WN(g.rho,I0);Wx=WN(X.r,I0);if(NR>6){gy=gN(g.rho,I0);gx=gN(X.r,I0);}dy=strip?mk(J.w,J.w):g.d;dX=dx;LX=X.Lx;}
    else{
      const V Z={Z4,Z4};I iu=wd(1/X.u.hi,1/X.u.lo),iuO=unsc(kind)?wd(1/O.u.hi,1/O.u.lo):iu;
      V dr=vec(I0,I0,I1,I0,I0),dk=vec(I0,I0,I0,I0,I1),dR=vec(I0,I0,I1,I0,I1),dlo=vec(I1,I0,I0,I0,I0),dlb=unsc(kind)?dlo-dr:dlo;const bool rot=rotk(kind);
      I tbu=C.th?th*iu:isb*q,mt=-.5*tbu,mq=-.5*X.qx;
      V dtb=C.th?vec(I0,iu,I0,I0,I0):unsc(kind)?vec(mt,isb,I0,I0,mt):vec(mt,isb,mt,I0,mt);
      V dtx=X.th?vec(I0,I0,I0,iu,I0):vec(I0,I0,mq,I1,mq);
      if(unsc(kind)){I tO=-.5*(iSC*q);V da=C.th?vec(I0,iuO,I0,I0,I0):vec(tO,iSC,I0,I0,tO);if(rot)da=da+wd(1/sqrt(X.r1),1/sqrt(X.r0))*dtx;fill(qo,o,O.kr,O.u,dlo,da,dk);}
      else fill(qo,o,O.kr,O.u,dlb,rot?dtx+dtb:dtb,dR);   // rot: dtb is d phi/u
      I del=rot?-1.*th:X.thx-th,sh=sq(isin(.5*del)),du=(rot||X.th||C.th)?del*iu:X.qx-tbu,sdl=du*isincabs(mk(max(del.lo,-PI),min(del.hi,PI)));
      if(del.lo<-PI||del.hi>PI)sdl=isect(mk(-iu.hi,iu.hi),mk(-1e300,1e300));
      I im2=wd(1/(w.m.hi*w.m.hi),1/(w.m.lo*w.m.lo)),omb=wd(1-B.b1,1-B.b0);omb=mk(omb.lo-1e-16,omb.hi+1e-16);
      I A=(omb+2.*(be*sh))*im2,Bc=(be*(omb-2.*sh))*im2,Sn=(be*sdl)*im2,u2=pm(X.u,X.u);   // (1-b cos d)/m^2, b(cos d-b)/m^2, b sin d/(u m^2)
      V dm=(u2*Sn)*(rot?-1.*dtb:dtx-dtb)-Bc*dlb,au=(rot?dtx:A*dtx)+Sn*dlb-Bc*dtb;
      fill(qw,w,X.kr,X.u,dm,au,dR);
      V dmy=isz?dm:dlb,dmz=isz?dlb:dm;const Q<D>&y=isz?qw:qo;const Q<D>&z=isz?qo:qw;
      V ly=dmy+y.iS.v*y.L.d,lz=dmz+z.iS.v*z.L.d,dro=unsc(kind)?dlo:dr+dmy;   // d log T_y, d log T_z, d log rho
      dy=strip?con(J.w,(D*)0):D{g.d,g.rho*dro};
      if(strip)psi=con(0,(D*)0);else{V lzz=dr+dmz,ld=wd(1/g.d.hi,1/g.d.lo)*dy.d;psi=smN(sT,(0.5/LW)*(ly-lz))*smN(sd,(1/LB)*(ld-lzz));}
      V dJ=C.th?Z:unsc(kind)?-.5*(dlo+dk):-.5*(dlb+dR);if(isz)dJ=dJ+2.*dlb-2.*dm;
      Jn={Jv,Jv*dJ};ri={riv,!unsc(kind)?(-.5*riv)*dr:Z};
      LX={X.Lx,X.Lx*dR+(2.*X.Gx)*dtx};Sh={Shx,(.5*wd(1/Shx.hi,1/Shx.lo))*LX.d};
      W=WN(g.rho,dro);Wx=WN(X.r,dr);if(NR>6){gy=gN(g.rho,dro);gx=gN(X.r,dr);}dX={dx,X.r*dr};
    }
    const Q<N>&y=isz?qw:qo;const Q<N>&z=isz?qo:qw;Kr<N> kz=kerN(z),ky=kerN(y);N P[2],k[6][2];
    edge(dy,y.L,strip,h);src(K,ky,y,W,h,ri,P,ind);rowsN(kz,z,Sh,k);edge(dX,LX,false,hx);
    N wt=Jn*(isz?psi:con(1,(N*)0)-psi);P[0]=P[0]*wt;P[1]=P[1]*wt;
    N tw[5];for(int i=0;i<5;i++)if(i!=4)tw[i]=K.row[i]*invN(Wx*hx[i]);tw[4]=K.row[4]*invN(Wx*hx[4]);
    for(int i=0;i<6;i++)out[i]=(k[i][0]*P[0]+k[i][1]*P[1])*tw[i==5?2:i];
    if(NR>6){N f=gy*invN(gx);for(int i=0;i<6;i++)out[6+i]=out[i]*f;}
  };
  I c[12];{Pt oc,wc;I tc,qc;Cell Bc;geo(Cc,J.Xc,kind,oc,wc,tc,qc,Bc);if(wc.m.lo<=0||K0*J.Xc.r0*wc.m.lo<3e-4){der=false;for(int i=0;i<NR;i++)c[i]={0,0};}else common((I*)0,Cc,J.Xc,oc,wc,tc,qc,Bc,CIc,c);}
  I p[12];common((I*)0,C,J.X,o,w,th,q,B,CI,p);
  R.ey1=R.ey2=R.ex3=R.ex4=R.ex5=0;R.w1=R.w2=0;D f[12];if(der)common((D*)0,C,J.X,o,w,th,q,B,CD,f);
  for(int i=0;i<NR;i++){double pf=PREF[i%6==5?2:i%6]*vol,plain=p[i].hi*pf,best=plain,g3=0,g4=0,g5=0,e1=(p[i].hi-c[i].lo)*pf,e2=0,e3=0,e4=0,e5=0;R.cen[i]=c[i].hi*pf;
    if(der){v8 g=.5*(f[i].d.lo+f[i].d.hi),rd=.5*(f[i].d.hi-f[i].d.lo)*(1+1e-12)+1e-8*vabs(g); // the last term also covers the rounding of the signed sums
      double a1=(strip?2*(fabs(g[0])+rd[0]):rd[0])*h1*.25*pf,a2=rd[1]*h2*.25*pf,a3=rd[2]*J.h3*.5*pf,a4=rd[3]*J.h4*.5*pf,a5=rd[4]*J.h5*.5*pf,U=c[i].hi*pf+a1+a2+a3+a4+a5;
      if(U<plain){best=U;g3=g[2]*pf;g4=g[3]*pf;g5=g[4]*pf;e1=a1;e2=a2;e3=a3;e4=a4;e5=a5;}
      R.w1=max(R.w1,RW[i]*(fabs(g[0])+rd[0])*h1*pf);R.w2=max(R.w2,RW[i]*(fabs(g[1])+rd[1])*h2*pf);
    }
    R.U[i]=best;R.G3[i]=g3;R.G4[i]=g4;R.G5[i]=g5;e1*=RW[i];e2*=RW[i];R.ey1=max(R.ey1,e1);R.ey2=max(R.ey2,e2);R.ex3=max(R.ex3,e3*RW[i]);R.ex4=max(R.ex4,e4*RW[i]);R.ex5=max(R.ex5,e5*RW[i]);}
}
static double TAU2=1e-7,TAU0=1e-5,NZC=2e5;static long NZ=0; // split source cells; far too many of them: the target cell is too wide (sources near it are refined without end), give up and split it
static void ad2(const Cell&C,const Job&J,AccS&A,int kind,int dep){
  if(FAIL)return;const Tg&X=J.X;I th,q;Pt o,w;Cell B;if(!geo(C,X,kind,o,w,th,q,B))return;
  const bool isz=kind==1,strip=kind==3;const Tg&O=ownT(kind,X);Pu g;bool ind=true;
  {g=pgeo(X,kind,o,w,B);const double eL=exp(LW)*(1+1e-12);ind=g.rho.hi>=R2;
#ifdef RECUT
    if(g.rho.hi<RE)return; // q_e, eps_e: sources |y| >= RE only; a cell inside |y| < RE contributes nothing, a cell across RE counts whole
#endif
   
    if(isz){if(g.rho.hi-R1<=PA*g.zz.lo*(1-1e-10)||g.Tz.lo>=g.Ty.hi*eL)return;}
    else if(!strip&&g.Ty.lo>=g.Tz.hi*eL&&g.d.lo>=PB*g.zz.hi*(1+1e-10))return;}
  double db=C.b1-C.b0,lt=log1p(db/C.b0),da=C.b-C.a,kr=K1*O.r0,ac=rotk(kind)?max(fabs(X.thx.lo+C.a),fabs(X.thx.hi+C.b)):max(fabs(C.a),fabs(C.b)),be=sqrt(B.b0*B.b1);
  double s=sqrt(kr*C.b0),qa=C.th?ac*s:ac,dq=C.th?da*s:da,m=max(w.m.lo,.25*(w.m.lo+w.m.hi)),Ts=sqrt(m*(1+w.L.lo)),sb=sqrt(be);
  // radial motion sweeps across the wake axis at the rate of the sine of the angle (not the angle) behind the circle; these widths only steer the splitting
  const double aa=rotk(kind)?min(fabs(X.thx.lo+C.a),fabs(X.thx.hi+C.b)):min(fabs(C.a),fabs(C.b)),qr=C.th?(ac>PI/2&&ac<3.2?(aa>PI/2?PI-aa:1)*s:qa):qa;
  double own_a=dq*(1+qa)/(1+.25*qa*qa)+(C.th?da:0.),et=be*lt/m+.5*sb*max(0.,qr)*lt/Ts,ea=sb*dq/Ts+be*(C.th?da:da/s)/m,wr=lt+et,wa=own_a+ea;
  bool split=dep<90&&(w.m.lo<=1e-12||wr>3||wa>3);
  if(split&&++NZ>NZC*sqrt(max(1.,1e-3/TAU2))){FAIL=true;return;}
  if(!split){
    if(w.m.lo<=0||K0*X.r0*min(w.m.lo,unsc(kind)?w.m.lo:o.m.lo)<3e-4||db<=0||A.n>NMAX){if(getenv("DBG")&&!FAIL)fprintf(stderr,"fail kind %d dep %d cell %.9g %.9g th%d %g %g m %g %g n %ld\n",kind,dep,C.b0,C.b1,C.th,C.a,C.b,w.m.lo,w.m.hi,A.n);FAIL=true;return;}
    Cs R;double bc=sqrt(C.b0*C.b1),ce=mid(C.a,C.b);const double z=1e-15*(fabs(C.a)+fabs(C.b));Cell Cc={bc*(1-1e-15),bc*(1+1e-15),C.th,ce-z,ce+z}; // contains the exact centre
    A.n++;evalc(C,J,kind,o,w,th,q,B,R,wr<1.5&&wa<1.5&&(strip||g.d.lo>0),Cc,ind); // the second-order form needs d log(|y|-R1), so no contact with the circle
    double ey=R.ey1+R.ey2,ex=R.ex3+R.ex4+R.ex5;
    if(dep<90&&ey>TAU2&&(ey>0.3*ex||wr+wa>1)&&!(strip&&R.ey1>R.ey2&&wr<.2&&wa<.2&&R.w1>R.w2)){split=true;if(wr<1.5&&wa<1.5&&R.w1+R.w2>0){wr=R.w1;wa=R.w2;}}
    else{FPG_USE(R);if(fetestexcept(FX)){if(getenv("DBG")&&!FAIL)fprintf(stderr,"fp flag %x kind %d cell %.9g %.9g th%d %g %g m %g %g\n",fetestexcept(FX),kind,C.b0,C.b1,C.th,C.a,C.b,w.m.lo,w.m.hi);FAIL=true;return;}
      for(int i=0;i<NR;i++){A.CE[i]+=R.cen[i];A.U[i]+=R.U[i];A.G3[i]+=R.G3[i];A.G4[i]+=R.G4[i];A.G5[i]+=R.G5[i];A.EY[i]+=ey;A.EX3[i]+=R.ex3;A.EX4[i]+=R.ex4;A.EX5[i]+=R.ex5;}return;}
  }
  if(wr>=wa&&!strip){double h=sqrt(C.b0*C.b1);ad2({C.b0,h,C.th,C.a,C.b},J,A,kind,dep+1);ad2({h,C.b1,C.th,C.a,C.b},J,A,kind,dep+1);}
  else{double h=mid(C.a,C.b);ad2({C.b0,C.b1,C.th,C.a,h},J,A,kind,dep+1);ad2({C.b0,C.b1,C.th,h,C.b},J,A,kind,dep+1);}
}
static void band2(double b0,double b1,const Job&J,AccS&A,int kind){
  const Tg&O=ownT(kind,J.X);double s0=sqrt(K0*O.r0*b0),th=0;
  if(rotk(kind)){for(double n=.5/s0;th<.2;n=n*1.6+.2/s0){n=min(n,.2);ad2({b0,b1,1,th,n},J,A,kind,0);ad2({b0,b1,1,-n,-th},J,A,kind,0);th=n;}}
  else if(s0>3){double Q=0.25*s0,qs=0;for(double n=0.5;;n=n*1.6+0.2){double q1=min(n,Q);ad2({b0,b1,0,qs,q1},J,A,kind,0);ad2({b0,b1,0,-q1,-qs},J,A,kind,0);qs=q1;if(q1>=Q)break;}
    const int ns=kind==3?1:min(8.,ceil(log(b1/b0)/.04));const double t0=Q/s0;  // strips up to the common angle t0
    for(int i=0;i<ns;i++){double x=i?b0*pow(b1/b0,double(i)/ns):b0,y=i==ns-1?b1:b0*pow(b1/b0,double(i+1)/ns),q1=t0*sqrt(K1*O.r1*y)*(1+1e-12);
      ad2({x,y,0,Q,q1},J,A,kind,0);ad2({x,y,0,-q1,-Q},J,A,kind,0);}
    th=t0*(1-1e-12);}
  while(th<PI){double n=th+max(0.5*th,0.2);if(PI-n<0.1)n=PIU;ad2({b0,b1,1,th,n},J,A,kind,0);ad2({b0,b1,1,-n,-th},J,A,kind,0);th=n;}
}
// |z| <= de and |y| >= Y (see Section 12): upper bounds en[k] of the five rows
static void ends3(const Tg&X,double b0,double en[10]){
  const double de=b0*X.r1*(1+1e-12),eta=de/X.r0,bx=4*eta,lm=2*K1;if(K1*de>.02||eta>1e-3||X.r0-R1<=2*de){FAIL=true;return;}
  Cell C={1,1,X.th,X.a,X.b};Pt o=own(C,X,X.thx,X.qx);double rk=sqrt(X.kr.hi);
  o.m=wd(1-eta*(1+1e-9),1+eta*(1+1e-9));o.L=wd(max(0.,o.L.lo-2*lm*de*(1+1e-9)),o.L.hi+2*lm*de*(1+1e-9));o.c=wd(max(-1.,o.c.lo-bx),min(1.,o.c.hi+bx));o.g=wd(max(-1.,o.g.lo-bx),min(1.,o.g.hi+bx));o.p=wd(max(0.,o.p.lo-bx),min(2.,o.p.hi+bx));o.G=wd(o.G.lo-bx*rk,o.G.hi+bx*rk);
  Q<I> q;fill(q,o,X.kr,X.u);Kr<I> k=kerN(q);I h[5],hx[5],P[2];I dy=wd(X.r0-R1-de*(1+1e-9),X.r1-R1+de*(1+1e-9));edge(dy,o.L,false,h);edge(wd(X.r0-R1,X.r1-R1),X.Lx,false,hx);
  I ri=wd(1/sqrt(X.r1),1/sqrt(X.r0)),W=WN(wd(X.r0-de,X.r1+de),I0),Wx=WN(X.r,I0);src(CI,k,q,W,h,ri,P,wd(0,X.r1+de).hi>=R2);
  const double Y=TFAR*X.r0*(1-1e-9),zz=K0*Y*(1-1e-9),rz=sqrt(zz),tk[5]={3.9/rz,2.3/zz,5.4*K1/(zz*rz),4.8*K1/zz,5.4*K1/(zz*rz)};
  const double JY=PI/sqrt(K0)*2/sqrt(Y)*(log(4.1*sqrt(K1*Y))+1),FA=1.2*(24*2*K1*F0/(4*PI)+2*K1)*RE/R2;  // needs Y > 1e9 (h <= 1.2, small slack terms)
  const double gn=gf(X.r1+de)/gf(X.r0)*(1+1e-12),gq=1/gf(X.r0)*(1+1e-12);
  for(int i=0;i<5;i++){double t=pow(1+X.r1,AA[i])*pow(1+X.Lx.hi,BB[i])/AL[i]/(Wx.lo*hx[i].lo);
    const double near=(i<2?.0045:1.725)*de*(P[0].hi+P[1].hi)/((X.r0-de)*(X.r0-de))*t*(RCUT&&wd(0,X.r1+de).hi<RE?0:1),far=(i==2?sqrt(2.):1)*tk[i]/(4*PI)*FA*JY*t;
    en[i]=(near+far)*(1+1e-10);en[5+i]=(near*gn+far*gq)*(1+1e-10);}}
static bool INIT=false;
struct Ev2{bool ok;double E,E2,ey,e3,e4,e5,row[10],ce[10];long n;};
static double DSC=1.5,DSW=.3; // the |y|-fixed charts end at |y|-R1 = DSW (|x|-R1)
static double FW=2;
static double RRO=3000; // targets with r0 < RRO use the turning charts
static Ev2 eval2(double r0,double r1,int th,double a,double b,double tau){
  feclearexcept(FX);if(!INIT){UNIT=target(1,1,1,0,0,false);UNITc=target(1,1,1,0,0,true);CI=mkC<I>(UNIT.K);CIc=mkC<I>(UNITc.K);CD=mkC<D>(UNIT.K);INIT=true;}
  FAIL=false;NZ=0;TAU2=tau;NR=BOTH&&r0<R2?12:6;Job J;J.X=target(r0,r1,th,a,b,false);double rc=sqrt(r0*r1);J.Xc=target(rc*(1-1e-15),rc*(1+1e-15),th,max(0.,mid(a,b)*(1-1e-15)),mid(a,b)*(1+1e-15),true);
  J.h3=r1>r0?log1p((r1-r0)/r0)*(1+1e-13):0;J.h4=(b-a)*(1+1e-13);J.h5=log(K1/K0)*(1+1e-13);for(int k=0;k<5;k++)PREF[k]=pow((1+r0)/r0,AA[k])/(4*PI*AL[k])*(1+1e-14);
  // any 0 < PA < PB is valid: for targets far outside the wake the x-centred chart starts close to the circle, so that sources whose wake meets the target cell are taken at fixed z
  const bool out=th||mid(a,b)>(r0<4000?20:8);PA=out?PAO:.15;PB=4*PA;DSW=out?min(.3,max(.02,DSC*(r1-r0)/(r0-R1))):.3;ROT=r0<RRO;
  const Tg&X=J.X;if(fetestexcept(FX))FAIL=true;AccS A;memset(&A,0,sizeof A);const double d0=r0-R1;J.w=(R1+min(.0499999999,d0/64))-R1;
  // rings: log width .35, wider (FW) beyond 100 r where the integrand is small; any subdivision is valid
  auto rad=[&](double x,double y,int kind){while(x<y&&!FAIL){double z=x*exp((kind<2&&x>=100)?FW:.35);if(z>y*.9)z=y;band2(x,z,J,A,kind);x=z;if(getenv("DBG3"))fprintf(stderr,"rad kind %d to %.4g n %ld ey3 %.4f U3 %.4f\n",kind,x,A.n,A.EY[3],A.U[3]);}};
  band2(R1,R1+J.w,J,A,3);const bool D3=getenv("DBG3");if(D3)fprintf(stderr,"strip n %ld ey %.4f ex %.4f %.4f\n",A.n,A.EY[2],A.EX3[2],A.EX4[2]);
  const double dsw=DSW*d0;double d=J.w;while(d<min(500.,dsw)&&!FAIL){band2(R1+d,R1+2*d,J,A,2);d*=2;if(D3)fprintf(stderr,"d %g n %ld ey %.4f ex %.4f %.4f U %.4f\n",d,A.n,A.EY[2],A.EX3[2],A.EX4[2],A.U[2]);}
  double rc2=min(max(TC*X.r0,2.2*R1),R1+dsw);rad(R1+d,rc2,2);double bs=max(rc2,R1+d)/X.r1*(1-1e-12);if(ROT){double b4=max(bs,min(1.3,1+3*d0/X.r0));rad(bs,b4,4);bs=b4;}rad(bs,TFAR*(1+1e-12),0);
  const double bz=TMIN/(K1*X.r0)*(1-1e-12);rad(bz,TFAR+2,1);
  double en[10];ends3(X,bz,en);
  Ev2 e;e.ok=!FAIL;e.n=A.n;e.E=e.E2=0;e.ey=e.e3=e.e4=e.e5=0;if(FAIL)return e;
  double t[12];for(int i=0;i<NR;i++){double g3=fabs(A.G3[i])*J.h3*.5,g4=fabs(A.G4[i])*J.h4*.5,g5=fabs(A.G5[i])*J.h5*.5;
    t[i]=(A.U[i]+g3+g4+g5)*(1+1e-7);e.ey=max(e.ey,A.EY[i]);e.e3=max(e.e3,A.EX3[i]+g3);e.e4=max(e.e4,A.EX4[i]+g4);e.e5=max(e.e5,A.EX5[i]+g5);}
  for(int k=0;k<10;k++){e.row[k]=e.ce[k]=0;if(k>=5&&NR==6)continue;int i=k%5,o=k/5*6;e.row[k]=(i==2?hypot(t[o+2],t[o+5])*(1+1e-15):t[o+i])+en[k];e.ce[k]=i==2?hypot(A.CE[o+2],A.CE[o+5]):A.CE[o+i];
    if(k<5)e.E=max(e.E,e.row[k]);else e.E2=max(e.E2,e.row[k]);}
  if(getenv("DBG2"))fprintf(stderr,"ends %.1e %.1e %.1e %.1e %.1e\n",en[0],en[1],en[2],en[3],en[4]);
  FPG_USE(e);if(fetestexcept(FX)){if(getenv("DBG"))fprintf(stderr,"fp flag in the final sums\n");e.ok=false;}
  return e;}
static long NC2=0,NE2=0;static double EM2=0,EM3=0;
// certify max_k row_k < GOAL on one target cell, splitting the target or refining the mesh, whichever the error terms call for
static double TL=1e-5; // mesh tolerance that served the last certified cell; a starting value only
static long NEM=0,NFEW=35000; // margin is spent on a coarser mesh while a cell takes more than NFEW evaluations, then on wider cells
// 17 Dec: WF is not narrowed by the mesh error ey (independent of the cell width; it drove a geometric collapse of the widths), and cells are at least 1e-7 max(1,b) wide
static int NSP=0;static double WF=1,R3=0; // splits of the target angle since the last reset, proposed factor of the angular width, largest share of the slack taken by the radial step (they steer the cell sizes only)
static bool drive2(double r0,double r1,int th,double a,double b,int dep,double tau){
  double pey=1e300;for(;;){Ev2 e=eval2(r0,r1,th,a,b,tau);NE2+=e.n;const double ex=max(e.E-GOAL,e.E2-GOAL2); // excess over the two goals
    if(getenv("DBG"))fprintf(stderr,"%*s%.9g %.9g %d %g %g tau %.1e E %.4f ey %.4f e3 %.4f e4 %.4f e5 %.4f n %ld ok %d t %.1f\n",dep,"",r0,r1,th,a,b,tau,e.E,e.ey,e.e3,e.e4,e.e5,e.n,e.ok,double(clock())/CLOCKS_PER_SEC);
    double sm=1e300,sl[10];const int nk=NR>6?10:5;if(e.ok)for(int k=0;k<nk;k++){sl[k]=max(.01,(k<5?GOAL:GOAL2)-e.ce[k]);sm=min(sm,sl[k]);}
    if(e.ok&&e.E<GOAL&&e.E2<GOAL2){NEM=max(NEM,e.n);{double f=1-.7*ex/e.ey;TL=min(TAU0,e.n<NFEW?tau:tau*min(4.,f*f));}{
      R3=max(R3,e.e3/sm);WF=min(WF,max(.5,min(min(1.6,max(1.,.7*sm/e.ey+.3)),(e.n<NFEW?.65*max(.1*sm,sm-e.e3):.27*sm)/e.e4)));
      for(int i=0;i<12;i++)RW[i]=1;if(!getenv("NORW"))for(int i=0;i<NR;i++)RW[i]=max(.02,pow(sm/sl[(i%6==5?2:i%6)+i/6*5],1.));}
      NC2++;EM2=max(EM2,e.E);EM3=max(EM3,e.E2);printf("C %.17g %.17g %d %.17g %.17g %.5f %.5f %ld %.1e |",r0,r1,th,a,b,e.E,e.E2,e.n,tau);for(int k=0;k<(NR>6?10:5);k++)printf(" %.4f",e.row[k]);printf("\n");fflush(stdout);return true;}
    if(tau<1e-9||dep>24){printf("FAILED %.17g %.17g %d %.17g %.17g E %.5f tau %.1e\n",r0,r1,th,a,b,e.E,tau);fflush(stdout);return false;}
    double tx=e.e3+e.e4;bool split=!e.ok||tx>4*e.ey||e.ey-1.2*ex<.3*sm;
    if(split&&tx<0.004&&e.ok)split=false;
    const bool wide=e.ok&&e.ey>.85*pey&&ex>0;pey=e.ey;if(wide)split=true; // a finer mesh no longer helps: the target cell is wider than the wakes that cross it
    if(!split){double f=1-1.2*ex/e.ey;tau*=max(.04,min(.6,pow(max(f,.1),2.3)));continue;}
    bool sr=wide?false:e.ok?e.e3>=e.e4:(dep&1);
    if(sr){double m=R1+sqrt((r0-R1)*(r1-R1));return drive2(r0,m,th,a,b,dep+1,tau)&drive2(m,r1,th,a,b,dep+1,tau);}
    NSP++;double m=mid(a,b);return drive2(r0,r1,th,a,m,dep+1,tau)&drive2(r0,r1,th,m,b,dep+1,tau);}
}
// targets r0 <= |x| <= r1, upper half plane; radial step the smaller of (ratio-1)|x| and DR (|x|-R1)
static double DR=.25;
static double DQ=.08; // width of the q cells (relative beyond 1)
static bool sweep2(double r0,double r1,double ratio){
  bool ok=true;for(double x=r0,y;x<r1;x=y){y=x+min((ratio-1)*x,DR*(x-R1));R3=0;if(y>r1-.2*(y-x))y=r1;
    // cell widths adapt: wider after a cell certified at once with margin, narrower after a split
    double Qx=0.25*sqrt(K0*x),q=0,wt=.05;static double wq0=DQ,TL0=0;double wq=wq0;if(TL0)TL=TL0;
    auto go=[&](int th,double a,double b,double&w){NSP=0;WF=1.6;NEM=0;ok&=drive2(x,y,th,a,b,0,TL);w=max(1e-7*max(1.,b),min((b-a)*(NSP?min(WF,.8)/(1<<min(NSP,2)):WF),w*1.6));};
    while(q<Qx){double n1=q+min(wq,max(.3,.3*q));if(n1>Qx)n1=Qx;bool f=q==0;go(0,q,n1,wq);q=n1;if(f){wq0=wq;TL0=TL;}}
    double t=Qx/sqrt(K1*y)*(1-1e-12);wt=max(wq,1.)/sqrt(K1*y);
    while(t<PI){double n1=t+min(min(wt,.3),.15*t);if(n1>PI-.05)n1=PIU;go(1,t,n1,wt);t=n1;}
    if(getenv("DBG4"))fprintf(stderr,"strip %.9g %.9g DR %.3f R3 %.3f cells %ld evals %ld cpu %.0f\n",x,y,DR,R3,NC2,NE2,double(clock())/CLOCKS_PER_SEC);
    DR=min(.4,DR*max(.6,min(1.5,.33/max(R3,.01))));}
  return ok;}
int main(int c,char**v){if(getenv("PAO"))PAO=atof(getenv("PAO"));if(getenv("PW"))PW=atof(getenv("PW"));if(getenv("DR"))DR=atof(getenv("DR"));loadH(getenv("HTAB")?getenv("HTAB"):"./htab.bin");loadK();if(getenv("TAU0"))TAU0=atof(getenv("TAU0"));if(getenv("DSC"))DSC=atof(getenv("DSC"));if(getenv("GOAL2")){BOTH=true;GOAL2=atof(getenv("GOAL2"));}
  if(getenv("DQ"))DQ=atof(getenv("DQ"));if(getenv("TL"))TL=atof(getenv("TL"));
  if(getenv("NZC"))NZC=atof(getenv("NZC")); // 17 Dec: the give-up cap on source splits per target cell (steering and cost only)
  if(getenv("FW"))FW=atof(getenv("FW"));if(getenv("RRO"))RRO=atof(getenv("RRO"));
  if(getenv("KC")){K0=K1=atof(getenv("KC"));}
  // 17 Dec: chk GOAL < cells : re-evaluates each printed cell 'C r0 r1 th a b E E2 n tau | ...' of a finished run at its own tau, with the
  // row weights replayed as drive2 sets them after each certified cell (steering only); prints the cell again if it meets the goals, else FAILED.
  if(!strcmp(v[1],"chk")){GOAL=atof(v[2]);clock_t t=clock();bool ok=true;char ln[4096];
    while(fgets(ln,sizeof ln,stdin)){double r0,r1,a,b,E0,E1,tau;int th;long n0;if(sscanf(ln,"C %lf %lf %d %lf %lf %lf %lf %ld %lf",&r0,&r1,&th,&a,&b,&E0,&E1,&n0,&tau)!=9)continue;
      Ev2 e=eval2(r0,r1,th,a,b,tau);NE2+=e.n;
      if(!(e.ok&&e.E<GOAL&&e.E2<GOAL2)){ok=false;printf("FAILED %.17g %.17g %d %.17g %.17g E %.5f tau %.1e\n",r0,r1,th,a,b,e.E,tau);fflush(stdout);continue;}
      double sm=1e300,sl[10];const int nk=NR>6?10:5;for(int k=0;k<nk;k++){sl[k]=max(.01,(k<5?GOAL:GOAL2)-e.ce[k]);sm=min(sm,sl[k]);}
      for(int i=0;i<12;i++)RW[i]=1;if(!getenv("NORW"))for(int i=0;i<NR;i++)RW[i]=max(.02,pow(sm/sl[(i%6==5?2:i%6)+i/6*5],1.));
      NC2++;EM2=max(EM2,e.E);EM3=max(EM3,e.E2);printf("C %.17g %.17g %d %.17g %.17g %.5f %.5f %ld %.1e |",r0,r1,th,a,b,e.E,e.E2,e.n,tau);for(int k=0;k<nk;k++)printf(" %.4f",e.row[k]);printf("\n");fflush(stdout);}
    printf("END %s CHK PAO %g PW %g GOAL %g K %.6f %.6f cells %ld max %.5f %.5f evals %ld cpu %.0f\n",ok&&NC2>0?"OK":"NOT-OK",PAO,PW,GOAL,K0,K1,NC2,EM2,EM3,NE2,double(clock()-t)/CLOCKS_PER_SEC);return ok&&NC2>0?0:1;}
  if(!strcmp(v[1],"sweep")||!strcmp(v[1],"one")){GOAL=atof(v[2]);clock_t t=clock();
    bool ok=v[1][0]=='s'?sweep2(atof(v[3]),atof(v[4]),atof(v[5])):drive2(atof(v[3]),atof(v[4]),atoi(v[5]),atof(v[6]),atof(v[7]),0,TAU0);
    printf("END %s PAO %g PW %g GOAL %g K %.6f %.6f range %s %s cells %ld max %.5f %.5f evals %ld cpu %.0f\n",ok?"OK":"NOT-OK",PAO,PW,GOAL,K0,K1,v[3],v[4],NC2,EM2,EM3,NE2,double(clock()-t)/CLOCKS_PER_SEC);return ok?0:1;}
  if(!strcmp(v[1],"iv")){double tau=atof(v[2]);for(int i=6;i+1<c;i+=2){clock_t t0=clock();Ev2 e=eval2(atof(v[3]),atof(v[4]),atoi(v[5]),atof(v[i]),atof(v[i+1]),tau);
    printf("%s-%s %s-%s ok%d E %.5f %.5f ey %.4f e3 %.4f e4 %.4f e5 %.4f rows %.4f %.4f %.4f %.4f %.4f cen %.4f %.4f %.4f %.4f %.4f n %ld %.2fs\n",v[3],v[4],v[i],v[i+1],e.ok,e.E,e.E2,e.ey,e.e3,e.e4,e.e5,e.row[0],e.row[1],e.row[2],e.row[3],e.row[4],e.ce[0],e.ce[1],e.ce[2],e.ce[3],e.ce[4],e.n,double(clock()-t0)/CLOCKS_PER_SEC);}}
  return 0;
}
