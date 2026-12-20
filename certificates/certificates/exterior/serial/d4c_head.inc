// d4c: certified upper bounds for the lift norms D_4 and D_R of the paper.
// Shared code below (to the line "end of shared code") is copied verbatim from tpc.cpp at commit 3ea993f.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <algorithm>
#include <ctime>
using namespace std;
static const double PI=3.14159265358979323846,PIU=3.1415926535897936,F0=33.1,R1=1600,R2=6400,RE=5e6;
static const double KL=11.72,KH=11.745,LL=23.44,LH=23.49;
struct I{double lo,hi;};
static inline I mk(double a,double b){return {a,b};}
static const double UP=4.5e-16,UL=1e-14;
static inline I wd(double a,double b){return {a-UP*fabs(a),b+UP*fabs(b)};}
static inline I wl(double a,double b){return {a-UL*fabs(a),b+UL*fabs(b)};}
static inline I operator+(I a,I b){return wd(a.lo+b.lo,a.hi+b.hi);}
static inline I operator-(I a,I b){return wd(a.lo-b.hi,a.hi-b.lo);}
static inline I operator*(I a,I b){double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return wd(min(min(p,q),min(r,s)),max(max(p,q),max(r,s)));}
static inline I isin(I a){double x=sin(a.lo),y=sin(a.hi);I r=wl(min(x,y),max(x,y));
  if(a.lo<PI/2&&a.hi>PI/2)r.hi=1;if(a.lo<-PI/2&&a.hi>-PI/2)r.lo=-1;return r;}           // a in [-pi-, pi+]
static inline I icos(I a){double x=cos(a.lo),y=cos(a.hi);I r=wl(min(x,y),max(x,y));if(a.lo<0&&a.hi>0)r.hi=1;
  if(a.hi>PI*(1-UP)||a.lo<-PI*(1-UP))r.lo=-1;return r;}                                  // a in [-pi-, pi+]
static inline I isin2h(I D){ // sin^2(D/2), D in [-2pi-, 2pi+]
  double x=sin(D.lo/2),y=sin(D.hi/2);x*=x;y*=y;I r=wl(min(x,y),max(x,y));if(D.lo<=0&&D.hi>=0)r.lo=0;
  if(D.lo<=-2*PI*(1-UP)||D.hi>=2*PI*(1-UP))r.lo=0;if((D.lo<PI&&D.hi>PI)||(D.lo<-PI&&D.hi>-PI))r.hi=1;return {max(0.,r.lo),min(1.,r.hi)};}
static inline I icos2h(I b){ // cos^2(b/2), b in [-pi-, pi+]
  double x=cos(b.lo/2),y=cos(b.hi/2);x*=x;y*=y;I r=wl(min(x,y),max(x,y));if(b.lo<=0&&b.hi>=0)r.hi=1;if(b.hi>=PI*(1-UP)||b.lo<=-PI*(1-UP))r.lo=0;return {max(0.,r.lo),min(1.,r.hi)};}
static inline double sinc(double x){x=fabs(x);return x<1e-4?1-x*x/6:sin(x)/x;}

// ---------------------------------------------------------------- the envelope
static const double AL[5]={1,.5085,5.2205,6.4201,5.8808},AA[5]={.5,1,1.5,1,1.5},BB[5]={.5,0,.5,1,.5};
static const double KWx[5]={1.1*0.002836,1.1*0.000545,1.1*0.004296,1.1*0.027554,1.1*0.004296};
static const double HS1=log(4.5/80)/log(20.),HS2=log(1/4.5)/log(80.);
static inline double hp(double d){return d<=.05?80*pow(d/.05,-.6):d<=1?4.5*pow(d,HS1):d<80?4.5*pow(d,HS2):1;}
static const double CK[5]={1,1.2,1.1,1,1.1};
static void hk(double d,double L,double h[5]){ // h_k(d, L): decreasing in d, increasing in L
  if(d>1.2e5){for(int k=0;k<5;k++)h[k]=CK[k];return;}
  double m=min(1.,L/900),e=exp(-d/20000),d1=max(d,1.);
  h[0]=max(1.,5*m*e);h[1]=d>102?1:max(1.,min(6.,4*pow(d,-.3)));
  h[2]=hp(d)*(d<1601?max(1.,40*m*pow(d1,-.5)):1.);double x=2500*m*pow(d1,-.3)*e*(d<1?max(1.,pow(d,-.6)):1.);
  h[3]=max(h[2],x);h[4]=h[2];for(int k=1;k<5;k++)if(k!=3)h[k]*=CK[k];}
static const double C60=13.2579; // >= 80*.05^.6 = 13.25782: hp(d) <= C60 d^-.6 on (0,1]
static void Hk(double L,double h[5]){ // h_k(d,L) <= H_k d^-.6 for 0 < d <= 1
  double m=min(1.,L/900);h[0]=max(1.,5*m);h[1]=7.2;h[2]=1.1*C60*max(1.,40*m);h[3]=max(C60*max(1.,40*m),2500*m);h[4]=h[2];}
static double P4[5]={1,0,0,0,0}; // psi_j(2j) for j = 0, 1/2, 1, 3/2, 2
static double ga[3],gb[3],gc[3]; // Lemma 1.3, gradient kernels A, B, C: (1/4pi)[a sqrt(pi k/2) R^-1/2 + b R^-1 + c k], k = KH
static double cA1,cA2,cPot,cB1,cB2,cC1,cC2,cD1,cD2; // Lemma 1.4, gradient kernels, k = KL
static double cE11,cE12,cE22a,cE22b,cEpot;          // Lemma 1.4, entries
static void consts(){
  double q=4*PI,k=KL,e=1/KL,k0=sqrt(PI/2),sp=sqrt(PI);
  P4[1]=sqrt(.5)*exp(-.5);P4[2]=exp(-1.);P4[3]=pow(1.5,1.5)*exp(-1.5);P4[4]=4*exp(-2.);
  double s=sqrt(PI*KH/2);
  ga[0]=1*s/q;ga[1]=2/q;ga[2]=1*KH/q; gb[0]=.5*s/q;gb[1]=3/q;gb[2]=2*KH/q; gc[0]=2*s/q;gc[1]=4/q;gc[2]=3*KH/q;
  cA1=(1+e)*k0/sqrt(k)/q;cA2=2*k0/sqrt(k)/q;cPot=1/(k*q);
  cB1=(2+e)*sp/q;cB2=2*(1+e)*sp/(k*q);            // B211 = d2E11
  cC1=(2.5+2*e)*sp/(k*q);cC2=sp/(k*q);            // B112 = d1E12, d2E22
  cD1=(2+e)*k0/sqrt(k)/q;cD2=k0/(k*sqrt(k)*q);    // C122 = d1E22
  cE11=(2+e)*k0/sqrt(k)/q;cE12=(1+e)*sp/(k*q);cE22a=k0/2/(k*sqrt(k)*q);cE22b=(1+e)*k0/(k*sqrt(k)*q);cEpot=1/(k*q);
}
struct Ps{double p0,ph,p1,p32,p2;};
static inline Ps psib(double tau){ // psi_j(max(tau,2j)) >= psi_j(t) for all t >= tau
  tau=min(tau,1400.);double t=tau/2,e=exp(-t);Ps p;
  p.p0=e;p.ph=t<.5?P4[1]:sqrt(t)*e;p.p1=t<1?P4[2]:t*e;p.p32=t<1.5?P4[3]:t*sqrt(t)*e;p.p2=t<2?P4[4]:t*t*e;
  const double f=1+1e-13;p.p0*=f;p.ph*=f;p.p1*=f;p.p32*=f;p.p2*=f;return p;}
struct KV{double A,B2,B1,C;}; // A = |d1E11| = |d2E12|; B2 = B211 = |d2E11|; B1 = B112 = |d1E12| = |d2E22|; C = C122 = |d1E22|
static inline KV L13(double R){double s=1/sqrt(R),i=1/R;
  return {ga[0]*s+ga[1]*i+ga[2],gb[0]*s+gb[1]*i+gb[2],gb[0]*s+gb[1]*i+gb[2],gc[0]*s+gc[1]*i+gc[2]};}
static inline KV L14(double R,const Ps&p){double i=1/R,i15=i*sqrt(i),i2=i*i,i25=i2*sqrt(i);
  return {cA1*i15*p.p0+cA2*i15*p.p1+cPot*i2, cB1*i*p.ph+cB2*i2*p.ph+cPot*i2, cC1*i2*p.ph+cC2*i2*p.p32+cPot*i2, cD1*i15*p.p0+cD2*i25*p.p2+cPot*i2};}
static inline KV kmin(KV a,KV b){return {min(a.A,b.A),min(a.B2,b.B2),min(a.B1,b.B1),min(a.C,b.C)};}
static inline KV Kbar(double R,double tau){if(!(R>0))return {INFINITY,INFINITY,INFINITY,INFINITY};KV k=L13(R);if(R>=.5)k=kmin(k,L14(R,psib(tau)));return k;}
struct EV{double e11,e12,e22;};
static inline EV Ebar(double R,double tau){Ps p=psib(tau);double i=1/R,i15=i*sqrt(i);
  return {cE11*sqrt(i)*p.p0+cEpot*i, cE12*i*p.ph+cEpot*i, cE22a*i15*p.p0+cE22b*i15*p.p1+cEpot*i};}
// ---------------------------------------------------------------- end of shared code
