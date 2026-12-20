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

// ================================================================ d4c proper
// D_4 := sup_{|x|>R1,k} ||phi_x - L phi_x||_{L4(1<r<R1)} / (G w~_k)(x),  D_R := sup ½||(phi_x - L phi_x)/(r(1+ln r))||_{L2(1<r<R1)} / (G w~_k)(x).
// phi_x(z) = K(x-z); w = x - z ranges over D(x,R1).  Lift split: |phi - L phi| <= (1-chi)|phi| + |z| Y |chi'|, Y = sup_{|z|<=2}|phi_x|.
static const double CL4=3.6983, CL2=1.3111;          // ||r chi'||_{L4(1<r<2)} = 3.698211; ½||chi'/(1+ln r)||_{L2(1<r<2)} = 1.311010 (|z| wH(z) = 1/(1+ln|z|))
static const double RU=1+1e-12, RD=1-1e-12;
static double DMIN=1600.001-1600, DS=.01, RINF=1e7;            // d_min, delta_s of the small-d lemma; rho_inf of the far tail
static int NTH=64, NRMIN=4, NY=16; static double QR=1.1;
static inline double Uf(double t){ // e^t K0(t) <= U(t), U decreasing
  if(!(t>0))return INFINITY; return min(sqrt(PI/(2*t)),sqrt(2.)+exp(-t)*log1p(1/t))*RU;}
struct AD{double ca,c2l,c2h,sa,bl,bh,mneg,om,tm,cl,ch,sl,sh;}; // |c|max, c^2 range, |sigma|max, beta=1+c range, max(0,-c), max|1-2c^2|
static AD angd(double f0,double f1){ // folded w-angle a' in [f0,f1] c [0,pi], w = |w|(-cos a', sin a'), c = w1/|w| = -cos a'
  I F=mk(f0,f1);I co=icos(F);AD a{};double cl=-co.hi,ch=-co.lo;a.ca=max(fabs(cl),fabs(ch));
  a.c2l=(cl<=0&&ch>=0)?0:pow(min(fabs(cl),fabs(ch)),2)*RD;a.c2h=min(1.,a.ca*a.ca*RU);
  I si=isin(F);a.sa=min(1.,max(fabs(si.lo),fabs(si.hi)));I b=isin2h(F);a.bl=2*b.lo*RD;a.bh=min(2.,2*b.hi*RU);
  a.cl=cl;a.ch=ch;a.sl=max(0.,si.lo);a.sh=min(1.,si.hi);
  a.mneg=max(0.,-cl);a.om=max(fabs(1-2*a.c2l),fabs(1-2*a.c2h))*RU;return a;}
static inline void fold(double u0,double u1,double&f0,double&f1){ // image of [u0,u1] c [-pi,2pi] under the even, 2pi-periodic fold onto [0,pi]
  auto g=[](double u){return u<0?-u:(u>PI?2*PI-u:u);};double a=g(u0),b=g(u1);f0=min(a,b);f1=max(a,b);
  if(u0<0&&u1>0)f0=0;if(u0<PI&&u1>PI)f1=PI;if(u0<-PI||u1>2*PI){f0=0;f1=PI;} f0=max(0.,f0-4e-15);f1=min(f1+4e-15,PIU);}
// ---------------------------------------------------------------- rigorous table of P0 = t e^t K0(t), X = t e^t K1(t), Q = X - P0
// t <= 9: ascending series (A&S 9.6.13, 9.6.11, 9.6.10) in interval arithmetic, 30 terms + tail; t > 9: Hankel expansion (DLMF 10.40.2)
// with the remainder between 0 and the first neglected term (DLMF 10.40(ii), nu = 0, 1, l >= 1). P0, X increase and Q decreases in t.
static const double TG0=1e-3,TGQ=1.001;static int NG=0;static vector<double> TG,P0L,P0H,XL,XH,QL,QH;
static inline I sc(I a,double c){return a*mk(c,c);}
static inline I idv(double c){double v=1/c;return wl(v,v);}  // 1/c for a positive double c
static void besq(double t,I&P0,I&X,I&Q){
  const I g=mk(0.5772156649015318,0.5772156649015339);I tt=mk(t,t),one=mk(1,1);
  if(t<=9){I y=sc(tt*tt,.25),term=one,term1=one,sI0=one,sI1=one,sH=mk(0,0),H=mk(0,0),sP=one-sc(g,2);
    int N=30;for(int k=1;k<=N;k++){term=term*y*idv((double)k*k);term1=term1*y*idv((double)k*(k+1));H=H+idv(k);
      sI0=sI0+term;sH=sH+H*term;sI1=sI1+term1;sP=sP+(sc(H,2)+idv(k+1)-sc(g,2))*term1;}
    double rho=20.25/(31.*31.),tb=term.hi*(2*H.hi+3)*2/(1-rho)*1.01;I tl=mk(0,tb); // successive-term ratio <= y/(k+1)^2 <= rho, H_{N+j} <= H_N+j/(N+1), sum the geometric first moment
    sI0=sI0+tl;sH=sH+tl;sI1=sI1+tl;sP=sP+tl;
    double lv=log(t/2);I L=wl(lv,lv)+mk(-1e-16,1e-16),ex=wl(exp(t),exp(t));
    I K0=sH-(L+g)*sI0,I1=sc(tt,.5)*sI1,K1=idv(t)+L*I1-sc(tt,.25)*sP;
    P0=tt*ex*K0;X=tt*ex*K1;Q=X-P0;return;}
  int l=(int)min(30.,max(1.,floor(2*t)));I it=idv(t),pw=one,a0=one,a1=one,S0=one,S1=one,Sd=mk(0,0);
  for(int k=1;k<=l;k++){pw=pw*it;a0=a0*mk(-(2.*k-1)*(2*k-1),-(2.*k-1)*(2*k-1))*idv(8.*k);a1=a1*mk(4-(2.*k-1)*(2*k-1),4-(2.*k-1)*(2*k-1))*idv(8.*k);
    I t0=a0*pw,t1=a1*pw;if(k<l){S0=S0+t0;S1=S1+t1;Sd=Sd+(a1-a0)*pw;}
    else{auto hull0=[&](I x){return mk(min(0.,x.lo),max(0.,x.hi));};I r0=hull0(t0),r1=hull0(t1);S0=S0+r0;S1=S1+r1;Sd=Sd+r1-r0;}}
  double sq=sqrt(PI*t/2);I s=wl(sq,sq);P0=s*S0;X=s*S1;Q=s*Sd;}
static void btab(){double t=TG0;while(t<2e9){I p,x,q;besq(t,p,x,q);TG.push_back(t);P0L.push_back(p.lo);P0H.push_back(p.hi);XL.push_back(x.lo);XH.push_back(x.hi);
  QL.push_back(max(0.,q.lo));QH.push_back(q.hi);t*=TGQ;}NG=TG.size();}
static inline int jdn(double t){int j=(int)(log(t/TG0)/log(TGQ));j=max(0,min(NG-1,j));while(j>0&&TG[j]>t)j--;while(j+1<NG&&TG[j+1]<=t)j++;return j;} // TG[j] <= t
// bounds over t in [tl,th]: P0 in [P0l,P0h], X in [Xl,Xh], Q in [Ql,Qh]; false if outside the table
static inline bool btl(double tl,double th,double&P0l,double&P0h,double&Xl,double&Xh,double&Ql,double&Qh){
  if(!(tl>=TG0)||!(th<TG[NG-1]))return false;int i=jdn(tl),j=jdn(th);if(TG[j]<th)j++;
  P0l=P0L[i];P0h=P0H[j];Xl=XL[i];Xh=XH[j];Ql=QL[j];Qh=QH[i];return true;}
struct PV{double A,B,C,e1,e2,Dm,B1,B2,e11,e22;}; // 4pi|w| x (A,B,C) bounds (Lemma 1.3' gradient forms); 4pi x entry bounds e1 (E11,E22), e2 (E12)
static PV pval(const AD&a,double tl,double th){ // t = kappa|w| in [tl,th], th > 0, tl >= 0
  double Eh=min(1.,exp(-tl*a.bl)*RU),El=th*a.bh>128?0:exp(-th*a.bh)*RD;
  double tuc=min(min(tl>0?th*Uf(tl):INFINITY,sqrt(PI*th/2)),th*(sqrt(2.)+log1p(1/th)))*RU; // t e^t K0 <= tuc
  double Xh=th<=PI/8?1+th:(1+sqrt(PI*th/2)*RU-PI/8*RD)*RU; // X' <= min(1, sqrt(pi/(8t))) => X <= 1 + int_0^t
  double TU=Eh*tuc*RU,TV=Eh*Xh*RU;                                                       // tu <= TU, tv = E X <= TV
  double Xl=1;if(tl>0){double in=1-2*tl*log1p(.5/tl)*RU;Xl=1+max(0.,tl*in-1e-15*tl);}          // X >= X(tl) >= 1 + tl X'(tl)
  double P0l=0,P0h,Xl2,Xh2,Ql2=0,Qh2=1;bool tb=btl(tl,th,P0l,P0h,Xl2,Xh2,Ql2,Qh2);                // the rigorous table, where it applies
  double Ut=tl>0?Uf(tl):INFINITY;                                                            // e^t K0 <= Ut (U bound)
  if(tb){tuc=min(tuc,P0h);Xh=min(Xh,Xh2);Xl=max(Xl,Xl2);TU=Eh*tuc*RU;TV=Eh*Xh*RU;Ut=min(Ut,P0h/tl*RU);}else P0l=0; // e^t K0 = P0/t, P0 increasing
  double nl=El*Xl*RD-1-1e-15,nh=Eh*Xh*RU-1+1e-15;                                         // E X - 1 in [nl, nh]
  double Dl=tl==0?-INFINITY:nl<0?nl/tl*RU:nl/th*RD,Dh=tl==0?INFINITY:nh>0?nh/tl*RU:nh/th*RD;
  Dl=max(Dl,-a.bh*RU);Dh=min(Dh,a.mneg>0?a.mneg*exp(th*a.mneg)*RU:0.);                        // D >= -beta, D <= (e^{-tc}-1)/t
  double Dm=max(fabs(Dl),fabs(Dh))*RU;PV p;
  p.A=(a.sa*a.sa*TU+a.om*Dm)*RU;p.B=a.sa*(a.ca*TU+TV+2*a.ca*Dm)*RU;p.C=((1+a.c2h)*TU+2*a.ca*TV+a.om*Dm)*RU;
  p.e1=Eh*Ut+a.ca*Dm;p.e1*=RU;p.e2=a.sa*Dm*RU;p.Dm=Dm;
  // signed interval evaluation of the same forms (keeps the cancellations); abs margin 1e-13 S against cancellation in rounding
  I c=mk(a.cl,a.ch),sg=mk(a.sl,a.sh),c2=mk(a.c2l,a.c2h),tu=mk(El*P0l*RD,TU),tv=mk(El*Xl*RD,TV),D=mk(Dl,Dh),one=mk(1,1),two=mk(2,2),z=mk(0,0);
  double S=(TU+TV+2*Dm+1)*RU;auto mg=[&](I x){return (max(fabs(x.lo),fabs(x.hi))+1e-13*S)*RU;};
  I iA=sg*sg*tu+(one-two*c2)*D,iB2=sg*((z-c)*tu+tv-two*c*D),iB1=sg*((z-c)*tu-tv-two*c*D),iC=(one+c2)*tu+two*c*tv+(two*c2-one)*D;
  p.B1=min(p.B,mg(iB1));p.B2=min(p.B,mg(iB2));p.A=min(p.A,mg(iA));p.C=min(p.C,mg(iC));p.B=max(p.B1,p.B2);
  if(tl>0){I u=mk(0,Eh*Ut*RU);p.e11=min(p.e1,mg(u-c*D));p.e22=min(p.e1,mg(u+c*D));}else{p.e11=p.e22=p.e1;}
  p.e2=min(p.e2,mg(sg*D));
  // wake form of C: C = b^2 E (P0 + 2X/t) + b E (2Q - 4X/t) + 2 s^2/t + (E F0 - 1)/t, b = 1+c, s^2 = 1-c^2,
  // P0 = t e^t K0, X = t e^t K1, Q = X - P0, F0 = X - 2tQ = t int e^{-tw} sqrt(w)(w+3)(w+2)^{-3/2} dw in [0, min(1, c_F/sqrt t)], c_F = 3 sqrt(pi)/(4 sqrt 2) = .93998560 (sup of (w+3)(w+2)^{-3/2} at w = 0, times Gamma(3/2));
  // b^2 E <= 4e^{-2}/t^2, b E <= 1/(e t) (sup over b >= 0 of b^n e^{-tb}).
  if(tl>0){I it=mk(1/th*RD,1/tl*RU),four=mk(4,4);
    double Qh=min(1.,sqrt(PI/(8*tl))*RU),Ql=max(0.,1-2*th*log1p(.5/th)*RU),F0h=min(1.,.9399857/sqrt(tl)*RU)*RU;if(tb){Qh=min(Qh,Qh2);Ql=max(Ql,Ql2);}
    double b2E=min(a.bh*a.bh*Eh*RU,4*exp(-2.)*RU/(tl*tl*RD)),bE=min(a.bh*Eh*RU,1/(exp(1.)*RD*tl*RD));
    I B2E=mk(a.bl*a.bl*El*RD*RD*RD,b2E*RU),BE=mk(a.bl*El*RD,bE*RU),X=mk(Xl*RD,Xh*RU),Q=mk(Ql,Qh);
    I iC2=B2E*(mk(P0l*RD,tuc)+two*X*it)+BE*(two*Q-four*X*it)+two*(one-c2)*it+(mk(0,Eh*F0h*RU)-one)*it;
    double S2=(b2E*(tuc+2*Xh/tl)+bE*(2+4*Xh/tl)+4/tl+1)*RU;
    p.C=min(p.C,(max(fabs(iC2.lo),fabs(iC2.hi))+1e-13*S2)*RU);}
  return p;}
// row magnitudes squared from component bounds: row0 (E11,E12), row1 (E12,E22), row2 unit comb of (d1E1.,d1E2.), row3 (d2E11,d2E12), row4 (d2E21,d2E22)
static inline void rows2(double A,double B2,double B1,double C,double e11,double e12,double e22,double r[5]){
  r[0]=e11*e11+e12*e12;r[1]=e12*e12+e22*e22;r[2]=A*A+2*B1*B1+C*C;r[3]=B2*B2+A*A;r[4]=A*A+B1*B1;}
// One w-cell [a,b] x unfolded angles [u0,u1]: adds L4^4 and weighted L2^2 bounds.
// For fixed x the cell contributes int_cell |row_k(x-w)|^2 wH(x-w)^2 dw <= abar_k mu_x(cell), mu_x(cell) = int_cell wH(x-w)^2 dw <= A2,
// abar_k >= sup of row_k^2 over the cell, and also <= m2 (the bound below). The cells are disjoint, so sum_cells mu_x <= IW(1) for every x:
// the sum over cells is at most the fractional knapsack max sum abar_c t_c, 0 <= t_c <= min(A2, m2/abar_c), sum t_c <= IW(1) (engine).
struct KI{double a,t;};
static thread_local int cell_count;
static inline void wcell(double a,double b,double u0,double u1,double wH2,double IW,double S4[5],vector<KI>*KS){ // IW >= int wH^2 over the cell's z-region
  if(++cell_count>2000000 || !(0<a&&a<b&&u0<u1))abort();
  double f0,f1;fold(u0,u1,f0,f1);AD ad=angd(f0,f1);double dth=(u1-u0)*RU;
  PV p=pval(ad,KL*a*RD,KH*b*RU);double q4=4*PI*a*RD;
  double tau=LL*a*ad.bl*RD;KV kb=Kbar(a,tau);EV eb={INFINITY,INFINITY,INFINITY};if(a>=.5)eb=Ebar(a,tau);
  double MA=min(p.A/q4,kb.A),MB2=min(p.B2/q4,kb.B2),MB1=min(p.B1/q4,kb.B1),MC=min(p.C/q4,kb.C);
  double e11=min(p.e11/(4*PI),eb.e11),e12=min(p.e2/(4*PI),eb.e12),e22=min(p.e22/(4*PI),eb.e22);
  double M[5],P[5];rows2(MA,MB2,MB1,MC,e11,e12,e22,M);rows2(p.A,p.B2,p.B1,p.C,0,0,0,P);
  double ba=(b-a)*(b+a),q=pow(4*PI,2)*RD,ia=ba/(a*a*b*b),lg=log1p((b-a)/a)*RU;
  double A2=min(dth*ba/2*wH2,IW)*RU;
  for(int k=0;k<5;k++){double m4=M[k]*M[k]*dth*ba/2,m2=M[k]*A2;
    double ab=M[k];if(k>=2){double P2=P[k]/q;m4=min(m4,P2*P2*dth*ia/2);m2=min(m2,P2*min(dth*lg*wH2,IW/(a*a)*RU));ab=min(ab,P2/(a*a)*RU);}
    if(!(isfinite(m4)&&isfinite(m2)&&isfinite(ab)&&m4>=0&&m2>=0&&ab>=0))abort();
    S4[k]+=m4*RU;if(m2>0&&ab>0){double t=min(A2,m2/ab*RU);KS[k].push_back({ab,t});}}}
static inline double wHf(double m){m=max(1.,m);return 1/(m*(1+log(m)))*RU;}
// int_{m<=|z|<R1} wH^2 dz = 2pi [1/(1+ln m) - 1/(1+ln R1)], m >= 1
static inline double IWf(double m){m=max(1.,m);if(m>=R1)return 0;return 2*PI*(1/(1+log(m)*RD)*RU-1/(1+log(R1)*RU)*RD)*RU;}
// lower bound of IW(M); the z-set of a w-cell lies in m <= |z| <= M, so its wH^2-mass is <= IWf(m) - IWdn(M)
static inline double IWdn(double M){if(M>=R1)return 0;M=max(1.,M);return max(0.,2*PI*(1/(1+log(M)*RU)*RD-1/(1+log(R1)*RD)*RU)*RD);}
// A w-cell [a,b] x [u0,u1] against the target cell: m <= |z| <= Mz for every x in T and w in the cell, z = x - w,
// |z|^2 = (rho-|w|)^2 + 2 rho |w| (1-cos theta), theta the angle between x and w. A cell whose size exceeds ETA max(m,1) is split in four
// (to depth ZDEP; never below the size of T, where it gains nothing), so the cells are graded toward z = 0 where wH^2 has its mass. The leaves partition the cell: cost only.
static int ZDEP=0;static double ETA=.5;
static void wrec(double a,double b,double u0,double u1,double r0,double r1,double al0,double al1,int dep,double S4[5],vector<KI>*KS){
  double del=max(0.,max(al0-u1,u0-al1))*RD,sh=2*pow(sin(min(del,PI/2)/2)*RD,2);double dmx=max(al1-u0,u1-al0)*RU,shx=dmx>=PI?2.:min(2.,2*pow(sin(dmx/2),2)*RU);
  double gap=max(0.,max(a-r1,r0-b));double m=sqrt(gap*gap+2*r0*a*sh)*RD;
  if(dep<ZDEP&&max(b-a,b*(u1-u0))>ETA*max(max(m,1.),max(r1-r0,r1*(al1-al0)))){double c=sqrt(a*b),um=(u0+u1)/2;
    wrec(a,c,u0,um,r0,r1,al0,al1,dep+1,S4,KS);wrec(c,b,u0,um,r0,r1,al0,al1,dep+1,S4,KS);wrec(a,c,um,u1,r0,r1,al0,al1,dep+1,S4,KS);wrec(c,b,um,u1,r0,r1,al0,al1,dep+1,S4,KS);return;}
  double wH=wHf(m),Mz=sqrt((max((r1-a)*(r1-a),(b-r0)*(b-r0))+2*r1*b*shx)*RU)*RU;
  wcell(a,b,u0,u1,wH*wH,max(0.,IWf(m)-IWdn(Mz))*RU,S4,KS);}
// Union over the target cell T = [r0,r1] x [al0,al1] (x = rho(-cos al, sin al)) of D(x,R1), |w| >= flo.
static void engine(double r0,double r1,double al0,double al1,double flo,double S4[5],double S2[5]){
  for(int k=0;k<5;k++)S4[k]=S2[k]=0;cell_count=0;vector<KI> KS[5];
  double hw=r0<=R1?PIU/2:asin(min(1.,R1/r0))*(1+1e-12);double w0=al0-hw-4e-15,w1=al1+hw+4e-15,h=(w1-w0)/NTH;
  for(int i=0;i<NTH;i++){double u0=w0+i*h,u1=i==NTH-1?w1:w0+(i+1)*h;
    if(!(u0<u1))abort();double del=max(0.,max(al0-u1,u0-al1))*RD;if(del>=PI/2)continue;double sd=sin(del)*RD,cd=min(1.,cos(del)*RU);
    if(r0*sd>=R1*RU)continue;
    double rout=(r1*cd+sqrt(max(0.,R1*R1-pow(r0*sd,2))))*RU;double rin=max(flo,(r0-R1)*(r0+R1)/rout*RD);
    if(!(rin<rout))continue;if(!(rin>0&&rout>0))abort();int n=max(NRMIN,(int)ceil(log(rout/rin)/log(QR)));double q=pow(rout/rin,1./n);
    for(int j=0;j<n;j++){double a=j?rin*pow(q,j):rin,b=j==n-1?rout:rin*pow(q,j+1);if(!(a<b))abort();wrec(a,b,u0,u1,r0,r1,al0,al1,0,S4,KS);}}
  const double MT=IWf(1)*RU;   // int_{1<|z|<R1} wH^2
  for(int k=0;k<5;k++){sort(KS[k].begin(),KS[k].end(),[](const KI&x,const KI&y){return x.a>y.a;});double left=MT,s=0;
    for(const KI&c:KS[k]){if(left<=0)break;double t=min(c.t,left);s+=c.a*t*RU;left=(left-t)*RU;}S2[k]=s*RU;}}
// Y_k >= sup_{|z|<=2} |phi_x| over the target cell.
static void ybound(double r0,double r1,double al0,double al1,double Y[5]){
  for(int k=0;k<5;k++)Y[k]=0;double hy=asin(2/r0)*(1+1e-12),w0=al0-hy-4e-15,w1=al1+hy+4e-15,h=(w1-w0)/NY;double a=r0-2,b=r1+2;
  for(int i=0;i<NY;i++){double u0=w0+i*h,u1=i==NY-1?w1:w0+(i+1)*h,f0,f1;fold(u0,u1,f0,f1);AD ad=angd(f0,f1);
    PV p=pval(ad,KL*a*RD,KH*b*RU);double q4=4*PI*a*RD,tau=LL*a*ad.bl*RD;KV kb=Kbar(a,tau);EV eb=Ebar(a,tau);
    double M[5];rows2(min(p.A/q4,kb.A),min(p.B2/q4,kb.B2),min(p.B1/q4,kb.B1),min(p.C/q4,kb.C),
                      min(p.e11/(4*PI),eb.e11),min(p.e2/(4*PI),eb.e12),min(p.e22/(4*PI),eb.e22),M);
    for(int k=0;k<5;k++)Y[k]=max(Y[k],sqrt(M[k])*RU);}}
// W_k <= inf over the target cell of G(x) w~_k(x) = G h_k w_k.
static void wlow(double r0,double r1,double al0,double al1,double W[5]){
  double G=max(1.,min(r0,RE)/R2)*RD,sh=r1*2*pow(sin(al1/2),2)*RU,Ll=LL*r0*2*pow(sin(al0/2),2)*RD,h[5];
  hk((r1-R1)*RU,Ll,h);for(int k=0;k<5;k++)W[k]=G*h[k]*AL[k]*pow(1+r1,-AA[k])*pow(1+LH*sh,-BB[k])*RD*RD;}
struct Res{double d4[5],dr[5];};
static Res target(double r0,double r1,double al0,double al1){
  double S4[5],S2[5],Y[5],W[5];engine(r0,r1,al0,al1,(r0-R1)*RD,S4,S2);ybound(r0,r1,al0,al1,Y);wlow(r0,r1,al0,al1,W);Res R;
  for(int k=0;k<5;k++){R.d4[k]=(pow(S4[k],.25)+CL4*Y[k])/W[k]*(1+1e-7);R.dr[k]=(.5*sqrt(S2[k])+CL2*Y[k])/W[k]*(1+1e-7);}return R;}
// ---------------------------------------------------------------- small d: R1 < rho <= R1 + DMIN (small-d lemma)
// |w| >= DS: engine over the cell with floor DS.  |w| < DS: w lies in {<w, x^> > c0 d}, c0 = 1/2 + R1/(2(R1+DMIN));
// gradient rows: |row| <= Pm/(4pi|w|), int_{half plane} |w|^-4 = pi/(4 c0^2 d^2), int_{B(0,DS) n half plane} |w|^-2 <= pi ln(DS/(c0 d));
// the bound at d = DMIN holds for all d in (0, DMIN] (h_k(d) >= h_k(DMIN)(d/DMIN)^-.6 for k = 2,3,4; ln(DS/(c0 DMIN)) >= .834).
// entry rows: 4pi|E11|, 4pi|E22| <= c2 - ln r, 4pi|E12| <= 2 on the ball B(0,DS) (KH DS <= 1), integrals I_n.
static thread_local double Pmax2[5];
static void pmax(double al0,double al1){ // Pmax2_k >= sup of the squared P-row over angles within pi/2 of [al0,al1], 0 < t <= KH DS
  for(int k=0;k<5;k++)Pmax2[k]=0;const int NA=256;double w0=al0-PI/2*(1+1e-12),w1=al1+PI/2*(1+1e-12),h=(w1-w0)/NA,th=KH*DS*RU;
  vector<double> tc;tc.push_back(0);for(double t=1e-14;t<th;t*=1.05)tc.push_back(t);tc.push_back(th);
  for(int i=0;i<NA;i++){double u0=w0+i*h,u1=i==NA-1?w1:w0+(i+1)*h,f0,f1;fold(u0,u1,f0,f1);AD ad=angd(f0,f1);
    for(size_t j=0;j+1<tc.size();j++){PV p=pval(ad,tc[j],tc[j+1]);double P[5];rows2(p.A,p.B2,p.B1,p.C,0,0,0,P);
      for(int k=2;k<5;k++)Pmax2[k]=max(Pmax2[k],P[k]);}}}
static Res nearT(double al0,double al1){
  double S4[5],S2[5],Y[5],W[5];engine(R1,R1+DMIN,al0,al1,DS,S4,S2);ybound(R1,R1+DMIN,al0,al1,Y);wlow(R1,R1+DMIN,al0,al1,W);pmax(al0,al1);
  double c0=(.5+R1/(2*(R1+DMIN)))*RD,q2=pow(4*PI,2)*RD,q4=q2*q2*RD,wh=wHf((R1-DS)*RD),wh2=wh*wh*RU;
  double c2=(sqrt(2.)+log(2.)-log(KL)+2)*RU,In[5];In[0]=DS*DS/2;double L=c2-log(DS);   // I_n = int_0^DS r (c2 - ln r)^n dr
  for(int n=1;n<5;n++)In[n]=(DS*DS/2*pow(L,n)+n/2.*In[n-1])*RU;In[0]*=RU;
  double B4=2*PI*(In[4]+2*4*In[2]+16*In[0])/q4*RU,B2=wh2*2*PI*(In[2]+4*In[0])/q2*RU;
  Res R;for(int k=0;k<5;k++){double a4,a2;
    if(k<2){a4=B4;a2=B2;}else{a4=Pmax2[k]*Pmax2[k]/q4*PI/(4*c0*c0*DMIN*DMIN)*RU;a2=Pmax2[k]/q2*PI*log(DS/(c0*DMIN))*wh2*RU;}
    R.d4[k]=(pow(S4[k]+a4,.25)+CL4*Y[k])/W[k]*(1+1e-7);R.dr[k]=(.5*sqrt(S2[k]+a2)+CL2*Y[k])/W[k]*(1+1e-7);}
  return R;}
// ---------------------------------------------------------------- the tail rho >= RINF (G, h constant there)
// numerator <= ((pi R1^2)^{1/4} + CL4) sup_{D(x,R1)} |K| (D_4), (½ IW(1)^{1/2} + CL2) sup |K| (D_R);
// on D(x,R1): |w| >= rho - R1, s(w) >= s(x) - Dl(s(x)) (below).  Lemma 1.4 terms R^-p psi_j: (1+rho)^A R^-p nonincreasing (p >= A_k),
// potential terms (1+rho)^A (1+2 LH rho)^B R^-p nonincreasing (p >= A_k + B_k; s <= 2 rho); sup_s (1+LH s)^B psi_j(LL max(0,s-2R1)/2) by a scan.
static void tail(double t4[5],double tr[5]){
  double Rr=(RINF-R1)*RD,i=1/Rr,i15=i*sqrt(i),i2=i*i,i25=i2*sqrt(i),G=RE/R2*RD;
  for(int k=0;k<5;k++){double Q[5]={0,0,0,0,0};double B=BB[k];
    // s(w) >= s(x) - Dl(s(x)): |grad s(y)| = 2 sin(al_y/2) <= al_y <= al + asin(R1/rho), al = 2 asin(sqrt(s/(2 rho))), rho >= RINF; also <= 2 R1
    auto Dl=[&](double s){return min(2*R1,R1*(2*asin(min(1.,sqrt(s/(2*RINF*RD))*RU))+asin(R1/RINF*RU))*RU)*RU;};
    for(double s=0;s<2*R1+200;s+=1){Ps p=psib(LL*max(0.,s-Dl(s+1))*RD);double f=pow(1+LH*(s+1),B)*RU;
      Q[0]=max(Q[0],f*p.p0);Q[1]=max(Q[1],f*p.ph);Q[2]=max(Q[2],f*p.p1);Q[3]=max(Q[3],f*p.p32);Q[4]=max(Q[4],f*p.p2);}
    for(int j=0;j<5;j++)Q[j]+=1e-100;                        // s >= 2R1+200: (1+LH s)^B psi_j <= e^{-1172}
    double pf=pow(1+2*LH*RINF,B)*RU;                           // potential terms
    double A=cA1*i15*Q[0]+cA2*i15*Q[2]+cPot*i2*pf,B2=cB1*i*Q[1]+cB2*i2*Q[1]+cPot*i2*pf,B1=cC1*i2*Q[1]+cC2*i2*Q[3]+cPot*i2*pf,
           C=cD1*i15*Q[0]+cD2*i25*Q[4]+cPot*i2*pf,e11=cE11*sqrt(i)*Q[0]+cEpot*i*pf,e12=cE12*i*Q[1]+cEpot*i*pf,e22=cE22a*i15*Q[0]+cE22b*i15*Q[2]+cEpot*i*pf;
    double M[5];rows2(A,B2,B1,C,e11,e12,e22,M);double K=sqrt(M[k])*RU*pow(1+RINF,AA[k])*RU/(G*CK[k]*AL[k]*RD);
    t4[k]=(pow(PI*R1*R1,.25)+CL4)*K*RU;tr[k]=(.5*sqrt(2*PI*(1-1/(1+log(R1)*RU))*RU)+CL2)*K*RU;}} // D_R: int_{1<r<R1} (r(1+ln r))^-2 = 2 pi (1 - 1/(1+ln R1)) = IW(1)
// ---------------------------------------------------------------- driver
struct Cell{double d0,d1,a0,a1;int dep;};
int main(int argc,char**argv){
  consts();btab();
  if(getenv("NTH"))NTH=max(1,atoi(getenv("NTH")));if(getenv("QR"))QR=max(1.0001,atof(getenv("QR")));if(getenv("ZDEP"))ZDEP=atoi(getenv("ZDEP"));if(getenv("ETA"))ETA=atof(getenv("ETA"));  // w-sectors and radial ratio: cost only, every choice covers D(x,R1)
  if(argc>=2&&!strcmp(argv[1],"btab")){int st=argc>=3?atoi(argv[2]):97;for(int j=0;j<NG;j+=st)printf("%.17g %.17g %.17g %.17g %.17g %.17g %.17g\n",TG[j],P0L[j],P0H[j],XL[j],XH[j],QL[j],QH[j]);return 0;}
  if(argc>=6&&!strcmp(argv[1],"test")){double d0=atof(argv[2]),d1=atof(argv[3]),a0=atof(argv[4]),a1=atof(argv[5]);clock_t c=clock();
    Res R=target(R1+d0,R1+d1,a0,a1);printf("target d [%g,%g] al [%g,%g]  %.2fs\n",d0,d1,a0,a1,(double)(clock()-c)/CLOCKS_PER_SEC);
    double W[5];wlow(R1+d0,R1+d1,a0,a1,W);for(int k=0;k<5;k++)printf(" k%d D4 %.4g DR %.4g   W %.4g  D4*W %.4g DR*W %.4g\n",k,R.d4[k],R.dr[k],W[k],R.d4[k]*W[k],R.dr[k]*W[k]);
    {double S4[5],S2[5],Y[5];engine(R1+d0,R1+d1,a0,a1,d0*RD,S4,S2);ybound(R1+d0,R1+d1,a0,a1,Y);
     for(int k=0;k<5;k++)printf("   k%d L4eng %.4g  CL4*Y %.4g  hL2eng %.4g CL2*Y %.4g\n",k,pow(S4[k],.25),CL4*Y[k],.5*sqrt(S2[k]),CL2*Y[k]);}
    return 0;}
  if(argc>=4&&!strcmp(argv[1],"near")){double a0=atof(argv[2]),a1=atof(argv[3]);Res R=nearT(a0,a1);
    for(int k=0;k<5;k++)printf(" k%d D4 %.4g DR %.4g  Pmax2 %.4g\n",k,R.d4[k],R.dr[k],Pmax2[k]);return 0;}
  if(argc<5||strcmp(argv[1],"run")){fprintf(stderr,"usage: d4c run goal4 goalR depth | test d0 d1 a0 a1 | near a0 a1\n");return 2;}
  double g4=nextafter(atof(argv[2]),0.),gr=nextafter(atof(argv[3]),0.);int DEP=atoi(argv[4]);
  printf("d4c run goal4 %g goalR %g depth %d  DMIN %g DS %g RINF %g NTH %d QR %g\n",g4,gr,DEP,DMIN,DS,RINF,NTH,QR);
  double m4[5]={0},mr[5]={0};char w4[5][96],wr[5][96];bool ok=true;long nleaf=0;
  auto rec=[&](const Res&R,const char*tag,double d0,double d1,double a0,double a1){for(int k=0;k<5;k++){
      if(R.d4[k]>m4[k]){m4[k]=R.d4[k];snprintf(w4[k],96,"%s d[%.4g,%.4g] al[%.4f,%.4f]",tag,d0,d1,a0,a1);}
      if(R.dr[k]>mr[k]){mr[k]=R.dr[k];snprintf(wr[k],96,"%s d[%.4g,%.4g] al[%.4f,%.4f]",tag,d0,d1,a0,a1);}}};
  vector<Cell> L;for(int j=0;j<64;j++)L.push_back({0,DMIN,PI*j/64,j==63?PIU:PI*(j+1)/64,0}); // the near strip d < DMIN: split in angle only
  {double d=DMIN;while(d<RINF-R1){double e=min(2*d,RINF-R1);for(int j=0;j<8;j++)L.push_back({d,e,PI*j/8,j==7?PIU:PI*(j+1)/8,0});d=e;}}
  while(!L.empty()){vector<Res> V(L.size());
#pragma omp parallel for schedule(dynamic)
    for(size_t i=0;i<L.size();i++)V[i]=L[i].d0==0?nearT(L[i].a0,L[i].a1):target(R1+L[i].d0,R1+L[i].d1,L[i].a0,L[i].a1);
    vector<Cell> N;
    for(size_t i=0;i<L.size();i++){Cell c=L[i];bool bad=false;for(int k=0;k<5;k++){
      if(!(V[i].d4[k]>=0&&V[i].dr[k]>=0&&isfinite(V[i].d4[k])&&isfinite(V[i].dr[k])))abort();
      if(V[i].d4[k]>g4||V[i].dr[k]>gr)bad=true;}
      if(bad&&c.dep<DEP&&c.d0==0){double am=(c.a0+c.a1)/2;N.push_back({0,DMIN,c.a0,am,c.dep+1});N.push_back({0,DMIN,am,c.a1,c.dep+1});}
      else if(bad&&c.dep<DEP){double dm=sqrt(c.d0*c.d1),am=(c.a0+c.a1)/2;
        N.push_back({c.d0,dm,c.a0,am,c.dep+1});N.push_back({dm,c.d1,c.a0,am,c.dep+1});N.push_back({c.d0,dm,am,c.a1,c.dep+1});N.push_back({dm,c.d1,am,c.a1,c.dep+1});}
      else{nleaf++;
        printf("V %d %a %a %a %a",c.dep,c.d0,c.d1,c.a0,c.a1);
        for(int k=0;k<5;k++)printf(" %a %a",V[i].d4[k],V[i].dr[k]);
        puts("");rec(V[i],c.d0==0?"near":"grid",c.d0,c.d1,c.a0,c.a1);if(bad){ok=false;printf("FAIL leaf d[%.6g,%.6g] al[%.6f,%.6f] dep %d D4 %.4g %.4g %.4g DR %.4g %.4g %.4g\n",
        c.d0,c.d1,c.a0,c.a1,c.dep,V[i].d4[2],V[i].d4[3],V[i].d4[4],V[i].dr[2],V[i].dr[3],V[i].dr[4]);}}}
    {int nb4[5]={0},nbr[5]={0};double wv=0;size_t wi=0;for(size_t i=0;i<L.size();i++)for(int k=0;k<5;k++){if(V[i].d4[k]>g4){nb4[k]++;if(V[i].d4[k]/g4>wv){wv=V[i].d4[k]/g4;wi=i;}}
        if(V[i].dr[k]>gr){nbr[k]++;if(V[i].dr[k]/gr>wv){wv=V[i].dr[k]/gr;wi=i;}}}
     printf("level: %zu cells, %zu children, leaves %ld; bad D4 %d %d %d %d %d DR %d %d %d %d %d; worst x%.3f at d[%.4g,%.4g] al[%.4f,%.4f]\n",L.size(),N.size(),nleaf,
       nb4[0],nb4[1],nb4[2],nb4[3],nb4[4],nbr[0],nbr[1],nbr[2],nbr[3],nbr[4],wv,L[wi].d0,L[wi].d1,L[wi].a0,L[wi].a1);}
    fflush(stdout);L.swap(N);}
  double t4[5],tr[5];tail(t4,tr);for(int k=0;k<5;k++){if(!(t4[k]>=0&&tr[k]>=0&&t4[k]<=g4&&tr[k]<=gr))ok=false;
    if(t4[k]>m4[k]){m4[k]=t4[k];snprintf(w4[k],96,"tail");}if(tr[k]>mr[k]){mr[k]=tr[k];snprintf(wr[k],96,"tail");}}
  printf("T");for(int k=0;k<5;k++)printf(" %a %a",t4[k],tr[k]);puts("");
  printf("tail: D4 %.3g %.3g %.3g %.3g %.3g  DR %.3g %.3g %.3g %.3g %.3g\n",t4[0],t4[1],t4[2],t4[3],t4[4],tr[0],tr[1],tr[2],tr[3],tr[4]);
  for(int k=0;k<5;k++)printf("row %d: D4 <= %.6g at %s ; DR <= %.6g at %s\n",k,m4[k],w4[k],mr[k],wr[k]);
  double M4=0,MR=0;for(int k=0;k<5;k++){M4=max(M4,m4[k]);MR=max(MR,mr[k]);}
  printf("D4 <= %.17g  DR <= %.17g  (goals %g, %g)\nEND %s\n",M4,MR,g4,gr,ok?"OK":"NOT-OK");return ok?0:1;}
